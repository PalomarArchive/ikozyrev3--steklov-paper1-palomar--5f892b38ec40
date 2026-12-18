module

public import SteklovLean.HalfSpaceLocalFluxDivergence
public import SteklovLean.HalfSpaceGreenMultiplier

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceFluxCutoffSource
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
local notation "ν" => volume.restrict upperHalfPlane

/-- The coefficient-derivative term in the full flux commutator. -/
def drift (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (a : CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  ∑ i, ∑ j, withinPartial (A i j) i x * fderiv ℝ a x (coordinateAxis j)

/-- Every remaining term after localizing a harmonic field. The ordered
principal commutator uses the transposed flux indices; the drift term is
retained. Only the scalar and its first readings occur. -/
def remainder (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  principalCommutator (fun i j ↦ A j i) a f J x + drift A a x * f x

/-- Exact divergence of the full Leibniz jet, before any harmonic
cancellation. No symmetry or regularity is needed for this algebra. -/
theorem identity (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane) :
    divergence A (mulFirst a f J) (mulSecond a f J H) x =
      a x * divergence A J H x + remainder A a f J x := by
  simp only [divergence, mulFirst, mulSecond, remainder, drift, principalCommutator,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- A cutoff supported in a region of actual harmonicity cancels all
second readings almost everywhere on the whole closed half-plane. -/
theorem cancelled (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) {U : Set CoordinatePlane}
    (hs : tsupport a ⊆ U) (hdiv : ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = 0) :
    divergence A (mulFirst a f J) (mulSecond a f J H) =ᵐ[ν] remainder A a f J := by
  filter_upwards [hdiv] with x hx
  rw [identity]
  by_cases hxU : x ∈ U
  · rw [hx hxU, mul_zero, zero_add]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hxU (hs ht)), zero_mul, zero_add]

/-- The lower-order remainder has exactly the cutoff support. -/
theorem off_support (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∉ tsupport a) : remainder A a f J x = 0 := by
  have hd (i : Fin 2) : fderiv ℝ a x (coordinateAxis i) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ a y (coordinateAxis i))
      (fun ht ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) ht))
  have hdd (i j : Fin 2) :
      fderiv ℝ (fun y ↦ fderiv ℝ a y (coordinateAxis i)) x (coordinateAxis j) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ a z (coordinateAxis i)) y (coordinateAxis j)) (fun ht ↦ hx
      ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i))
        ((tsupport_fderiv_apply_subset ℝ (coordinateAxis j)) ht)))
  simp only [remainder, principalCommutator, drift, hd, hdd, zero_mul, mul_zero,
    add_zero, Finset.sum_const_zero]

/-- On a fixed compact region, a single constant controls the full
remainder for every scalar and first jet. Coefficient derivatives and both
derivatives of the cutoff are included in the constant; no Hessian is used. -/
theorem exists_compact_bound (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ),
      MemLp f 2 (volume.restrict K) → (∀ i, MemLp (J i) 2 (volume.restrict K)) →
      MemLp (remainder A a f J) 2 (volume.restrict K) ∧
      (∫ x in K, (remainder A a f J x)^2) ≤
        C * ((∫ x in K, (f x)^2) + ∑ i, ∫ x in K, (J i x)^2) := by
  have hAc (i j : Fin 2) := (hA i j).continuousOn.mono hKU
  have ha1 (i : Fin 2) := (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)).continuous.continuousOn (s := K)
  have ha2 (i j : Fin 2) := (EuclideanClosable.contDiff_fderiv_apply
    (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)) (coordinateAxis j)).continuous.continuousOn (s := K)
  have hd : ContinuousOn (drift A a) K := by
    apply ContinuousOn.congr (continuousOn_finsetSum Finset.univ (fun i _ ↦
      continuousOn_finsetSum Finset.univ (fun j _ ↦
        ((continuousOn_withinPartial (hA i j) i).mono hKU).mul (ha1 j))))
    intro x hx
    rfl
  let c₀ := fun x ↦ principalValueCoeff (fun i j ↦ A j i) a x + drift A a x
  let c₁ := principalFirstCoeff (fun i j ↦ A j i) a
  have hc₀ : ContinuousOn c₀ K :=
    (principalValueCoeff_continuousOn (fun i j ↦ hAc j i) ha2).add hd
  have hc₁ (i : Fin 2) : ContinuousOn (c₁ i) K :=
    principalFirstCoeff_continuousOn (fun i j ↦ hAc j i) ha1 i
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hc₀
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hc₁ 0)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (hc₁ 1)
  let B := B₀^2 + B₁^2 + B₂^2
  refine ⟨3*B, by dsimp [B]; positivity, ?_⟩
  intro f J hf hJ
  have hR : MemLp (remainder A a f J) 2 (volume.restrict K) := by
    refine MemLp.ae_eq (Eventually.of_forall (fun x ↦ ?_))
      ((principalCommutator_memLp_restrict_compact hK (fun i j ↦ hAc j i) ha1 ha2 hf hJ).add
        (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hf hK hd))
    rfl
  have hmass := hf.integrable_sq.add ((hJ 0).integrable_sq.add (hJ 1).integrable_sq)
  have hpoint (x : CoordinatePlane) (hx : x ∈ K) :
      (remainder A a f J x)^2 ≤ 3*B * ((f x)^2 + ((J 0 x)^2 + (J 1 x)^2)) := by
    have h0 : (c₀ x)^2 ≤ B₀^2 := sq_le_sq.mpr ((hB₀ x hx).trans (le_abs_self _))
    have h1 : (c₁ 0 x)^2 ≤ B₁^2 := sq_le_sq.mpr ((hB₁ x hx).trans (le_abs_self _))
    have h2 : (c₁ 1 x)^2 ≤ B₂^2 := sq_le_sq.mpr ((hB₂ x hx).trans (le_abs_self _))
    have hb0 : B₀^2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg B₁, sq_nonneg B₂]
    have hb1 : B₁^2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg B₀, sq_nonneg B₂]
    have hb2 : B₂^2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg B₀, sq_nonneg B₁]
    have he : remainder A a f J x = c₀ x * f x + c₁ 0 x * J 0 x + c₁ 1 x * J 1 x := by
      rw [remainder, principalCommutator_eq_regrouped]
      simp only [c₀, c₁, Fin.sum_univ_two]
      ring
    rw [he]
    calc
      _ ≤ 3*((c₀ x * f x)^2 + (c₁ 0 x * J 0 x)^2 + (c₁ 1 x * J 1 x)^2) := by
        nlinarith [sq_nonneg (c₀ x*f x - c₁ 0 x*J 0 x),
          sq_nonneg (c₀ x*f x - c₁ 1 x*J 1 x), sq_nonneg (c₁ 0 x*J 0 x - c₁ 1 x*J 1 x)]
      _ ≤ 3*(B*(f x)^2 + B*(J 0 x)^2 + B*(J 1 x)^2) := by
        simp only [mul_pow]
        gcongr
        · exact h0.trans hb0
        · exact h1.trans hb1
        · exact h2.trans hb2
      _ = _ := by ring
  have hi := integral_mono_ae hR.integrable_sq (hmass.const_mul (3*B))
    ((ae_restrict_mem hK.measurableSet).mono (fun x hx ↦ hpoint x hx))
  refine ⟨hR, ?_⟩
  simp only [Pi.add_apply] at hi
  have hpair := integral_add (hJ 0).integrable_sq (hJ 1).integrable_sq
  have hboth := integral_add hf.integrable_sq ((hJ 0).integrable_sq.add (hJ 1).integrable_sq)
  simp only [Pi.add_apply] at hpair hboth
  rw [integral_const_mul, hboth, hpair] at hi
  simpa only [Fin.sum_univ_two] using hi

/-- A fixed metric and smooth compact cutoff give a uniform whole-half-plane
bound for every localized harmonic Green jet. Only compact L2 masses of the
unlocalized scalar and first readings remain on the right. -/
theorem exists_uniform_bound (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
      (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ),
      MemLp f 2 ν → (∀ i, MemLp (J i) 2 ν) →
      ∀ U : Set CoordinatePlane, tsupport a ⊆ U →
      (∀ᵐ x ∂ν, x ∈ U → divergence A J H x = 0) →
      MemLp (divergence A (mulFirst a f J) (mulSecond a f J H)) 2 ν ∧
      (∫ x, (divergence A (mulFirst a f J) (mulSecond a f J H) x)^2 ∂ν) ≤
        C * ((∫ x in tsupport a, (f x)^2 ∂ν) + ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν) := by
  let K := tsupport a ∩ upperHalfPlane
  have hK : IsCompact K := hc.inter_right isClosed_upper
  have hKU : K ⊆ upperHalfPlane := inter_subset_right
  obtain ⟨C, hC, hbound⟩ := exists_compact_bound A hA a ha hK hKU
  refine ⟨C, hC, ?_⟩
  intro f J H hf hJ U hs hdiv
  obtain ⟨hRL, hRbound⟩ := hbound f J
    (hf.mono_measure (Measure.restrict_mono hKU le_rfl))
    (fun i ↦ (hJ i).mono_measure (Measure.restrict_mono hKU le_rfl))
  have hz : ∀ᵐ x ∂ν, x ∉ K → remainder A a f J x = 0 := by
    filter_upwards [ae_restrict_mem isClosed_upper.measurableSet] with x hx hn
    exact off_support A a f J (fun ht ↦ hn ⟨ht, hx⟩)
  have hRLν : MemLp (remainder A a f J) 2 ((ν).restrict K) := by
    rw [Measure.restrict_restrict_of_subset hKU]
    exact hRL
  have hglobal : MemLp (remainder A a f J) 2 ν := by
    have hind := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hRLν
    apply hind.ae_eq
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · rw [indicator_of_notMem hxK, hx hxK]
  have hid := cancelled A a f J H hs hdiv
  refine ⟨hglobal.ae_eq hid.symm, ?_⟩
  have he : (∫ x, (divergence A (mulFirst a f J) (mulSecond a f J H) x)^2 ∂ν) =
      ∫ x in K, (remainder A a f J x)^2 := by
    calc
      _ = ∫ x, (remainder A a f J x)^2 ∂ν := integral_congr_ae (hid.mono (fun _ h ↦ congrArg (fun r : ℝ ↦ r^2) h))
      _ = ∫ x in K, (remainder A a f J x)^2 ∂ν :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero (hz.mono (fun x hx hn ↦ by rw [hx hn]; norm_num))).symm
      _ = _ := by rw [Measure.restrict_restrict_of_subset hKU]
  rw [he]
  have hrestrict : (ν).restrict (tsupport a) = volume.restrict K := by
    rw [Measure.restrict_restrict (isClosed_tsupport a).measurableSet]
  rw [hrestrict]
  exact hRbound

end SteklovLean.HalfSpaceFluxCutoffSource

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.drift

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.remainder

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.identity

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.cancelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.cancelled

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.off_support

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.exists_compact_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.exists_compact_bound

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSource.exists_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSource.exists_uniform_bound
