module

public import SteklovLean.HalfSpaceGreenCompactCutoff
public import SteklovLean.WeakLocalMultiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal
namespace SteklovLean.HalfSpaceCutoffFirstMass
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceGreenMultiplier
local notation "ν" => volume.restrict upperHalfPlane

/-- An outer cutoff which is one near the inner support disappears from
its literal first product fields everywhere, including outside that support. -/
theorem nested_first_eq (χ a v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (hχ : ∀ x ∈ tsupport a, χ =ᶠ[𝓝 x] fun _ ↦ 1) :
    mulFirst a (fun x ↦ χ x * v x)
      (fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)) = mulFirst a v J := by
  funext i x
  by_cases hx : x ∈ tsupport a
  · have hfirst := LocalWeakSecondCutoff.first_eq_of_eventually_one v (J i) (coordinateAxis i) (hχ x hx)
    simp only [mulFirst, hfirst, (hχ x hx).eq_of_nhds, one_mul]
  · have hz (f : CoordinatePlane → ℝ) (G : Fin 2 → CoordinatePlane → ℝ) : mulFirst a f G i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hx
        ((HalfSpaceGreenCompactCutoff.support a f G (fun _ _ _ ↦ 0)).2.1 i hm))
    rw [hz, hz]

/-- A fixed smooth compact cutoff bounds its literal first product fields
by compact scalar and first masses of the SAME raw fields. The constant is
chosen before the fields; only local L2 membership is required. -/
theorem exists_uniform_bound (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ),
      MemLp v 2 ((ν).restrict (tsupport a)) →
      (∀ i, MemLp (J i) 2 ((ν).restrict (tsupport a))) →
      (∀ i, MemLp (mulFirst a v J i) 2 ν) ∧
      (∑ i, ∫ x, (mulFirst a v J i x)^2 ∂ν) ≤
        C * ((∫ x in tsupport a, (v x)^2 ∂ν) +
          ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν) := by
  have hd (i : Fin 2) := (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)).continuous
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := hc.exists_bound_of_continuousOn (hd 0).continuousOn
  obtain ⟨D₁, hD₁⟩ := hc.exists_bound_of_continuousOn (hd 1).continuousOn
  let B := A^2 + D₀^2 + D₁^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨4 * B, by positivity, ?_⟩
  intro v J hv hJ
  have hlocal (i : Fin 2) : MemLp (mulFirst a v J i) 2 ((ν).restrict (tsupport a)) :=
    (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact (hJ i) hc ha.continuous.continuousOn).add
      (WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hv hc (hd i).continuousOn)
  have hz (i : Fin 2) (x : CoordinatePlane) (hx : x ∉ tsupport a) : mulFirst a v J i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hx
      ((HalfSpaceGreenCompactCutoff.support a v J (fun _ _ _ ↦ 0)).2.1 i hm))
  have hglobal (i : Fin 2) : MemLp (mulFirst a v J i) 2 ν := by
    have hind := (memLp_indicator_iff_restrict (isClosed_tsupport a).measurableSet.nullMeasurableSet).mpr (hlocal i)
    apply hind.ae_eq
    exact .of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport a
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hz i x hx]
  have hm := hv.integrable_sq.add ((hJ 0).integrable_sq.add (hJ 1).integrable_sq)
  have hpoint (i : Fin 2) (x : CoordinatePlane) (hx : x ∈ tsupport a) :
      (mulFirst a v J i x)^2 ≤ 2 * B * ((v x)^2 + ((J 0 x)^2 + (J 1 x)^2)) := by
    have ha2 : (a x)^2 ≤ B := by
      have := sq_le_sq.mpr ((hA x hx).trans (le_abs_self _))
      dsimp [B]
      nlinarith [sq_nonneg D₀, sq_nonneg D₁]
    have hd2 : (fderiv ℝ a x (coordinateAxis i))^2 ≤ B := by
      fin_cases i
      · have := sq_le_sq.mpr ((hD₀ x hx).trans (le_abs_self _))
        dsimp [B]
        nlinarith [sq_nonneg A, sq_nonneg D₁]
      · have := sq_le_sq.mpr ((hD₁ x hx).trans (le_abs_self _))
        dsimp [B]
        nlinarith [sq_nonneg A, sq_nonneg D₀]
    have hj2 : (J i x)^2 ≤ (J 0 x)^2 + (J 1 x)^2 := by
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (J 0 x), sq_nonneg (J 1 x)]
    calc
      _ ≤ 2 * ((a x * J i x)^2 + (fderiv ℝ a x (coordinateAxis i) * v x)^2) := by
        dsimp [mulFirst]
        nlinarith [sq_nonneg (a x * J i x - fderiv ℝ a x (coordinateAxis i) * v x)]
      _ ≤ 2 * (B * ((J 0 x)^2 + (J 1 x)^2) + B * (v x)^2) := by
        simp only [mul_pow]
        gcongr
      _ = _ := by ring
  have hslot (i : Fin 2) : (∫ x, (mulFirst a v J i x)^2 ∂ν) ≤
      2 * B * ((∫ x in tsupport a, (v x)^2 ∂ν) +
        ∑ j, ∫ x in tsupport a, (J j x)^2 ∂ν) := by
    have hi := integral_mono_ae (hlocal i).integrable_sq (hm.const_mul (2 * B))
      ((ae_restrict_mem (isClosed_tsupport a).measurableSet).mono fun x hx ↦ hpoint i x hx)
    simp only [Pi.add_apply] at hi
    have he : (∫ x, (mulFirst a v J i x)^2 ∂ν) =
        ∫ x in tsupport a, (mulFirst a v J i x)^2 ∂ν :=
      (setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall fun x hx ↦ by rw [hz i x hx]; norm_num)).symm
    rw [he]
    have hpair := integral_add (hJ 0).integrable_sq (hJ 1).integrable_sq
    have hboth := integral_add hv.integrable_sq ((hJ 0).integrable_sq.add (hJ 1).integrable_sq)
    simp only [Pi.add_apply] at hpair hboth
    rw [integral_const_mul, hboth, hpair] at hi
    simpa only [Fin.sum_univ_two] using hi
  refine ⟨hglobal, ?_⟩
  simp only [Fin.sum_univ_two] at hslot ⊢
  linarith [hslot 0, hslot 1]

end SteklovLean.HalfSpaceCutoffFirstMass

/-- info: 'SteklovLean.HalfSpaceCutoffFirstMass.nested_first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffFirstMass.nested_first_eq

/-- info: 'SteklovLean.HalfSpaceCutoffFirstMass.exists_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffFirstMass.exists_uniform_bound
