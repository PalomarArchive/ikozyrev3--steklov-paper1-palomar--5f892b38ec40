module

public import SteklovLean.FinitePoissonPlateauCompactEnergy
public import SteklovLean.HalfSpaceWithinApprox
public import SteklovLean.BoundaryFourierEnergyTransport

@[expose] public section

/-!
# One-sided two-jet bounds for physical boundary plateaus

Boundary-chart multipliers are naturally `C²` only on the closed half-plane.  This file packages
their value and within derivatives into the same seven-slot jet used by the full-plane Leibniz
estimate and identifies it with the ordinary classical jet at strictly interior points.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff BigOperators Topology

namespace SteklovLean.HalfSpacePlateauJetMultiplier

open HalfSpaceW22Extension HalfSpaceWithinGreen HalfSpaceWithinApprox
open HalfSpaceW22SeamClosure
open FullChartPlateauJetMultiplier
open ScaledClassicalJet FinitePoissonPlateauCompactEnergy
open FinitePoissonClassicalCompactEnergy HalfSpaceSmoothGreenWitness
open BoundaryFourierEnergyTransport

/-- Value, two first within derivatives, and four ordered second within derivatives. -/
def withinJet (f : CoordinatePlane → ℝ) (x : CoordinatePlane) : PlaneScalarJet where
  value := f x
  first i := withinPartial f i x
  second i j := withinPartial (withinPartial f i) j x

/-- The one-sided two-jet depends only on the restriction of the scalar to the closed
half-plane.  In particular, no choice of an ambient extension enters its boundary readings. -/
theorem withinJet_congr {f g : CoordinatePlane → ℝ}
    (hfg : EqOn f g upperHalfPlane) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    withinJet f x = withinJet g x := by
  have hfirst (i : Fin 2) : EqOn (withinPartial f i) (withinPartial g i) upperHalfPlane := by
    intro y hy
    unfold withinPartial
    rw [fderivWithin_congr hfg (hfg hy)]
  apply PlaneScalarJet.ext
  · exact hfg hx
  · funext i
    exact hfirst i hx
  · funext i j
    change (fderivWithin ℝ (withinPartial f i) upperHalfPlane x) (coordinateAxis j) =
      (fderivWithin ℝ (withinPartial g i) upperHalfPlane x) (coordinateAxis j)
    rw [fderivWithin_congr (hfirst i) (hfirst i hx)]

/-- The complete within-jet energy is continuous on the closed half-plane for a one-sided `C²`
scalar. -/
theorem continuousOn_energy_withinJet {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) :
    ContinuousOn (fun x ↦ energy (withinJet f x)) upperHalfPlane := by
  have hfirst (i : Fin 2) : ContinuousOn (withinPartial f i) upperHalfPlane :=
    continuousOn_withinPartial (hf.of_le (by norm_num)) i
  have hfirstC (i : Fin 2) : ContDiffOn ℝ 1 (withinPartial f i) upperHalfPlane :=
    contDiffOn_withinPartial hf i
  have hsecond (i j : Fin 2) :
      ContinuousOn (withinPartial (withinPartial f i) j) upperHalfPlane :=
    continuousOn_withinPartial (hfirstC i) j
  unfold energy withinJet
  exact ((hf.continuousOn.pow 2).add
    (continuousOn_finsetSum _ fun i _ ↦ (hfirst i).pow 2)).add
      (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun j _ ↦ (hsecond i j).pow 2)

/-- At a strictly interior point, within derivatives are exactly the ordinary derivatives, in
both orders. -/
theorem withinJet_eq_classicalJet_of_pos {f : CoordinatePlane → ℝ}
    {x : CoordinatePlane} (hx : 0 < x 0) :
    withinJet f x = classicalJet f x := by
  have hn : upperHalfPlane ∈ 𝓝 x := upper_mem_nhds hx
  ext i j
  · rfl
  · simp [withinJet, classicalJet, withinPartial, fderivWithin_of_mem_nhds hn]
  · have ho : IsOpen {y : CoordinatePlane | 0 < y 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have he : withinPartial f i =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ f y (coordinateAxis i) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact congrArg (fun L : CoordinatePlane →L[ℝ] ℝ ↦ L (coordinateAxis i))
        (fderivWithin_of_mem_nhds (upper_mem_nhds hy))
    simp only [withinJet, classicalJet]
    change (fderivWithin ℝ (withinPartial f i) upperHalfPlane x) (coordinateAxis j) = _
    rw [he.fderivWithin_eq_of_nhds, fderivWithin_of_mem_nhds hn]

/-- Compactness gives a uniform energy bound for the full one-sided two-jet. -/
theorem exists_uniform_withinJet_energy_bound {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) {K : Set CoordinatePlane}
    (hK : IsCompact K) (hKU : K ⊆ upperHalfPlane) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, energy (withinJet f x) ≤ C := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_energy_withinJet hf).mono hKU)
  refine ⟨max 1 D, le_max_left _ _, fun x hx ↦ ?_⟩
  exact (le_abs_self _).trans (hD x hx) |>.trans (le_max_right _ _)

/-- A compact one-sided `C²` jet has one bound for its value, both first readings, and all four
ordered second readings. -/
theorem exists_uniform_withinJet_bound {f : CoordinatePlane → ℝ}
    (hf : ContDiffOn ℝ 2 f upperHalfPlane) {K : Set CoordinatePlane}
    (hK : IsCompact K) (hKU : K ⊆ upperHalfPlane) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      |(withinJet f x).value| ≤ C ∧
      (∀ i, |(withinJet f x).first i| ≤ C) ∧
      ∀ i j, |(withinJet f x).second i j| ≤ C := by
  obtain ⟨C, hC, henergy⟩ := exists_uniform_withinJet_energy_bound hf hK hKU
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have he := henergy x hx
  have habs {z : ℝ} (hz : z ^ 2 ≤ energy (withinJet f x)) : |z| ≤ C := by
    have hzC := hz.trans he
    nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - C)]
  have hv : (withinJet f x).value ^ 2 ≤ energy (withinJet f x) := by
    have hf0 : 0 ≤ ∑ k : Fin 2, (withinJet f x).first k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2, (withinJet f x).second k l ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    unfold energy
    linarith
  have hfirst (i : Fin 2) : (withinJet f x).first i ^ 2 ≤ energy (withinJet f x) := by
    have hi : (withinJet f x).first i ^ 2 ≤
        ∑ k : Fin 2, (withinJet f x).first k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hv0 : 0 ≤ (withinJet f x).value ^ 2 := sq_nonneg _
    have hs : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2, (withinJet f x).second k l ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    unfold energy
    linarith
  have hsecond (i j : Fin 2) :
      (withinJet f x).second i j ^ 2 ≤ energy (withinJet f x) := by
    have hij : (withinJet f x).second i j ^ 2 ≤
        ∑ l : Fin 2, (withinJet f x).second i l ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hi : (∑ l : Fin 2, (withinJet f x).second i l ^ 2) ≤
        ∑ k : Fin 2, ∑ l : Fin 2, (withinJet f x).second k l ^ 2 :=
      Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hv0 : 0 ≤ (withinJet f x).value ^ 2 := sq_nonneg _
    have hf0 : 0 ≤ ∑ k : Fin 2, (withinJet f x).first k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    unfold energy
    linarith
  exact ⟨habs hv, fun i ↦ habs (hfirst i), fun i j ↦ habs (hsecond i j)⟩

/-- The ordinary product jet formula only needs `C²` regularity at the point in question. -/
theorem classicalJet_mul_of_contDiffAt {f g : CoordinatePlane → ℝ} {x : CoordinatePlane}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    classicalJet (fun y ↦ f y * g y) x =
      productJet (classicalJet f x) (classicalJet g x) := by
  ext i j
  · rfl
  · simp only [classicalJet, productJet]
    rw [fderiv_fun_mul (hf.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num))]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

  · simp only [classicalJet, productJet]
    have hfi : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ f y (coordinateAxis i)) x :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hgi : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ g y (coordinateAxis i)) x :=
      (hg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have hfirst : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (coordinateAxis i)) =ᶠ[𝓝 x]
        fun y ↦ f y * fderiv ℝ g y (coordinateAxis i) +
          fderiv ℝ f y (coordinateAxis i) * g y := by
      filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
      rw [fderiv_fun_mul (hfy.differentiableAt (by norm_num))
        (hgy.differentiableAt (by norm_num))]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfirst.fderiv_eq]
    have hleft : DifferentiableAt ℝ
        (fun y ↦ f y * fderiv ℝ g y (coordinateAxis i)) x :=
      ((hf.of_le (by norm_num)).mul hgi).differentiableAt (by norm_num)
    have hright : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ f y (coordinateAxis i) * g y) x :=
      (hfi.mul (hg.of_le (by norm_num))).differentiableAt (by norm_num)
    rw [fderiv_fun_add hleft hright]
    rw [fderiv_fun_mul (hf.differentiableAt (by norm_num))
      (hgi.differentiableAt (by norm_num))]
    rw [fderiv_fun_mul (hfi.differentiableAt (by norm_num))
      (hg.differentiableAt (by norm_num))]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The complete product-jet estimate holds uniformly at all strictly interior points of a
compact half-collar, although the fixed multiplier is only one-sided `C²`. -/
theorem exists_energy_classicalJet_mul_le_of_contDiffOn
    {f : CoordinatePlane → ℝ} (hf : ContDiffOn ℝ 2 f upperHalfPlane)
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlane) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, 0 < x 0 → ∀ (g : CoordinatePlane → ℝ),
      ContDiff ℝ 2 g →
      energy (classicalJet (fun y ↦ f y * g y) x) ≤
        70 * C ^ 2 * energy (classicalJet g x) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_withinJet_bound hf hK hKU
  refine ⟨C, hC, fun x hx hxp g hg ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hbound x hx
  have hfAt : ContDiffAt ℝ 2 f x := (hf x (hKU hx)).contDiffAt (upper_mem_nhds hxp)
  rw [classicalJet_mul_of_contDiffAt hfAt hg.contDiffAt,
    ← withinJet_eq_classicalJet_of_pos hxp]
  exact energy_productJet_le (zero_le_one.trans hC) h0 h1 h2

/-- The within-jet version of the compact tangential slice energy. -/
def compactWithinPlateauScaledSliceEnergy (scale : ℝ) (K : Set ℝ)
    (φ f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ t in K, energy (withinJet (scaledPlateauProduct φ scale f) (cle.symm (s, t)))

/-- Tangential slice of the complete one-sided jet energy of an arbitrary scalar. -/
def compactWithinJetSliceEnergy (K : Set ℝ) (q : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ t in K, energy (withinJet q (cle.symm (s, t)))

/-- Sum of the squared genuine upper-half-plane `L²` norms of all seven one-sided readings. -/
def upperWithinJetLpEnergy (q : CoordinatePlane → ℝ) : ℝ :=
  (eLpNorm q 2 (volume.restrict upperHalfPlane)).toReal ^ 2 +
    (∑ i : Fin 2,
      (eLpNorm (withinPartial q i) 2 (volume.restrict upperHalfPlane)).toReal ^ 2) +
    ∑ i : Fin 2, ∑ j : Fin 2,
      (eLpNorm (withinPartial (withinPartial q i) j) 2
        (volume.restrict upperHalfPlane)).toReal ^ 2

/-- A continuous one-sided scalar has an interval-integrable squared reading on every compact
collar rectangle.  This is the componentwise Fubini lemma used to sum the seven `Lp` slots. -/
theorem intervalIntegrable_compactWithinSquare {q : CoordinatePlane → ℝ}
    (hq : ContinuousOn q upperHalfPlane) {a : ℝ} (ha : 0 ≤ a)
    {K : Set ℝ} (hK : IsCompact K) :
    IntervalIntegrable (fun s ↦ ∫ t in K, q (cle.symm (s, t)) ^ 2) volume 0 a := by
  let Rct : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ K
  have hRct : IsCompact Rct := isCompact_Icc.prod hK
  have hRU : MapsTo cle.symm Rct upperHalfPlane := by
    intro p hp
    change 0 ≤ (cle.symm p) 0
    simpa only [cle_symm_apply_zero] using hp.1.1
  have hdens : ContinuousOn (fun p : ℝ × ℝ ↦ q (cle.symm p) ^ 2) Rct :=
    ((hq.comp cle.symm.continuous.continuousOn hRU).pow 2)
  have hjoint : Integrable (fun p : ℝ × ℝ ↦ q (cle.symm p) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) a)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hdens.integrableOn_compact hRct
  have hinner : Integrable (fun s ↦ ∫ t in K, q (cle.symm (s, t)) ^ 2)
      (volume.restrict (Icc (0 : ℝ) a)) := hjoint.integral_prod_left
  constructor
  · exact hinner.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  · simp [ha]

/-- The full one-sided jet energy is interval-integrable on every compact collar rectangle. -/
theorem intervalIntegrable_compactWithinJetSliceEnergy {q : CoordinatePlane → ℝ}
    (hq : ContDiffOn ℝ 2 q upperHalfPlane) {a : ℝ} (ha : 0 ≤ a)
    {K : Set ℝ} (hK : IsCompact K) :
    IntervalIntegrable (compactWithinJetSliceEnergy K q) volume 0 a := by
  let Rct : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ K
  have hRct : IsCompact Rct := isCompact_Icc.prod hK
  have hRU : MapsTo cle.symm Rct upperHalfPlane := by
    intro p hp
    change 0 ≤ (cle.symm p) 0
    simpa only [cle_symm_apply_zero] using hp.1.1
  have hdens : ContinuousOn (fun p : ℝ × ℝ ↦ energy (withinJet q (cle.symm p))) Rct :=
    (continuousOn_energy_withinJet hq).comp cle.symm.continuous.continuousOn hRU
  have hjoint : Integrable (fun p : ℝ × ℝ ↦ energy (withinJet q (cle.symm p)))
      ((volume.restrict (Icc (0 : ℝ) a)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hdens.integrableOn_compact hRct
  have hinner : Integrable (compactWithinJetSliceEnergy K q)
      (volume.restrict (Icc (0 : ℝ) a)) := by
    change Integrable (fun s ↦ ∫ t in K, energy (withinJet q (cle.symm (s, t))))
      (volume.restrict (Icc (0 : ℝ) a))
    exact hjoint.integral_prod_left
  constructor
  · exact hinner.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))
  · simp [ha]

/-- Any continuous reading dominated pointwise by the complete jet has its full upper
`eLpNorm` square controlled by the compact complete-jet integral. -/
theorem upper_eLpNorm_sq_le_compactWithinJetEnergy
    {q v : CoordinatePlane → ℝ} (hq : ContDiffOn ℝ 2 q upperHalfPlane)
    (hvcont : ContinuousOn v upperHalfPlane)
    (hv : MemLp v 2 (volume.restrict upperHalfPlane))
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport v ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r))
    (hpoint : ∀ x ∈ upperHalfPlane, v x ^ 2 ≤ energy (withinJet q x)) :
    (eLpNorm v 2 (volume.restrict upperHalfPlane)).toReal ^ 2 ≤
      ∫ s in (0 : ℝ)..a, compactWithinJetSliceEnergy (Icc (-r) r) q s := by
  rw [upper_eLpNorm_sq_eq_rectangle_of_support hv ha hr hs]
  have heq (s : ℝ) : (∫ t in -r..r, v (cle.symm (s, t)) ^ 2) =
      ∫ t in Icc (-r) r, v (cle.symm (s, t)) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
  simp_rw [heq]
  have hK : IsCompact (Icc (-r) r) := isCompact_Icc
  have hleft := intervalIntegrable_compactWithinSquare hvcont ha hK
  have hright := intervalIntegrable_compactWithinJetSliceEnergy hq ha hK
  apply intervalIntegral.integral_mono_on_of_le_Ioo ha hleft hright
  intro s hs0
  have hsU (t : ℝ) : cle.symm (s, t) ∈ upperHalfPlane := by
    change 0 ≤ (cle.symm (s, t)) 0
    simpa only [cle_symm_apply_zero] using hs0.1.le
  have hvI : IntegrableOn (fun t ↦ v (cle.symm (s, t)) ^ 2) (Icc (-r) r) :=
    ((hvcont.comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hsU t)).pow 2).integrableOn_compact hK
  have heI : IntegrableOn (fun t ↦ energy (withinJet q (cle.symm (s, t))))
      (Icc (-r) r) :=
    ((continuousOn_energy_withinJet hq).comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hsU t)).integrableOn_compact hK
  exact setIntegral_mono_on hvI heI hK.measurableSet (fun t _ ↦ hpoint _ (hsU t))

/-- A containing collar rectangle controls the sum of all seven genuine one-sided `L²` readings.
The harmless factor seven comes only from comparing each component with the total jet energy. -/
theorem upperWithinJetLpEnergy_le_compactWithinJetEnergy
    {q : CoordinatePlane → ℝ} (hq : ContDiffOn ℝ 2 q upperHalfPlane)
    (hqc : HasCompactSupport q) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport q ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r)) :
    upperWithinJetLpEnergy q ≤
      7 * ∫ s in (0 : ℝ)..a, compactWithinJetSliceEnergy (Icc (-r) r) q s := by
  let J := ∫ s in (0 : ℝ)..a, compactWithinJetSliceEnergy (Icc (-r) r) q s
  have hs1 (i : Fin 2) : tsupport (withinPartial q i) ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r) := by
    intro x hx
    exact hs ⟨tsupport_withinPartial_subset q i hx.1, hx.2⟩
  have hs2 (i j : Fin 2) : tsupport (withinPartial (withinPartial q i) j) ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r) := by
    intro x hx
    exact hs ⟨tsupport_withinPartial_subset q i
      (tsupport_withinPartial_subset (withinPartial q i) j hx.1), hx.2⟩
  have hqmem : MemLp q 2 (volume.restrict upperHalfPlane) :=
    memLp_restrict_of_continuousOn isClosed_upper hq.continuousOn hqc 2
  have h1mem (i : Fin 2) : MemLp (withinPartial q i) 2
      (volume.restrict upperHalfPlane) :=
    memLp_withinPartial (hq.of_le (by norm_num)) hqc i 2
  have h2mem (i j : Fin 2) : MemLp (withinPartial (withinPartial q i) j) 2
      (volume.restrict upperHalfPlane) :=
    memLp_withinPartial (contDiffOn_withinPartial hq i)
      (hasCompactSupport_withinPartial hqc i) j 2
  have hv := upper_eLpNorm_sq_le_compactWithinJetEnergy hq hq.continuousOn hqmem
    ha hr hs (fun x _ ↦ value_sq_le_energy (withinJet q x))
  have h1 (i : Fin 2) := upper_eLpNorm_sq_le_compactWithinJetEnergy hq
    (continuousOn_withinPartial (hq.of_le (by norm_num)) i) (h1mem i)
    ha hr (hs1 i) (fun x _ ↦ first_sq_le_energy (withinJet q x) i)
  have h2 (i j : Fin 2) := upper_eLpNorm_sq_le_compactWithinJetEnergy hq
    (continuousOn_withinPartial (contDiffOn_withinPartial hq i) j) (h2mem i j)
    ha hr (hs2 i j) (fun x _ ↦ second_sq_le_energy (withinJet q x) i j)
  change _ ≤ 7 * J
  have hJ : 0 ≤ J := by
    apply intervalIntegral.integral_nonneg ha
    intro s _
    apply setIntegral_nonneg (measurableSet_Icc)
    intro t _
    unfold energy
    positivity
  simp only [upperWithinJetLpEnergy, Fin.sum_univ_two] at ⊢
  nlinarith [hv, h1 0, h1 1, h2 0 0, h2 0 1, h2 1 0, h2 1 1]

/-- One-sided `C²` regularity suffices for the same integrated plateau estimate.  The boundary
slice has measure zero; on every positive normal slice the within jet is the ordinary jet. -/
theorem exists_integral_compactPlateauScaledEnergy_le_of_contDiffOn
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 2 φ upperHalfPlane)
    {a scale : ℝ} (ha : 0 ≤ a)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (f : CoordinatePlane → ℝ), ContDiff ℝ ∞ f →
        (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ f s) ≤
          70 * C ^ 2 *
            ∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K f s := by
  let Rct : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ K
  let L : Set CoordinatePlane := cle.symm '' Rct
  have hRct : IsCompact Rct := isCompact_Icc.prod hK
  have hL : IsCompact L := hRct.image cle.symm.continuous
  have hLU : L ⊆ upperHalfPlane := by
    rintro x ⟨p, hp, rfl⟩
    change 0 ≤ (cle.symm p) 0
    simpa only [cle_symm_apply_zero] using hp.1.1
  obtain ⟨C, hC, hmul⟩ :=
    exists_energy_classicalJet_mul_le_of_contDiffOn hφ hL hLU
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  let g := f ∘ physicalAngleMap scale
  have hg : ContDiff ℝ ∞ g := hf.comp hmap
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  let q : CoordinatePlane → ℝ := fun x ↦ φ x * g x
  have hq : ContDiffOn ℝ 2 q upperHalfPlane := hφ.mul hg2.contDiffOn
  have hdens : ContinuousOn (fun p : ℝ × ℝ ↦
      energy (withinJet q (cle.symm p))) Rct :=
    (continuousOn_energy_withinJet hq).comp cle.symm.continuous.continuousOn
      (fun p hp ↦ hLU ⟨p, hp, rfl⟩)
  have hjoint : Integrable (fun p : ℝ × ℝ ↦ energy (withinJet q (cle.symm p)))
      ((volume.restrict (Icc (0 : ℝ) a)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hdens.integrableOn_compact hRct
  have hinner : Integrable (compactWithinPlateauScaledSliceEnergy scale K φ f)
      (volume.restrict (Icc (0 : ℝ) a)) := by
    have hi := hjoint.integral_prod_left
    change Integrable (fun s ↦ ∫ t in K,
      energy (withinJet (fun x ↦ φ x * f (physicalAngleMap scale x))
        (cle.symm (s, t)))) (volume.restrict (Icc (0 : ℝ) a))
    exact hi
  have heq : compactWithinPlateauScaledSliceEnergy scale K φ f =ᵐ[
      volume.restrict (Ioc (0 : ℝ) a)]
      compactPlateauScaledSliceEnergy scale K φ f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    unfold compactWithinPlateauScaledSliceEnergy compactPlateauScaledSliceEnergy
    apply integral_congr_ae
    filter_upwards with t
    have hp : 0 < (cle.symm (s, t)) 0 := by
      simpa [cle_symm_apply_zero] using hs.1
    rw [withinJet_eq_classicalJet_of_pos hp]
  have hleft : IntervalIntegrable (compactPlateauScaledSliceEnergy scale K φ f)
      volume 0 a := by
    constructor
    · exact (hinner.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume))).congr heq
    · simp [ha]
  have hright : IntervalIntegrable (fun s ↦
      70 * C ^ 2 * compactClassicalScaledSliceEnergy scale K f s) volume 0 a :=
    ((compactClassicalScaledSliceEnergy_continuous hf scale hK).const_mul
      (70 * C ^ 2)).intervalIntegrable _ _
  calc
    (∫ s in (0 : ℝ)..a, compactPlateauScaledSliceEnergy scale K φ f s) ≤
        ∫ s in (0 : ℝ)..a,
          70 * C ^ 2 * compactClassicalScaledSliceEnergy scale K f s := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ha hleft hright
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) a := ⟨hs.1.le, hs.2.le⟩
      have hpoint (t : ℝ) (ht : t ∈ K) :
          energy (classicalJet q (cle.symm (s, t))) ≤
            70 * C ^ 2 * energy (classicalJet g (cle.symm (s, t))) := by
        apply hmul (cle.symm (s, t))
        · exact ⟨(s, t), ⟨hsIcc, ht⟩, rfl⟩
        · simpa [cle_symm_apply_zero] using hs.1
        · exact hg2
      have hqcont : ContinuousOn (fun t ↦
          energy (classicalJet q (cle.symm (s, t)))) K := by
        have hw := (continuousOn_energy_withinJet hq).comp
          (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun t ht ↦ hLU ⟨(s, t), ⟨hsIcc, ht⟩, rfl⟩)
        apply hw.congr
        intro t ht
        have hp : 0 < (cle.symm (s, t)) 0 := by
          simpa [cle_symm_apply_zero] using hs.1
        change energy (classicalJet q (cle.symm (s, t))) =
          energy (withinJet q (cle.symm (s, t)))
        exact (congrArg energy (withinJet_eq_classicalJet_of_pos (f := q) hp)).symm
      have hgcont : Continuous (fun t ↦
          70 * C ^ 2 * energy (classicalJet g (cle.symm (s, t)))) :=
        continuous_const.mul ((continuous_energy_classicalJet hg2).comp
          (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)))
      unfold compactPlateauScaledSliceEnergy compactClassicalScaledSliceEnergy
      change (∫ t in K, energy (classicalJet q (cle.symm (s, t)))) ≤ _
      calc
        _ ≤ ∫ t in K, 70 * C ^ 2 * energy (classicalJet g (cle.symm (s, t))) :=
          setIntegral_mono_on (hqcont.integrableOn_compact hK)
            (hgcont.continuousOn.integrableOn_compact hK) hK.measurableSet hpoint
        _ = 70 * C ^ 2 * ∫ t in K, energy (classicalJet g (cle.symm (s, t))) := by
          rw [MeasureTheory.integral_const_mul]
    _ = 70 * C ^ 2 *
        ∫ s in (0 : ℝ)..a, compactClassicalScaledSliceEnergy scale K f s := by
      rw [intervalIntegral.integral_const_mul]

end SteklovLean.HalfSpacePlateauJetMultiplier

section AxiomCheck

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.withinJet_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.withinJet_congr

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.continuousOn_energy_withinJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.continuousOn_energy_withinJet

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.withinJet_eq_classicalJet_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.withinJet_eq_classicalJet_of_pos

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.exists_uniform_withinJet_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.exists_uniform_withinJet_energy_bound

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.exists_uniform_withinJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.exists_uniform_withinJet_bound

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.classicalJet_mul_of_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.classicalJet_mul_of_contDiffAt

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.intervalIntegrable_compactWithinSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.intervalIntegrable_compactWithinSquare

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.intervalIntegrable_compactWithinJetSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.intervalIntegrable_compactWithinJetSliceEnergy

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.upper_eLpNorm_sq_le_compactWithinJetEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.upper_eLpNorm_sq_le_compactWithinJetEnergy

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.upperWithinJetLpEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.upperWithinJetLpEnergy

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.upperWithinJetLpEnergy_le_compactWithinJetEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.upperWithinJetLpEnergy_le_compactWithinJetEnergy

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.exists_energy_classicalJet_mul_le_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.exists_energy_classicalJet_mul_le_of_contDiffOn

/-- info: 'SteklovLean.HalfSpacePlateauJetMultiplier.exists_integral_compactPlateauScaledEnergy_le_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauJetMultiplier.exists_integral_compactPlateauScaledEnergy_le_of_contDiffOn

end AxiomCheck
