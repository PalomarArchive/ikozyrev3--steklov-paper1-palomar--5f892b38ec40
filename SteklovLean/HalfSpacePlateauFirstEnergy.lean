module

public import SteklovLean.HalfSpacePlateauJetMultiplier
public import SteklovLean.FinitePoissonFirstCompactWindowEstimate

@[expose] public section

/-! # First-order energy of one-sided plateau products

The varying scalar is estimated using only its value and first derivatives.
Compact one-sided regularity supplies the fixed multiplier constants.
-/

noncomputable section
open MeasureTheory Set Function Filter
open scoped ContDiff BigOperators Topology

namespace SteklovLean.HalfSpacePlateauFirstEnergy
open HalfSpaceW22Extension HalfSpaceWithinGreen HalfSpaceWithinApprox
open HalfSpaceSmoothGreenWitness
open FullChartPlateauJetMultiplier HalfSpacePlateauJetMultiplier
open PlateauLaplacianResidual ScaledClassicalJet FinitePoissonPlateauCompactEnergy
open FinitePoissonFirstCompactWindowEstimate BoundaryFourierEnergyTransport

theorem firstEnergy_nonneg (u : PlaneScalarJet) : 0 ≤ firstEnergy u := by
  unfold firstEnergy
  positivity

theorem value_sq_le_firstEnergy (u : PlaneScalarJet) : u.value ^ 2 ≤ firstEnergy u := by
  unfold firstEnergy
  nlinarith [sq_nonneg (u.first 0), sq_nonneg (u.first 1)]

theorem first_sq_le_firstEnergy (u : PlaneScalarJet) (i : Fin 2) :
    u.first i ^ 2 ≤ firstEnergy u := by
  unfold firstEnergy
  fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg u.value, sq_nonneg (u.first 0), sq_nonneg (u.first 1)]

/-- Multiplication costs only the fixed multiplier's value and first derivatives. -/
theorem firstEnergy_productJet_le {a u : PlaneScalarJet} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : |a.value| ≤ C) (ha1 : ∀ i, |a.first i| ≤ C) :
    firstEnergy (productJet a u) ≤ 5 * C ^ 2 * firstEnergy u := by
  have ha : a.value ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a.value) hC).mpr ha0
  have hv := mul_le_mul_of_nonneg_right ha (sq_nonneg u.value)
  have h0 := productJet_first_sq_le (u := u) hC ha0 ha1 (0 : Fin 2)
  have h1 := productJet_first_sq_le (u := u) hC ha0 ha1 (1 : Fin 2)
  simp only [firstEnergy]
  change (a.value * u.value) ^ 2 +
    (productJet a u).first 0 ^ 2 + (productJet a u).first 1 ^ 2 ≤ _
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (u.first 0)),
    mul_nonneg (sq_nonneg C) (sq_nonneg (u.first 1))]

theorem continuousOn_firstEnergy_withinJet {q : CoordinatePlane → ℝ}
    (hq : ContDiffOn ℝ 2 q upperHalfPlane) :
    ContinuousOn (fun x ↦ firstEnergy (withinJet q x)) upperHalfPlane := by
  exact ((hq.continuousOn.pow 2).add
    ((continuousOn_withinPartial (hq.of_le (by norm_num)) 0).pow 2)).add
    ((continuousOn_withinPartial (hq.of_le (by norm_num)) 1).pow 2)

theorem continuous_firstEnergy_classicalJet {q : CoordinatePlane → ℝ}
    (hq : ContDiff ℝ 2 q) : Continuous (fun x ↦ firstEnergy (classicalJet q x)) := by
  exact ((hq.continuous.pow 2).add
    (((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2)).add
    (((hq.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2)

def compactWithinFirstSliceEnergy (K : Set ℝ) (q : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ t in K, firstEnergy (withinJet q (cle.symm (s, t)))

def upperWithinFirstLpEnergy (q : CoordinatePlane → ℝ) : ℝ :=
  (eLpNorm q 2 (volume.restrict upperHalfPlane)).toReal ^ 2 +
    ∑ i : Fin 2, (eLpNorm (withinPartial q i) 2
      (volume.restrict upperHalfPlane)).toReal ^ 2

theorem intervalIntegrable_compactWithinFirstSliceEnergy {q : CoordinatePlane → ℝ}
    (hq : ContDiffOn ℝ 2 q upperHalfPlane) {a : ℝ} (ha : 0 ≤ a)
    {K : Set ℝ} (hK : IsCompact K) :
    IntervalIntegrable (compactWithinFirstSliceEnergy K q) volume 0 a := by
  let Rct : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ K
  have hRct : IsCompact Rct := isCompact_Icc.prod hK
  have hRU : MapsTo cle.symm Rct upperHalfPlane := by
    intro p hp
    change 0 ≤ (cle.symm p) 0
    simpa only [cle_symm_apply_zero] using hp.1.1
  have hdens : ContinuousOn (fun p : ℝ × ℝ ↦ firstEnergy (withinJet q (cle.symm p))) Rct :=
    (continuousOn_firstEnergy_withinJet hq).comp cle.symm.continuous.continuousOn hRU
  have hjoint : Integrable (fun p : ℝ × ℝ ↦ firstEnergy (withinJet q (cle.symm p)))
      ((volume.restrict (Icc (0 : ℝ) a)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hdens.integrableOn_compact hRct
  have hinner : Integrable (compactWithinFirstSliceEnergy K q)
      (volume.restrict (Icc (0 : ℝ) a)) := hjoint.integral_prod_left
  exact ⟨hinner.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume)), by simp [ha]⟩

theorem upper_eLpNorm_sq_le_compactWithinFirstEnergy
    {q v : CoordinatePlane → ℝ} (hq : ContDiffOn ℝ 2 q upperHalfPlane)
    (hvcont : ContinuousOn v upperHalfPlane)
    (hv : MemLp v 2 (volume.restrict upperHalfPlane))
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport v ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r))
    (hpoint : ∀ x ∈ upperHalfPlane, v x ^ 2 ≤ firstEnergy (withinJet q x)) :
    (eLpNorm v 2 (volume.restrict upperHalfPlane)).toReal ^ 2 ≤
      ∫ s in (0 : ℝ)..a, compactWithinFirstSliceEnergy (Icc (-r) r) q s := by
  rw [upper_eLpNorm_sq_eq_rectangle_of_support hv ha hr hs]
  have heq (s : ℝ) : (∫ t in -r..r, v (cle.symm (s, t)) ^ 2) =
      ∫ t in Icc (-r) r, v (cle.symm (s, t)) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← integral_Icc_eq_integral_Ioc]
  simp_rw [heq]
  have hK : IsCompact (Icc (-r) r) := isCompact_Icc
  apply intervalIntegral.integral_mono_on_of_le_Ioo ha
    (intervalIntegrable_compactWithinSquare hvcont ha hK)
    (intervalIntegrable_compactWithinFirstSliceEnergy hq ha hK)
  intro s hs0
  have hsU (t : ℝ) : cle.symm (s, t) ∈ upperHalfPlane := by
    change 0 ≤ (cle.symm (s, t)) 0
    simpa only [cle_symm_apply_zero] using hs0.1.le
  have hvI : IntegrableOn (fun t ↦ v (cle.symm (s, t)) ^ 2) (Icc (-r) r) :=
    ((hvcont.comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hsU t)).pow 2).integrableOn_compact hK
  have heI : IntegrableOn (fun t ↦ firstEnergy (withinJet q (cle.symm (s, t))))
      (Icc (-r) r) :=
    ((continuousOn_firstEnergy_withinJet hq).comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hsU t)).integrableOn_compact hK
  exact setIntegral_mono_on hvI heI hK.measurableSet (fun t _ ↦ hpoint _ (hsU t))

/-- Only the three first-order readings are charged in the whole half-plane. -/
theorem upperWithinFirstLpEnergy_le_compactWithinFirstEnergy
    {q : CoordinatePlane → ℝ} (hq : ContDiffOn ℝ 2 q upperHalfPlane)
    (hqc : HasCompactSupport q) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hs : tsupport q ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r)) :
    upperWithinFirstLpEnergy q ≤
      3 * ∫ s in (0 : ℝ)..a, compactWithinFirstSliceEnergy (Icc (-r) r) q s := by
  have hs1 (i : Fin 2) : tsupport (withinPartial q i) ∩ upperHalfPlane ⊆
      cle.symm '' (Icc (0 : ℝ) a ×ˢ Icc (-r) r) := by
    intro x hx
    exact hs ⟨tsupport_withinPartial_subset q i hx.1, hx.2⟩
  have hv := upper_eLpNorm_sq_le_compactWithinFirstEnergy hq hq.continuousOn
    (memLp_restrict_of_continuousOn isClosed_upper hq.continuousOn hqc 2)
    ha hr hs (fun x _ ↦ value_sq_le_firstEnergy (withinJet q x))
  have h1 (i : Fin 2) := upper_eLpNorm_sq_le_compactWithinFirstEnergy hq
    (continuousOn_withinPartial (hq.of_le (by norm_num)) i)
    (memLp_withinPartial (hq.of_le (by norm_num)) hqc i 2)
    ha hr (hs1 i) (fun x _ ↦ first_sq_le_firstEnergy (withinJet q x) i)
  simp only [upperWithinFirstLpEnergy, Fin.sum_univ_two]
  linarith [h1 0, h1 1]

/-- The one-sided cutoff estimate retains the lower first-order scale of the
varying input, including the physical inverse-angle derivative factor. -/
theorem exists_integral_plateau_firstEnergy_le
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 2 φ upperHalfPlane)
    {a scale : ℝ} (ha : 0 ≤ a) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : CoordinatePlane → ℝ), ContDiff ℝ ∞ f →
      (∫ s in (0 : ℝ)..a,
        compactWithinFirstSliceEnergy K (scaledPlateauProduct φ scale f) s) ≤
        5 * C ^ 2 * ∫ s in (0 : ℝ)..a,
          compactClassicalScaledFirstSliceEnergy scale K f s := by
  let Rct : Set (ℝ × ℝ) := Icc (0 : ℝ) a ×ˢ K
  let L : Set CoordinatePlane := cle.symm '' Rct
  have hL : IsCompact L := (isCompact_Icc.prod hK).image cle.symm.continuous
  have hLU : L ⊆ upperHalfPlane := by
    rintro x ⟨p, hp, rfl⟩
    change 0 ≤ (cle.symm p) 0
    simpa only [cle_symm_apply_zero] using hp.1.1
  obtain ⟨C, hC, hφbound⟩ := exists_uniform_withinJet_bound hφ hL hLU
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hmap : ContDiff ℝ ∞ (physicalAngleMap scale) := by
    unfold physicalAngleMap
    exact cle.symm.contDiff.comp
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).div_const scale).add contDiff_const))
  let g := f ∘ physicalAngleMap scale
  have hg : ContDiff ℝ 2 g := (hf.comp hmap).of_le (by norm_num)
  let q := scaledPlateauProduct φ scale f
  have hq : ContDiffOn ℝ 2 q upperHalfPlane := hφ.mul hg.contDiffOn
  have hleft := intervalIntegrable_compactWithinFirstSliceEnergy hq ha hK
  have hright : IntervalIntegrable (fun s ↦
      5 * C ^ 2 * compactClassicalScaledFirstSliceEnergy scale K f s) volume 0 a :=
    ((compactClassicalScaledFirstSliceEnergy_continuous hf scale hK).const_mul
      (5 * C ^ 2)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo ha hleft hright
  intro s hs
  have hsU (t : ℝ) : cle.symm (s, t) ∈ upperHalfPlane := by
    change 0 ≤ (cle.symm (s, t)) 0
    simpa only [cle_symm_apply_zero] using hs.1.le
  have hspos (t : ℝ) : 0 < (cle.symm (s, t)) 0 := by
    simpa only [cle_symm_apply_zero] using hs.1
  have hqI : IntegrableOn (fun t ↦ firstEnergy (withinJet q (cle.symm (s, t)))) K :=
    ((continuousOn_firstEnergy_withinJet hq).comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ ↦ hsU t)).integrableOn_compact hK
  have hgI : IntegrableOn (fun t ↦ firstEnergy (classicalJet g (cle.symm (s, t)))) K :=
    ((continuous_firstEnergy_classicalJet hg).comp
      (cle.symm.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact hK
  change (∫ t in K, firstEnergy (withinJet q (cle.symm (s, t)))) ≤ _
  rw [← integral_firstEnergy_classicalJet_comp_physicalAngleMap_eq hf scale hK s,
    ← integral_const_mul]
  apply setIntegral_mono_on hqI (hgI.const_mul _) hK.measurableSet
  intro t ht
  have hbound := hφbound (cle.symm (s, t)) ⟨(s, t), ⟨⟨hs.1.le, hs.2.le⟩, ht⟩, rfl⟩
  rw [withinJet_eq_classicalJet_of_pos (hspos t)] at hbound ⊢
  change firstEnergy (classicalJet (fun x ↦ φ x * g x) (cle.symm (s, t))) ≤ _
  rw [classicalJet_mul_of_contDiffAt (hφ.contDiffAt (upper_mem_nhds (hspos t))) hg.contDiffAt]
  exact firstEnergy_productJet_le (zero_le_one.trans hC) hbound.1 hbound.2.1

end SteklovLean.HalfSpacePlateauFirstEnergy

section AxiomCheck

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.firstEnergy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.firstEnergy_nonneg

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.value_sq_le_firstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.value_sq_le_firstEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.first_sq_le_firstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.first_sq_le_firstEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.firstEnergy_productJet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.firstEnergy_productJet_le

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.continuousOn_firstEnergy_withinJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.continuousOn_firstEnergy_withinJet

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.continuous_firstEnergy_classicalJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.continuous_firstEnergy_classicalJet

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.compactWithinFirstSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.compactWithinFirstSliceEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.upperWithinFirstLpEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.upperWithinFirstLpEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.intervalIntegrable_compactWithinFirstSliceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.intervalIntegrable_compactWithinFirstSliceEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.upper_eLpNorm_sq_le_compactWithinFirstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.upper_eLpNorm_sq_le_compactWithinFirstEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.upperWithinFirstLpEnergy_le_compactWithinFirstEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.upperWithinFirstLpEnergy_le_compactWithinFirstEnergy

/-- info: 'SteklovLean.HalfSpacePlateauFirstEnergy.exists_integral_plateau_firstEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpacePlateauFirstEnergy.exists_integral_plateau_firstEnergy_le

end AxiomCheck
