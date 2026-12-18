module

public import SteklovLean.FinitePoissonClassicalCompactEnergy
public import SteklovLean.FinitePoissonFirstJetEstimate
public import SteklovLean.PlateauLaplacianResidual

@[expose] public section

/-!
# Compact-window first-jet estimate for finite Poisson scalars

This is the lower-order counterpart of the existing compact classical H²
estimate.  It keeps only the value and two first derivatives and therefore
retains the boundary H¹ scale.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff BigOperators

namespace SteklovLean.FinitePoissonFirstCompactWindowEstimate

open BoundaryCircle ActualBoundarySobolevScale
open HalfSpaceW22Extension HalfSpaceSmoothGreenWitness
open FullChartPlateauJetMultiplier
open ScaledClassicalJet
open SmoothPeriodicPlaneJet SmoothPeriodicCircleJet
open FinitePoissonClassicalJet FinitePoissonCircleJetIdentification
open FinitePoissonClassicalCompactEnergy PeriodicWindowEnergy
open FinitePoissonFirstJetEstimate ProductCollarFirstJetParseval
open ProductCollarFiniteCutoffPhysicalEnergy
open ProductCollarPoissonCutoffJet
open FiniteCircleSobolevSynthesis FullChartPhysicalSobolevSpace
open PlateauLaplacianResidual

/-- Value and both first derivatives on a compact physical tangential window,
with the inverse-angle chain-rule factor in the tangential slot. -/
def compactClassicalScaledFirstSliceEnergy (scale : ℝ) (K : Set ℝ)
    (f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  (∫ t in K, slice f s (t / scale + Real.pi) ^ 2) +
    (∫ t in K, slice (coordDeriv f 0) s (t / scale + Real.pi) ^ 2) +
    scale⁻¹ ^ 2 *
      (∫ t in K, slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2)

/-- The compact first-slice expression is exactly the pointwise lower-order
energy of the classical jet after the physical inverse-angle map. -/
theorem integral_firstEnergy_classicalJet_comp_physicalAngleMap_eq
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (scale : ℝ) {K : Set ℝ} (hK : IsCompact K) (s : ℝ) :
    (∫ t in K, firstEnergy
      (classicalJet (f ∘ physicalAngleMap scale) (cle.symm (s, t)))) =
        compactClassicalScaledFirstSliceEnergy scale K f s := by
  have hc (q : CoordinatePlane → ℝ) (hq : ContDiff ℝ 1 q) :
      IntegrableOn (fun t ↦ slice q s (t / scale + Real.pi) ^ 2) K := by
    exact ((hq.comp (cle.symm.contDiff.comp
      (contDiff_const.prodMk
        ((contDiff_id.div_const scale).add contDiff_const)))).continuous.pow 2).continuousOn.integrableOn_compact hK
  have h0 : ContDiff ℝ 1 (coordDeriv f 0) :=
    (coordDeriv_contDiff hf 0).of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (coordDeriv f 1) :=
    (coordDeriv_contDiff hf 1).of_le (by norm_num)
  simp_rw [classicalJet_comp_physicalAngleMap (hf.of_le (by norm_num)) scale]
  have hpoint (t : ℝ) :
      firstEnergy (rescaleJet scale
        (classicalJet f (physicalAngleMap scale (cle.symm (s, t))))) =
        slice f s (t / scale + Real.pi) ^ 2 +
          slice (coordDeriv f 0) s (t / scale + Real.pi) ^ 2 +
          scale⁻¹ ^ 2 * slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2 := by
    simp [firstEnergy, rescaleJet, factor, classicalJet, physicalAngleMap,
      slice, coordDeriv]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  unfold compactClassicalScaledFirstSliceEnergy
  rw [← integral_const_mul, ← integral_add (hc f (hf.of_le (by norm_num))) (hc _ h0),
    ]
  simpa only [Pi.add_apply] using
    integral_add ((hc f (hf.of_le (by norm_num))).add (hc _ h0))
      ((hc _ h1).const_mul (scale⁻¹ ^ 2))

/-- The compact first-jet energy varies continuously in the normal
coordinate for every smooth scalar. -/
theorem compactClassicalScaledFirstSliceEnergy_continuous
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (scale : ℝ)
    {K : Set ℝ} (hK : IsCompact K) :
    Continuous (compactClassicalScaledFirstSliceEnergy scale K f) := by
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hc (q : CoordinatePlane → ℝ) (hq : ContDiff ℝ ∞ q) :
      Continuous (fun p : ℝ × ℝ ↦
        slice q p.1 (p.2 / scale + Real.pi) ^ 2) := by
    unfold slice
    exact (hq.comp (cle.symm.contDiff.comp
      (contDiff_fst.prodMk ((contDiff_snd.div_const scale).add contDiff_const)))).continuous.pow 2
  have hv : Continuous (fun s ↦
      ∫ t in K, slice f s (t / scale + Real.pi) ^ 2) :=
    continuous_parametric_integral_of_continuous (hc f hf) hK
  have h0 : Continuous (fun s ↦
      ∫ t in K, slice (coordDeriv f 0) s (t / scale + Real.pi) ^ 2) :=
    continuous_parametric_integral_of_continuous (hc _ (hsmooth 0)) hK
  have h1 : Continuous (fun s ↦
      ∫ t in K, slice (coordDeriv f 1) s (t / scale + Real.pi) ^ 2) :=
    continuous_parametric_integral_of_continuous (hc _ (hsmooth 1)) hK
  unfold compactClassicalScaledFirstSliceEnergy
  exact (hv.add h0).add (continuous_const.mul h1)

/-- A compact window contained in `n` centered physical periods costs at
most `n` copies of the normalized first-jet circle energy. -/
theorem compactClassicalScaledFirstSliceEnergy_le
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi))
    {scale : ℝ} (hscale : 0 < scale) (s : ℝ) {K : Set ℝ} (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    compactClassicalScaledFirstSliceEnergy scale K f s ≤
      n * (2 * Real.pi * scale) * (1 + scale⁻¹ ^ 2) *
        classicalFirstSliceEnergy f s := by
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    coordDeriv_contDiff hf i
  have hperiodic (i : Fin 2) :
      TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  have hv := integral_slice_sq_scaled_le_n hf hp hscale s n hsub
  have h0 := integral_slice_sq_scaled_le_n (hsmooth 0) (hperiodic 0)
    hscale s n hsub
  have h1 := integral_slice_sq_scaled_le_n (hsmooth 1) (hperiodic 1)
    hscale s n hsub
  have hscale2 : 0 ≤ scale⁻¹ ^ 2 := sq_nonneg _
  have hA : 0 ≤ (n : ℝ) * (2 * Real.pi * scale) := by positivity
  have he0 : 0 ≤ sliceL2Energy f s := integral_nonneg fun _ ↦ sq_nonneg _
  have he1 : 0 ≤ sliceL2Energy (coordDeriv f 1) s :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hen : 0 ≤ sliceL2Energy (coordDeriv f 0) s :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hinner :
      sliceL2Energy f s + sliceL2Energy (coordDeriv f 0) s +
          scale⁻¹ ^ 2 * sliceL2Energy (coordDeriv f 1) s ≤
        (1 + scale⁻¹ ^ 2) *
          (sliceL2Energy f s + sliceL2Energy (coordDeriv f 1) s +
            sliceL2Energy (coordDeriv f 0) s) := by
    nlinarith [mul_nonneg hscale2 he0, mul_nonneg hscale2 hen]
  unfold compactClassicalScaledFirstSliceEnergy classicalFirstSliceEnergy
  calc
    _ ≤ n * ((2 * Real.pi * scale) * sliceL2Energy f s) +
        n * ((2 * Real.pi * scale) * sliceL2Energy (coordDeriv f 0) s) +
        scale⁻¹ ^ 2 *
          (n * ((2 * Real.pi * scale) * sliceL2Energy (coordDeriv f 1) s)) := by
      exact add_le_add (add_le_add hv h0)
        (mul_le_mul_of_nonneg_left h1 hscale2)
    _ = (n * (2 * Real.pi * scale)) *
        (sliceL2Energy f s + sliceL2Energy (coordDeriv f 0) s +
          scale⁻¹ ^ 2 * sliceL2Energy (coordDeriv f 1) s) := by ring
    _ ≤ (n * (2 * Real.pi * scale)) * ((1 + scale⁻¹ ^ 2) *
        (sliceL2Energy f s + sliceL2Energy (coordDeriv f 1) s +
          sliceL2Energy (coordDeriv f 0) s)) :=
      mul_le_mul_of_nonneg_left hinner hA
    _ = n * (2 * Real.pi * scale) * (1 + scale⁻¹ ^ 2) *
        (sliceL2Energy f s + sliceL2Energy (coordDeriv f 1) s +
          sliceL2Energy (coordDeriv f 0) s) := by ring

/-- For the actual finite Poisson scalar the compact-window first jet is
controlled, slice by slice, by the synthesized three-slot physical energy. -/
theorem compactClassicalScaledFirstSliceEnergy_finitePoisson_le
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (s : ℝ)
    {K : Set ℝ} (n : ℕ)
    (hsub : K ⊆ Icc (-(n * (scale * Real.pi))) (n * (scale * Real.pi))) :
    compactClassicalScaledFirstSliceEnergy scale K
        (unscaledFinitePoisson ha g N i) s ≤
      n * (2 * Real.pi * scale) * (1 + scale⁻¹ ^ 2) *
        firstPhysicalSliceEnergy
          ((finiteCutoffPoissonJet ha (g i) () N).slice s) := by
  have h := compactClassicalScaledFirstSliceEnergy_le
    (unscaledFinitePoisson_smooth ha g N i)
    (unscaledFinitePoisson_tangentiallyPeriodic ha g N i)
    hscale s n hsub
  rw [← firstPhysicalSliceEnergy_actualJet_eq
      (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s,
    actualJet_eq_finiteCutoffPoissonJet ha g N i s] at h
  exact h

/-- The compact-window first-jet estimate integrates over the collar and
sums over all local boundary components at the genuine lower H¹ scale. -/
theorem exists_sum_integral_compactClassicalScaledFirstSliceEnergy_le_H1
    {r : ℕ} {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (g : Data r (3 / 2)) (N : ℕ),
      (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        D * ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
  obtain ⟨n, hn, hsub⟩ := exists_nat_window_cover hK
    (mul_pos hscale Real.pi_pos)
  obtain ⟨C, hC, hjet⟩ := exists_collarCutoff_jet_bound ha
  let A : ℝ := n * (2 * Real.pi * scale) * (1 + scale⁻¹ ^ 2)
  let D : ℝ := A * (5 * a * C ^ 2)
  refine ⟨D, by dsimp [D, A]; positivity, fun g N ↦ ?_⟩
  have hslice (i : Fin r) (s : ℝ) :
      compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s ≤
        A * classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s := by
    exact compactClassicalScaledFirstSliceEnergy_le
      (unscaledFinitePoisson_smooth ha g N i)
      (unscaledFinitePoisson_tangentiallyPeriodic ha g N i)
      hscale s n hsub
  have hleft (i : Fin r) : IntervalIntegrable
      (compactClassicalScaledFirstSliceEnergy scale K
        (unscaledFinitePoisson ha g N i)) volume 0 a :=
    (compactClassicalScaledFirstSliceEnergy_continuous
      (unscaledFinitePoisson_smooth ha g N i) scale hK).intervalIntegrable 0 a
  have hright (i : Fin r) : IntervalIntegrable
      (fun s ↦ A * classicalFirstSliceEnergy
        (unscaledFinitePoisson ha g N i) s) volume 0 a := by
    have hc : Continuous (fun s ↦ classicalFirstSliceEnergy
        (unscaledFinitePoisson ha g N i) s) := by
      rw [show (fun s ↦ classicalFirstSliceEnergy
          (unscaledFinitePoisson ha g N i) s) =
          fun s ↦ firstPhysicalSliceEnergy
            ((finiteCutoffPoissonJet ha (g i) () N).slice s) by
        funext s
        rw [← firstPhysicalSliceEnergy_actualJet_eq
          (unscaledFinitePoisson_smooth ha g N i)
          (unscaledFinitePoisson_tangentiallyPeriodic ha g N i) s,
          actualJet_eq_finiteCutoffPoissonJet ha g N i s]]
      exact continuous_firstPhysicalSliceEnergy_finiteCutoffPoissonJet
        ha (g i) () N
    exact (hc.const_mul A).intervalIntegrable 0 a
  have hi (i : Fin r) :
      (∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        A * ∫ s in (0 : ℝ)..a,
          classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..a, A * classicalFirstSliceEnergy
          (unscaledFinitePoisson ha g N i) s :=
        intervalIntegral.integral_mono_on ha.le (hleft i) (hright i)
          (fun s hs ↦ hslice i s)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  calc
    (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        compactClassicalScaledFirstSliceEnergy scale K
          (unscaledFinitePoisson ha g N i) s) ≤
        ∑ i : Fin r, A * ∫ s in (0 : ℝ)..a,
          classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s :=
      Finset.sum_le_sum fun i _ ↦ hi i
    _ = A * (∑ i : Fin r, ∫ s in (0 : ℝ)..a,
        classicalFirstSliceEnergy (unscaledFinitePoisson ha g N i) s) := by
      rw [Finset.mul_sum]
    _ ≤ A * (5 * a * C ^ 2 *
        ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2) := by
      gcongr
      exact sum_integral_classicalFirstSliceEnergy_unscaledFinitePoisson_le
        ha hC hjet g N
    _ = D * ‖inclusion r (by norm_num : (1 : ℝ) ≤ 3 / 2) g‖ ^ 2 := by
      simp only [D]
      ring

end SteklovLean.FinitePoissonFirstCompactWindowEstimate

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonFirstCompactWindowEstimate.compactClassicalScaledFirstSliceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstCompactWindowEstimate.compactClassicalScaledFirstSliceEnergy_le

/-- info: 'SteklovLean.FinitePoissonFirstCompactWindowEstimate.exists_sum_integral_compactClassicalScaledFirstSliceEnergy_le_H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonFirstCompactWindowEstimate.exists_sum_integral_compactClassicalScaledFirstSliceEnergy_le_H1

end AxiomCheck
