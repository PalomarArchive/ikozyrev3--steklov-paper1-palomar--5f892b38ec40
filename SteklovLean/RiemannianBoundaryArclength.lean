module

public import SteklovLean.RiemannianBoundarySmooth
public import SteklovLean.RiemannianSmoothBoundaryDensity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Local arclength coordinates for the original intrinsic metric

Integrating the SAME positive smooth density used in the physical boundary
measure produces actual smooth local coordinates with smooth inverse.
No arclength parametrization, component circle or spectral model is assumed.
The construction is local: closing up a whole component remains separate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace SteklovLean.RiemannianBoundaryArclength
open RiemannianBoundaryAtlas RiemannianBoundaryLength RiemannianSmoothBoundaryDensity
open FullChartBoundaryParameter FullChartBoundaryTransition SmoothMetricEnergyMeasure
open FullChartAffineWeakJet ImmersionChartConormal IsManifold
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The primitive of the original metric density, centred at the actual boundary point. -/
def arclength (c : (I).boundary X) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, density e (metricOne e g) (centre e c) (c : X) u

theorem arclength_zero (c : (I).boundary X) : arclength e g c 0 = 0 := by
  simp [arclength]

/-- The derivative is exactly the original density, on an interval contained in
its actual chart domain. Integrability on the entire integration segment is proved. -/
theorem hasDerivAt_arclength (c : (I).boundary X) {a b t : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hD : Ioo a b ⊆ parameterDomain e (centre e c) (c : X)) (ht : t ∈ Ioo a b) :
    HasDerivAt (arclength e g c) (density e (metricOne e g) (centre e c) (c : X) t) t := by
  have hρ := (contDiffOn_density e g (centre e c) (c : X)
    (centre_mem_frontier e c)).continuousOn
  have hseg : uIcc (0 : ℝ) t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset h0 ht
  have hint : IntervalIntegrable (density e (metricOne e g) (centre e c) (c : X)) volume 0 t :=
    (hρ.mono (hseg.trans hD)).intervalIntegrable
  have hρJ := hρ.mono hD
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hρJ.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hρJ.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem contDiffOn_arclength (c : (I).boundary X) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hD : Ioo a b ⊆ parameterDomain e (centre e c) (c : X)) :
    ContDiffOn ℝ ∞ (arclength e g c) (Ioo a b) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
  refine ⟨fun t ht ↦ (hasDerivAt_arclength e g c h0 hD ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply ((contDiffOn_density e g (centre e c) (c : X)
    (centre_mem_frontier e c)).mono hD).congr
  intro t ht
  exact (hasDerivAt_arclength e g c h0 hD ht).deriv

/-- Positivity of the genuine density makes arclength strictly increasing. -/
theorem strictMonoOn_arclength (c : (I).boundary X) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo a b)
    (hD : Ioo a b ⊆ parameterDomain e (centre e c) (c : X)) :
    StrictMonoOn (arclength e g c) (Ioo a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (contDiffOn_arclength e g c h0 hD).continuousOn
  intro t ht
  have ht' : t ∈ Ioo a b := interior_subset ht
  rw [(hasDerivAt_arclength e g c h0 hD ht').deriv]
  exact density_pos e (metricOne e g) (centre e c) (c : X) (hD ht')

/-- An actual local arclength coordinate at EVERY original boundary point.
Its source stays in the original chart; both directions are smooth; the
inverse derivative normalizes the original metric density to one. -/
theorem exists_arclength_coordinate (c : (I).boundary X) :
    ∃ A : OpenPartialHomeomorph ℝ ℝ,
      0 ∈ A.source ∧ A.source ⊆ parameterDomain e (centre e c) (c : X) ∧
      (A : ℝ → ℝ) = arclength e g c ∧ A 0 = 0 ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ t ∈ A.source, HasDerivAt A
        (density e (metricOne e g) (centre e c) (c : X) t) t) ∧
      (∀ s ∈ A.target, HasDerivAt A.symm
        (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ s) ∧
      (∀ s ∈ A.target,
        density e (metricOne e g) (centre e c) (c : X) (A.symm s) * deriv A.symm s = 1) := by
  have hzero : (0 : ℝ) ∈ parameterDomain e (centre e c) (c : X) :=
    zero_mem_parameterDomain e (centre e c) (c : X)
      ((extChartAt I (c : X)).map_source (by simp only [extChartAt_source]; exact chart_self_mem e c))
  obtain ⟨a,b,h0,hD⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_parameterDomain e (centre e c) (c : X) (centre_mem_frontier e c)).mem_nhds hzero)
  have hA := contDiffOn_arclength e g c h0 hD
  have hd := hasDerivAt_arclength e g c h0 hD h0
  have hp := (density_pos e (metricOne e g) (centre e c) (c : X) hzero).ne'
  have hs := (hA.contDiffAt (isOpen_Ioo.mem_nhds h0)).hasStrictDerivAt' hd (by simp)
  let raw := (hs.hasStrictFDerivAt_equiv hp).toOpenPartialHomeomorph (arclength e g c)
  let A := raw.restr (Ioo a b)
  have hsrc : A.source = raw.source ∩ Ioo a b := raw.restr_source' _ isOpen_Ioo
  have hsub : A.source ⊆ Ioo a b := by rw [hsrc]; exact inter_subset_right
  have hcoe : (A : ℝ → ℝ) = arclength e g c := rfl
  have hder : ∀ t ∈ A.source, HasDerivAt A
      (density e (metricOne e g) (centre e c) (c : X) t) t :=
    fun t ht ↦ hasDerivAt_arclength e g c h0 hD (hsub ht)
  have hinv : ∀ s ∈ A.target, HasDerivAt A.symm
      (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ s := by
    intro s hs
    have ht := hD (hsub (A.map_target hs))
    exact A.hasDerivAt_symm hs
      (density_pos e (metricOne e g) (centre e c) (c : X) ht).ne'
      (hder _ (A.map_target hs))
  refine ⟨A, ?_, hsub.trans hD, hcoe, arclength_zero e g c,
    hA.mono hsub, ?_, hder, hinv, ?_⟩
  · rw [hsrc]
    exact ⟨(hs.hasStrictFDerivAt_equiv hp).mem_toOpenPartialHomeomorph_source,h0⟩
  · intro s hs
    have ht := hsub (A.map_target hs)
    exact (A.contDiffAt_symm_deriv
      (density_pos e (metricOne e g) (centre e c) (c : X) (hD ht)).ne'
      hs (hder _ (A.map_target hs))
      (hA.contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
  · intro s hs
    rw [(hinv s hs).deriv]
    exact mul_inv_cancel₀ (density_pos e (metricOne e g) (centre e c) (c : X)
      (hD (hsub (A.map_target hs)))).ne'

/-- The inverse-density derivative gives unit speed for the actual physical
curve, measured in the original metric tensor. -/
theorem unit_speed_of_inverse_derivative (c : (I).boundary X)
    (A : OpenPartialHomeomorph ℝ ℝ)
    (hD : A.source ⊆ parameterDomain e (centre e c) (c : X))
    {s : ℝ} (hs : s ∈ A.target)
    (hi : HasDerivAt A.symm
      (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ s) :
    let γ := physicalPoint e (centre e c) (c : X) ∘ A.symm
    g.inner (γ s) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) = 1 := by
  dsimp only
  have ht := hD (A.map_target hs)
  have hP := (contMDiffAt_physicalPoint_smooth e (centre e c) (c : X)
    (centre_mem_frontier e c) ht).mdifferentiableAt (by simp)
  have hchain : mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X) ∘ A.symm) s 1 =
      (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ •
      axis (halfSpaceBasis e) (c : X) 1 (physicalPoint e (centre e c) (c : X) (A.symm s)) := by
    have hi1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) A.symm s 1 =
        (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ := by
      rw [mfderiv_eq_fderiv]
      change deriv A.symm s = _
      exact hi.deriv
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X)) (A.symm s)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) A.symm s 1) :=
        DFunLike.congr_fun (mfderiv_comp s hP hi.differentiableAt.mdifferentiableAt) 1
      _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e (centre e c) (c : X)) (A.symm s)
          ((density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ • (1 : ℝ)) := by
        rw [hi1]
        simp only [smul_eq_mul,mul_one]
      _ = _ := by
        rw [map_smul, FullChartBoundaryLength.mfderiv_physicalPoint_one e (centre e c) (c : X)
          (centre_mem_frontier e c) ht]

  rw [hchain]
  have hsq : density e (metricOne e g) (centre e c) (c : X) (A.symm s) ^ 2 =
      metricCoeff e (metricOne e g) (c : X) 1 1
        (physicalPoint e (centre e c) (c : X) (A.symm s)) :=
    Real.sq_sqrt (le_of_lt (metricCoeff_diag_pos e (metricOne e g) (c : X) _
      (physicalPoint_mem_source e (centre e c) (c : X) ht) 1))
  have hp := (density_pos e (metricOne e g) (centre e c) (c : X) ht).ne'
  simp only [map_smul, smul_apply, smul_eq_mul]
  change _ * (_ * metricCoeff e (metricOne e g) (c : X) 1 1 _) = 1
  simp only [Function.comp_apply]
  rw [← hsq]
  field_simp

/-- The local coordinates act on the ORIGINAL boundary subtype, and their
inverse curves on the surface have unit speed in the ORIGINAL metric. -/
theorem exists_physical_arclength_chart (c : (I).boundary X) :
    let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
    ∃ B : OpenPartialHomeomorph ((I).boundary X) ℝ,
      c ∈ B.source ∧ B c = 0 ∧
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ B B.source ∧
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ B.symm B.target ∧
      ContMDiffOn 𝓘(ℝ,ℝ) I ∞ (Subtype.val ∘ B.symm) B.target ∧
      (∀ s ∈ B.target,
        g.inner ((B.symm s : (I).boundary X) : X)
          (mfderiv 𝓘(ℝ,ℝ) I (Subtype.val ∘ B.symm) s 1)
          (mfderiv 𝓘(ℝ,ℝ) I (Subtype.val ∘ B.symm) s 1) = 1) ∧
      ∃ A : OpenPartialHomeomorph ℝ ℝ,
        A.source ⊆ parameterDomain e (centre e c) (c : X) ∧
        ContDiffOn ℝ ∞ A A.source ∧
        ContDiffOn ℝ ∞ A.symm A.target ∧
        (∀ t ∈ A.source, HasDerivAt A
          (density e (metricOne e g) (centre e c) (c : X) t) t) ∧
        (∀ s ∈ A.target, HasDerivAt A.symm
          (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ s) ∧
        B = (chart e c).trans A := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  let : IsManifold 𝓘(ℝ,ℝ) ∞ ((I).boundary X) := RiemannianBoundarySmooth.smooth_boundary e
  change ∃ B : OpenPartialHomeomorph ((I).boundary X) ℝ, _
  obtain ⟨A,h0,hD,hA,hA0,hAf,hAi,hder,hinv,hunit⟩ := exists_arclength_coordinate e g c
  let B := (chart e c).trans A
  have hc0 : (chart e c) c = 0 := by
    change _ - _ = 0
    exact sub_self _
  have hBf : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ B B.source :=
    hAf.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left)
      (fun _ ht ↦ ht.2)
  have hBi : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ B.symm B.target :=
    contMDiffOn_chart_symm.comp (hAi.contMDiffOn.mono inter_subset_left)
      (fun _ ht ↦ ht.2)
  refine ⟨B, ⟨chart_self_mem e c, ?_⟩, ?_, hBf, hBi,
    RiemannianBoundarySmooth.contMDiff_inclusion e |>.comp_contMDiffOn hBi, ?_, ?_⟩
  · change (chart e c) c ∈ A.source
    rwa [hc0]
  · change A ((chart e c) c) = 0
    rw [hc0, hA0]
  · intro s hs
    have he : (Subtype.val ∘ B.symm : ℝ → X) =ᶠ[𝓝 s]
        physicalPoint e (centre e c) (c : X) ∘ A.symm := by
      filter_upwards [B.open_target.mem_nhds hs] with t ht
      exact inverse_coe e c ht.2
    have hv := unit_speed_of_inverse_derivative e g c A hD hs.1 (hinv s hs.1)
    dsimp only at hv
    have hd : @Eq (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℝ) I (Subtype.val ∘ B.symm) s)
        (mfderiv 𝓘(ℝ, ℝ) I (physicalPoint e (centre e c) (c : X) ∘ A.symm) s) :=
      he.mfderiv_eq
    rw [← he.eq_of_nhds, ← hd] at hv
    exact hv
  · exact ⟨A, hD, hAf, hAi, hder, hinv, rfl⟩

/-- A chosen actual physical arclength chart at each original boundary point. -/
def metricChart (c : (I).boundary X) : OpenPartialHomeomorph ((I).boundary X) ℝ := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  exact Classical.choose (exists_physical_arclength_chart e g c)

theorem metricChart_oriented_factorization (c : (I).boundary X) :
    ∃ A : OpenPartialHomeomorph ℝ ℝ,
      A.source ⊆ parameterDomain e (centre e c) (c : X) ∧
      ContDiffOn ℝ ∞ A A.source ∧
      ContDiffOn ℝ ∞ A.symm A.target ∧
      (∀ t ∈ A.source, HasDerivAt A
        (density e (metricOne e g) (centre e c) (c : X) t) t) ∧
      (∀ s ∈ A.target, HasDerivAt A.symm
        (density e (metricOne e g) (centre e c) (c : X) (A.symm s))⁻¹ s) ∧
      metricChart e g c = (chart e c).trans A := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  exact (Classical.choose_spec (exists_physical_arclength_chart e g c)).2.2.2.2.2.2

theorem metricChart_self_mem (c : (I).boundary X) : c ∈ (metricChart e g c).source := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  exact (Classical.choose_spec (exists_physical_arclength_chart e g c)).1

theorem metricChart_self_zero (c : (I).boundary X) : (metricChart e g c) c = 0 := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  exact (Classical.choose_spec (exists_physical_arclength_chart e g c)).2.1

/-- Smooth compatibility of actual arclength charts is derived in the original
boundary atlas, before constructing the new atlas. -/
theorem contDiffOn_metricChart_transition (c d : (I).boundary X) :
    ContDiffOn ℝ ∞ ((metricChart e g c).symm.trans (metricChart e g d))
      ((metricChart e g c).symm.trans (metricChart e g d)).source := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  let : IsManifold 𝓘(ℝ,ℝ) ∞ ((I).boundary X) := RiemannianBoundarySmooth.smooth_boundary e
  have hC := (Classical.choose_spec (exists_physical_arclength_chart e g c)).2.2.2.1
  have hD := (Classical.choose_spec (exists_physical_arclength_chart e g d)).2.2.1
  exact (hD.comp (hC.mono inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn

/-- A globally covering atlas of actual original-metric arclength charts.
This does not assert a periodic parametrization of a whole component. -/
@[instance_reducible]
def metricChartedSpace : ChartedSpace ℝ ((I).boundary X) where
  atlas := range (metricChart e g)
  chartAt := metricChart e g
  mem_chart_source := metricChart_self_mem e g
  chart_mem_atlas c := ⟨c,rfl⟩

theorem smooth_arclength_boundary :
    let : ChartedSpace ℝ ((I).boundary X) := metricChartedSpace e g
    IsManifold 𝓘(ℝ,ℝ) ∞ ((I).boundary X) := by
  let : ChartedSpace ℝ ((I).boundary X) := metricChartedSpace e g
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨d,rfl⟩ := hb
  simpa using contDiffOn_metricChart_transition e g c d

/-- Every inverse chart of the constructed atlas has physical unit speed. -/
theorem unit_speed_metricChart (c : (I).boundary X) {s : ℝ}
    (hs : s ∈ (metricChart e g c).target) :
    let γ := Subtype.val ∘ (metricChart e g c).symm
    g.inner (γ s) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) (mfderiv 𝓘(ℝ,ℝ) I γ s 1) = 1 := by
  let : ChartedSpace ℝ ((I).boundary X) := RiemannianBoundaryAtlas.chartedSpace e
  exact (Classical.choose_spec (exists_physical_arclength_chart e g c)).2.2.2.2.2.1 s hs

end SteklovLean.RiemannianBoundaryArclength

/-- info: 'SteklovLean.RiemannianBoundaryArclength.arclength_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.arclength_zero

/-- info: 'SteklovLean.RiemannianBoundaryArclength.hasDerivAt_arclength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.hasDerivAt_arclength

/-- info: 'SteklovLean.RiemannianBoundaryArclength.contDiffOn_arclength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.contDiffOn_arclength

/-- info: 'SteklovLean.RiemannianBoundaryArclength.strictMonoOn_arclength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.strictMonoOn_arclength

/-- info: 'SteklovLean.RiemannianBoundaryArclength.exists_arclength_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.exists_arclength_coordinate

/-- info: 'SteklovLean.RiemannianBoundaryArclength.unit_speed_of_inverse_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.unit_speed_of_inverse_derivative

/-- info: 'SteklovLean.RiemannianBoundaryArclength.exists_physical_arclength_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.exists_physical_arclength_chart

/-- info: 'SteklovLean.RiemannianBoundaryArclength.metricChart_self_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.metricChart_self_mem

/-- info: 'SteklovLean.RiemannianBoundaryArclength.metricChart_self_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.metricChart_self_zero

/-- info: 'SteklovLean.RiemannianBoundaryArclength.metricChart_oriented_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.metricChart_oriented_factorization

/-- info: 'SteklovLean.RiemannianBoundaryArclength.contDiffOn_metricChart_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.contDiffOn_metricChart_transition

/-- info: 'SteklovLean.RiemannianBoundaryArclength.smooth_arclength_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.smooth_arclength_boundary

/-- info: 'SteklovLean.RiemannianBoundaryArclength.unit_speed_metricChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryArclength.unit_speed_metricChart
