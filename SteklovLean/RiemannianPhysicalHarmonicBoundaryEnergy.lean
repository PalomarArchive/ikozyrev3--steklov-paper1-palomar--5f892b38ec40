module

public import SteklovLean.RiemannianCenteredLocalizedBoundaryEquation
public import SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy
public import SteklovLean.BoundaryEnergyLocalization

@[expose] public section

/-!
# Boundary energy directly from physical harmonicity

This module composes the physical weak equation with the intrinsic localized
coefficient and the variable-coefficient difference-quotient estimate.  The
right-hand side is genuinely zero; no planar equation or load approximation
is left as an external premise.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T

/-- A physical weak equation whose source vanishes on the localization region
controls the localized tangential difference quotients of every compatible
half-plane second-order jet. -/
theorem uniform_of_local_source_zero
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I))
    (Ksource : Set M) (hKsource : IsCompact Ksource) (ρ : M → ℝ)
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (hchart : ∀ y ∈ range I, T y ∈ U →
      y ∈ (extChartAt I c).target)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (hψone : ∀ x ∈ U, ψ (q x) = 1)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → q x ∈ K ∧ q (tangentShift s x) ∈ K)
    (hplateau : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        ψ (q x) = 1 ∧ ψ (q (tangentShift s x)) = 1) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    MemLp ρ 2 ((Pointwise.riemannianMeasure I (b).addHaar b).restrict Ksource) →
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) =
        ∫ p in Ksource, ρ p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v p
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) →
    (∀ x ∈ U ∩ upperHalfPlane,
      (Ksource.indicator ρ)
        ((extChartAt I c).symm ((T).symm x)) = 0) →
    (∀ x ∈ U ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2
          ∂(volume.restrict upperHalfPlane)) ≤ N := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G hρ Hweak hsourcezero hgeq
  have horig :=
    RiemannianCenteredLocalizedBoundaryEquation.homogeneous_of_local_source_zero
      e c z metric hz Ksource hKsource ρ base ψ hψ hψc hψs U hchart
        hψone G hρ Hweak hsourcezero hgeq
  apply RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_localized_metric
    e c z base hvalue hK₀ hz₀ η hη hηc U hU hηU D hD hηsq hηderiv
      ψ hψ hψc hψs (fun _ ↦ 0) (fun _ _ ↦ 0)
      HalfSpaceWeakFirstApprox.zero
  · intro φ hφ hφc hφzero hφU
    simpa only [zero_mul, integral_zero] using
      horig φ (hφ.of_le (by norm_num)) hφc hφzero hφU
  · exact hK
  · exact hconv
  · exact hKT
  · exact hδ₀
  · exact hend
  · exact hplateau
  · exact hz

theorem uniform_of_physical_harmonicity
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (hchart : ∀ y ∈ range I, T y ∈ U →
      y ∈ (extChartAt I c).target)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (hψone : ∀ x ∈ U, ψ (q x) = 1)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → q x ∈ K ∧ q (tangentShift s x) ∈ K)
    (hplateau : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        ψ (q x) = 1 ∧ ψ (q (tangentShift s x)) = 1) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) = 0) →
    (∀ x ∈ U ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2
          ∂(volume.restrict upperHalfPlane)) ≤ N := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G Hweak hgeq
  apply uniform_of_local_source_zero e c z metric hz
    (∅ : Set M) isCompact_empty (fun _ ↦ 0) base hvalue hK₀ hz₀
      η hη hηc U hU hηU hchart D hD hηsq hηderiv ψ hψ hψc hψs
      hψone hK hconv hKT δ₀ hδ₀ hend hplateau G
  · simp
  · intro v
    exact ⟨(Hweak v).1, by simpa using (Hweak v).2⟩
  · simp
  · exact hgeq

/-- The boundary localization can be chosen from the chart geometry itself.
The resulting cutoff equals one near the boundary point and its tangential
second-derivative energy is uniformly bounded for small shifts. -/
theorem exists_localized_uniform_of_physical_harmonicity
    (metric : ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0) :
    let metricOne : ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p) :=
      { metric with contMDiff := metric.contMDiff.of_le (by simp) }
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I ∞ E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
    (∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I (b).addHaar b),
      Integrable (fun p ↦ G p (ContGrad.grad I
        (DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (b).addHaar b) v) p))
        (Pointwise.riemannianMeasure I (b).addHaar b) ∧
      (∫ p, G p (ContGrad.grad I
          (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (b).addHaar b) v) p)
          ∂(Pointwise.riemannianMeasure I (b).addHaar b)) = 0) →
    (∀ x ∈ upperHalfPlane,
      q x ∈ (extChartAt I c).target → ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x)) →
    ∃ (η : CoordinatePlane → ℝ) (δ N : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧ 0 < δ ∧ 0 < N ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2
          ∂(volume.restrict upperHalfPlane)) ≤ N := by
  dsimp only
  let metricOne : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    { metric with contMDiff := metric.contMDiff.of_le (by simp) }
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metricOne.inner, metricOne.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  intro G Hweak hgeq
  obtain ⟨δ₀, D, K, B, U, η, ψ, hδ₀, hD, hK, hconv, hKT, hU,
      hη, hηc, hηU, hηone, hηbounds, hηderiv, hchart, hB, hBT,
      hψ, hψc, hψsB, hlocal, _hunit, hplateau, hread⟩ :=
    BoundaryEnergyLocalization.exists_localization e c z hz hzb
  let W := BoundaryEnergyLocalization.plateauOpen e z U ψ
  have hW : IsOpen W :=
    BoundaryEnergyLocalization.isOpen_plateauOpen e z hU
  have hηW : tsupport η ∩ upperHalfPlane ⊆ W :=
    BoundaryEnergyLocalization.support_subset_plateauOpen e z hηU hlocal
  have hWchart : ∀ y ∈ range I, T y ∈ W →
      y ∈ (extChartAt I c).target :=
    BoundaryEnergyLocalization.plateauOpen_chart e c z hchart
  have hWone : ∀ x ∈ W, ψ (q x) = 1 := by
    intro x hx
    exact BoundaryEnergyLocalization.plateauOpen_one e z hx
  have hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target :=
    fun _ hx ↦ hBT (hψsB hx)
  have hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → q x ∈ K ∧ q (tangentShift s x) ∈ K := by
    intro x hx s hs
    have hh := hread (fun _ : M ↦ 0)
      (fun (_ : Fin 2) (_ : E) ↦ 0) x hx s hs
    exact ⟨hh.1, hh.2.1⟩
  have hgeqW : ∀ x ∈ W ∩ upperHalfPlane, ∀ j : Fin 2,
      g j x = InvariantFieldChartLimits.gradientFieldChartReading
        I b c G j (q x) := by
    intro x hx j
    apply hgeq x hx.2
    have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hzb hx.2
    apply hWchart (q x) hr
    simpa only [Homeomorph.apply_symm_apply] using hx.1
  obtain ⟨δ, N, hδ, hN, _hδle, henergy⟩ :=
    uniform_of_physical_harmonicity e c z metric hzb base hvalue hK₀ hz₀
      η hη hηc W hW hηW hWchart D hD.le (fun x ↦ (hηbounds x).2.2)
      hηderiv ψ hψ hψc hψs hWone hK hconv hKT δ₀ hδ₀ hend hplateau
      G Hweak hgeqW
  exact ⟨η, δ, N, hη, hηc, hηone, hδ, hN, henergy⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.uniform_of_local_source_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.uniform_of_local_source_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.uniform_of_physical_harmonicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.uniform_of_physical_harmonicity

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.exists_localized_uniform_of_physical_harmonicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryEnergy.exists_localized_uniform_of_physical_harmonicity
