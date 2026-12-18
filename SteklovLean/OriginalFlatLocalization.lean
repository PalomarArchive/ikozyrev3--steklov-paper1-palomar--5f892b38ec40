module

public import SteklovLean.OriginalWeakFluxL2
public import SteklovLean.InvariantWeakCoefficientBounds
public import SteklovLean.PlaneFlatBuffer

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff
namespace SteklovLean.OriginalFlatLocalization
open InvariantFieldChartLimits RiemannianGradient
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)

/-- A prescribed compact pair buffer has a genuine model-chart scalar cutoff
which is one near its entire inverse image and is supported in the interior chart. -/
theorem exists_cutoff {B : Set (ℝ × ℝ)} (hB : IsCompact B)
    (hBU : B ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ ClosableManifold.chartU I c ∧
      ∀ y ∈ B, ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1 := by
  have hK := hB.image (BasisPairJacobian.toPair b).symm.continuous
  have hKU : (BasisPairJacobian.toPair b).symm '' B ⊆ ClosableManifold.chartU I c := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨x, hx, he⟩ := hBU hy
    simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hx
  obtain ⟨ψ, hψ, hc, hs, hone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open hK
      (ClosableManifold.isOpen_chartU I c) hKU
  exact ⟨ψ, hψ, hc, hs, fun y hy ↦ eventually_nhdsSet_iff_forall.mp hone _
    (mem_image_of_mem _ hy)⟩

/-- The same first Leibniz reading used by the original energy approximation. -/
def first (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (z : E) : ℝ :=
  ψ z * G ((extChartAt I c).symm z)
    (frame (trivializationAt E (TangentSpace I (M := M)) c) b i ((extChartAt I c).symm z)) +
    fderiv ℝ ψ z (b i) * f z

/-- On the flat region the full Leibniz reading is the original weak coordinate
covector reading, with the actual chart frame equality proved on the chart source. -/
theorem first_eq (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) {z : E} (hz : z ∈ ClosableManifold.chartU I c)
    (hψ : ψ =ᶠ[𝓝 z] fun _ ↦ 1) :
    first I b c ψ f G i z = gradientFieldChartReading I b c G i z := by
  have hd : fderiv ℝ ψ z = 0 := by rw [hψ.fderiv_eq]; simp
  have hp : (extChartAt I c).symm z ∈ (extChartAt I c).source :=
    (extChartAt I c).map_target (ChartBridge.chartU_subset_target'' I c hz)
  simp only [first, hψ.self_of_nhds, hd, ContinuousLinearMap.zero_apply, one_mul, zero_mul, add_zero]
  unfold gradientFieldChartReading
  rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c _ hp i]

/-- Both scalar and first coordinate differences agree with the unlocalized
readings when the two actual inverse-basis points lie in the flat chart region. -/
theorem differences (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (y v : ℝ × ℝ) (h : ℝ)
    (h0 : (BasisPairJacobian.toPair b).symm y ∈ ClosableManifold.chartU I c)
    (h1 : (BasisPairJacobian.toPair b).symm (y + h • v) ∈ ClosableManifold.chartU I c)
    (hψ0 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (hψ1 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm (y + h • v))] fun _ ↦ 1) :
    PlaneDifferenceIntegration.quotient (fun x ↦ ψ ((BasisPairJacobian.toPair b).symm x) *
      f ((BasisPairJacobian.toPair b).symm x)) v h y =
      PlaneDifferenceIntegration.quotient (fun x ↦ f ((BasisPairJacobian.toPair b).symm x)) v h y ∧
    PlaneDifferenceIntegration.quotient (fun x ↦ first I b c ψ f G i ((BasisPairJacobian.toPair b).symm x)) v h y =
      PlaneDifferenceIntegration.quotient (fun x ↦ gradientFieldChartReading I b c G i
        ((BasisPairJacobian.toPair b).symm x)) v h y := by
  constructor
  · simp only [PlaneDifferenceIntegration.quotient, hψ0.self_of_nhds, hψ1.self_of_nhds, one_mul]
  · simp only [PlaneDifferenceIntegration.quotient, first_eq I b c ψ f G i h0 hψ0,
      first_eq I b c ψ f G i h1 hψ1]

/-- The original metric flux is exactly its actual coefficient matrix applied
to the localized first readings on the flat region. -/
theorem flux_eq (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (i : Fin 2)
    {z : E} (hz : z ∈ ClosableManifold.chartU I c) (hψ : ψ =ᶠ[𝓝 z] fun _ ↦ 1) :
    OriginalWeakFluxL2.flux b F c G i z =
      ∑ j : Fin 2, ImmersionFluxDerivatives.fluxCoeff F b c i j ((extChartAt I c).symm z) *
        first I b c ψ f G j z := by
  simp only [first_eq I b c ψ f G _ hz hψ, OriginalWeakFluxL2.flux]

/-- Exact matrix representation at both shifted points makes the original
flux difference equal the matrix flux difference of localized first readings. -/
theorem flux_difference (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (y v : ℝ × ℝ) (h : ℝ)
    (h0 : (BasisPairJacobian.toPair b).symm y ∈ ClosableManifold.chartU I c)
    (h1 : (BasisPairJacobian.toPair b).symm (y + h • v) ∈ ClosableManifold.chartU I c)
    (hψ0 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (hψ1 : ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm (y + h • v))] fun _ ↦ 1) :
    PlaneDifferenceIntegration.quotient (fun x ↦ OriginalWeakFluxL2.flux b F c G i
      ((BasisPairJacobian.toPair b).symm x)) v h y =
    PlaneDifferenceIntegration.quotient (fun x ↦ ∑ j : Fin 2,
      ImmersionFluxDerivatives.fluxCoeff F b c i j
        ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm x)) *
      first I b c ψ f G j ((BasisPairJacobian.toPair b).symm x)) v h y := by
  unfold PlaneDifferenceIntegration.quotient
  dsimp only
  rw [flux_eq I b c F ψ f G i h0 hψ0, flux_eq I b c F ψ f G i h1 hψ1]

end SteklovLean.OriginalFlatLocalization

/-- info: 'SteklovLean.OriginalFlatLocalization.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.exists_cutoff

/-- info: 'SteklovLean.OriginalFlatLocalization.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.first

/-- info: 'SteklovLean.OriginalFlatLocalization.first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.first_eq

/-- info: 'SteklovLean.OriginalFlatLocalization.differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.differences

/-- info: 'SteklovLean.OriginalFlatLocalization.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.flux_eq

/-- info: 'SteklovLean.OriginalFlatLocalization.flux_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalFlatLocalization.flux_difference
