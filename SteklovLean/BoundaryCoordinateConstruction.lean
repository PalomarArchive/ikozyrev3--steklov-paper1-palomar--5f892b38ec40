module

public import SteklovLean.CoordinateWeakSecondDerivatives
public import SteklovLean.BoundaryCoordinateCarrier
public import SteklovLean.Paper1CompatibleLaplacianCarrier

@[expose] public section

/-!
# Constructing boundary-compatible coordinate representatives

The coordinate fields are the actual differential and covariant Hessian of the
immersion. Their canonical chart coefficients, weak identities and measurable
readings are derived. No all-points cover by interior patches is assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.BoundaryCoordinateConstruction

open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open ImmersionCoordinateGradient ImmersionLeviCivita CoordinateWeakD1 CoordinateWeakD2
open CoordinateWeakSecondDerivatives CoordinateSemanticInvariantWeakW22
open CoordinateSemanticToInvariantWeakW22 BoundaryCoordinateCarrier BoundaryInteriorAtlas
open WeakCotangentGluing WeakCotangentRiemannian WeakCorrectedHessianGluing
open WeakCotangentTransition ClosableManifold
open GenuineWeakW22 LeviCompatibleWeakW22 ImmersionMinimalCoordinates Paper1CompatibleLaplacianCarrier

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I)

/-- The actual coordinate covector has the canonical classical chart
readings at every point of the honest interior patch. -/
theorem coordinateDifferential_eq_localCanonical (i : Fin 3)
    (b : Module.Basis (Fin 2) ℝ E) (c p : M)
    (hp : p ∈ chartPatch I c (chartU I c)) :
    coordinateDifferential F i p =
      localCotangentField I b c (coordinateWeakFirstCoefficient F i b c) p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hfirst (v : E) : coordinateChartFirst F i c p v =
      coordinateDifferential F i p (chartFrameFib I c p v) := by
    have h := fderiv_chartRep_immersionCoordinate_eq_coordinateDifferential_chartFrame I F i c hp.2 v
    rw [(extChartAt I c).left_inv hp.1] at h
    exact h
  simp only [localCotangentField, coordinateWeakFirstCoefficient, hfirst]
  exact (chartCovector_basisReadings_eq I b c p hp.1 (coordinateDifferential F i p)).symm

/-- All local semantic coordinate data are constructed from F. Only the
three global weighted integrability slots remain as inputs to this intermediate
constructor; they are supplied by the finite regular-end theorem below. -/
def canonicalBoundaryCoordinateOfSlots
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (C : CountableChartCover (M := M) I) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    MemLp (F.immersionCoordinate i) 2 (MS.mu0 I μ b rho δ) →
    MemLp (Pointwise.dfNorm I (F.immersionCoordinate i)) 2 (MS.mu1 I μ b rho δ) →
    MemLp (SecondOrderPre.hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (F.immersionCoordinate i)) 2 (MS.mu2 I μ b rho δ) →
    BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro h0 h1 h2
  let U := fun n ↦ chartPatch I (C.centres n) (chartU I (C.centres n))
  have hU : ∀ n, MeasurableSet (U n) := by
    intro n
    exact ((continuousOn_extChartAt (C.centres n)).isOpen_inter_preimage
      (isOpen_extChartAt_source (C.centres n)) (isOpen_chartU I (C.centres n))).measurableSet
  let G : ChartwiseMeasurableCotangentField I (MS.mu1 I μ b rho δ) b C.centres U :=
    { field := coordinateDifferential F i
      coeff := fun n ↦ coordinateWeakFirstCoefficient F i b (C.centres n)
      coeff_aestronglyMeasurable := fun n ↦
        (canonicalCoordinate_coefficients_aestronglyMeasurable F (MS.mu1 I μ b rho δ) i b (C.centres n)).1
      chart_reading := by
        intro n
        filter_upwards [ae_restrict_mem (hU n)] with p hp
        exact coordinateDifferential_eq_localCanonical F i b (C.centres n) p hp }
  let d1 : CoordinateWeakD1Package I μ b rho δ F i C.centres
      (fun n ↦ chartU I (C.centres n)) :=
    { glued := G
      field_ae_eq_coordinateDifferential := Filter.Eventually.of_forall (fun _ ↦ rfl)
      field_ae_eq_metricDualGradient := Filter.Eventually.of_forall
        (fun p ↦ coordinateDifferential_eq_metricDualGradient I F i p)
      weakNorm_memLp := h1
      actualDfNorm_memLp := h1 }
  let Q : ChartwiseAECovariantHessianField F (MS.mu2 I μ b rho δ) b C.centres U :=
    { field := coordinateIntrinsicHessian F i
      firstCoeff := fun n ↦ coordinateWeakFirstCoefficient F i b (C.centres n)
      secondCoeff := fun n ↦ coordinateWeakSecondCoefficient F i b (C.centres n)
      chart_reading := by
        intro n
        filter_upwards [ae_restrict_mem (hU n)] with p hp
        exact (localCorrectedHessian_coordinate_eq F i b (C.centres n) p hp.1).symm }
  let d2 : CoordinateWeakD2Package F μ (MS.mu2 I μ b rho δ) i b hE C.centres
      (fun n ↦ chartU I (C.centres n)) U :=
    { glued := Q
      first_coeff_measurable := fun n ↦
        (canonicalCoordinate_coefficients_aestronglyMeasurable F (MS.mu2 I μ b rho δ) i b (C.centres n)).1
      second_coeff_measurable := fun n ↦
        (canonicalCoordinate_coefficients_aestronglyMeasurable F (MS.mu2 I μ b rho δ) i b (C.centres n)).2.1
      weak_reading := fun n a d ↦
        canonicalCoordinate_hasWeakSecondLineDerivAtOnLocallyL2 F μ i b (C.centres n) a d
      field_ae_eq_coordinateHessian := Filter.Eventually.of_forall (fun _ ↦ rfl)
      field_ae_eq_gauss := Filter.Eventually.of_forall (fun p X Y ↦ coordinateIntrinsicHessian_eq_gauss F i p X Y)
      hessian_symmetric := coordinateIntrinsicHessian_symm F i
      weakNorm_memLp := by
        apply h2.ae_eq
        filter_upwards [] with p
        exact (intrinsicHessianHilbertSchmidtNorm_coordinate_eq F hE i p).symm
      actualNorm_memLp := h2 }
  exact
    { semantic := { d1 := d1, d2 := d2, value_mem := h0 }
      firstCoeff_eq := fun _ _ ↦ rfl
      corrected_coeff_measurable := fun n ↦
        (canonicalCoordinate_coefficients_aestronglyMeasurable F (MS.mu2 I μ b rho δ) i b (C.centres n)).2.2 }

/-- Finite regular graph-end data and a compact core provide every global
slot. The local derivative, coefficient measurability and compatibility inputs
of the boundary coordinate package have all been discharged above. -/
def canonicalBoundaryCoordinateOfFiniteLiteralGraphEnds
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hE : Module.finrank ℝ E = 2) (C : CountableChartCover (M := M) I) (i : Fin 3)
    {κ : Type*} [Fintype κ] :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ D : κ → RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum
        I μ b rho (inducedLeviConnection F) hE F,
      ∀ K : Set M, IsCompact K →
        (∀ q : Fin 3, K ∪ ⋃ e : κ, ((D e).transport q).endSet = Set.univ) →
        δ ∈ Ioo (-3 : ℝ) (-2 : ℝ) →
        BoundaryCoordinateSemanticPackage I μ b rho δ hE F C i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro D K hK hcover hδ
  apply canonicalBoundaryCoordinateOfSlots F μ b rho δ hE C i
  · exact CoordinateInvariantWeakW22.immersionCoordinate_value_memLp_two_of_finiteLiteralGraphEnds
      I μ b rho δ hrho hpos (inducedLeviConnection F) hE
      (inducedLeviConnection_contMDiff_zero F) F D hK hcover hδ i
  · exact WeakCotangentCountableL2.immersionCoordinate_dfNorm_memLp_two_of_finiteLiteralGraphEnds
      I μ b rho δ hrho hpos (inducedLeviConnection F) hE
      (inducedLeviConnection_contMDiff_zero F) F D hK hcover hδ i
  · exact immersionCoordinate_hessianHilbertSchmidtNorm_memLp_two_of_finiteLiteralGraphEnds
      μ b rho δ hrho hpos F hE D hK hcover hδ i

/-- All three actual coordinate restrictions inhabit the kernel of the
same completed compatible geometric Laplacian. Minimality and finite regular
end data are inputs; no ready weak-coordinate or harmonicity package is used. -/
def coordinateKernelOfFiniteLiteralGraphEnds
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hE : Module.finrank ℝ E = 2) (C : CountableChartCover (M := M) I)
    {κ : Type*} [Fintype κ] :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ D : κ → RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum
        I μ b rho (inducedLeviConnection F) hE F,
      ∀ K : Set M, IsCompact K →
        (∀ q : Fin 3, K ∪ ⋃ e : κ, ((D e).transport q).endSet = Set.univ) →
        δ ∈ Ioo (-3 : ℝ) (-2 : ℝ) → IsMinimalImmersion F hE →
        Fin 3 → LinearMap.ker
          ((inducedLaplacianFields I μ b F C rho δ hE).lap :
            UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →ₗ[ℝ]
              W02 I μ b rho (δ + 2)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro D K hK hcover hδ hminimal i
  let T := canonicalBoundaryCoordinateOfFiniteLiteralGraphEnds F μ b rho δ hrho hpos hE C i
    D K hK hcover hδ
  let u := pullbackBoundaryCoordinateToCompatible I μ b rho δ hE F C i T
  refine ⟨(u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)), ?_⟩
  change (inducedLaplacianFields I μ b F C rho δ hE).lap
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = 0
  rw [inducedLaplacianFields_coe]
  exact pullbackBoundaryCoordinate_trace_zero_of_minimal I μ b rho δ hE F C i T hminimal

/-- The completed kernel elements represent the original ambient coordinate
functions as scalar weighted L² classes on the whole surface. -/
theorem coordinateKernel_scalar_ae
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (δ : ℝ) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hE : Module.finrank ℝ E = 2) (C : CountableChartCover (M := M) I)
    {κ : Type*} [Fintype κ] :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (D : κ → RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum
        I μ b rho (inducedLeviConnection F) hE F)
      (K : Set M) (hK : IsCompact K)
      (hcover : ∀ q : Fin 3, K ∪ ⋃ e : κ, ((D e).transport q).endSet = Set.univ)
      (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (hminimal : IsMinimalImmersion F hE) (i : Fin 3),
      ((show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        inducedScalarProjection I μ b F C rho δ hE
          (coordinateKernelOfFiniteLiteralGraphEnds F μ b rho δ hrho hpos hE C
            D K hK hcover hδ hminimal i).1) : M → ℝ)
        =ᵐ[MS.mu0 I μ b rho δ] F.immersionCoordinate i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro D K hK hcover hδ hminimal i
  let T := canonicalBoundaryCoordinateOfFiniteLiteralGraphEnds F μ b rho δ hrho hpos hE C i
    D K hK hcover hδ
  let u := pullbackBoundaryCoordinateToCompatible I μ b rho δ hE F C i T
  exact CompatibleWeakLaplacian.completedValueToW02_coe_ae I μ b C F rho δ hE u

end SteklovLean.BoundaryCoordinateConstruction

/-- info: 'SteklovLean.BoundaryCoordinateConstruction.coordinateDifferential_eq_localCanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateConstruction.coordinateDifferential_eq_localCanonical

/-- info: 'SteklovLean.BoundaryCoordinateConstruction.canonicalBoundaryCoordinateOfSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateConstruction.canonicalBoundaryCoordinateOfSlots

/-- info: 'SteklovLean.BoundaryCoordinateConstruction.canonicalBoundaryCoordinateOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateConstruction.canonicalBoundaryCoordinateOfFiniteLiteralGraphEnds

/-- info: 'SteklovLean.BoundaryCoordinateConstruction.coordinateKernelOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateConstruction.coordinateKernelOfFiniteLiteralGraphEnds

/-- info: 'SteklovLean.BoundaryCoordinateConstruction.coordinateKernel_scalar_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCoordinateConstruction.coordinateKernel_scalar_ae
