module

public import SteklovLean.RegularEndWeightedCoordinateSlots
public import SteklovLean.InducedDerivativeSlotsLinear
public import SteklovLean.BoundaryCoordinateConstruction

@[expose] public section

/-!
# Original coordinates on independently framed regular ends

All three weighted slots are assembled on the original induced geometry.
The finite end frames, exterior regular heights and proper immersion supply
the estimates and compact cover. Minimality then puts the canonical weak
coordinate functions in the same completed geometric Laplacian kernel.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.IndependentEndCoordinateAssembly

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionEuclideanFrame ImmersionFrameWeightedGeometry InducedDerivativeSlotsLinear
open RegularEndWeightedCoordinateSlots RegularEndCompactCore RegularEndFramedConstruction
open RegularEndCutoffWeight SecondOrderPre
open BoundaryCoordinateConstruction BoundaryCoordinateCarrier BoundaryInteriorAtlas
open LeviCompatibleWeakW22 Paper1CompatibleLaplacianCarrier ImmersionMinimalCoordinates
open GenuineWeakW22

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ GraphBase = 2)

/-- Both original coordinate derivatives have their local slots on each
end, in the original metric and with the one common global weight. -/
theorem original_coordinate_derivativeSlots_on_end
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R < S)
    (hS : 2 * R₀ e ≤ S) {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let U := (framedDatum (D e) hRS).identification.toSmooth.toImmersed.endSet
    C2DerivativeSlots F hE
      ((inducedWeightedMeasure F volume b (globalWeight D R₀) (2 * δ + 2)).restrict U)
      ((inducedWeightedMeasure F volume b (globalWeight D R₀) (2 * δ + 4)).restrict U)
      (F.immersionCoordinate i) := by
  let G := postcompose F (D e).frame
  let a := frameCoefficient (D e).frame.symm i
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let U := (framedDatum (D e) hRS).identification.toSmooth.toImmersed.endSet
  let ν₁ := (inducedWeightedMeasure F volume b (globalWeight D R₀) (2 * δ + 2)).restrict U
  let ν₂ := (inducedWeightedMeasure F volume b (globalWeight D R₀) (2 * δ + 4)).restrict U
  have hframe (j : Fin 3) : C2DerivativeSlots F hE ν₁ ν₂ (G.immersionCoordinate j) := by
    have hs := framed_coordinate_memLp_on_end F hE D R₀ hdisj e hR₀ hRS hS hδ j
    exact ⟨G.immersionCoordinate_contMDiff_two j, hs.2.1, hs.2.2⟩
  have hsum := C2DerivativeSlots.sum F hE Finset.univ
    (fun j ↦ a j • G.immersionCoordinate j) (fun j ↦ (hframe j).smul F hE (a j))
  have hc := C2DerivativeSlots.const F hE ν₁ ν₂ (ambientCoordinate i ((D e).frame.symm 0))
  have heq : F.immersionCoordinate i =
      (∑ j, a j • G.immersionCoordinate j) + (fun _ ↦ ambientCoordinate i ((D e).frame.symm 0)) := by
    funext p
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      immersionCoordinate_from_postcompose F (D e).frame i p
  rw [heq]
  exact hsum.add F hE hc

/-- All original-coordinate weighted L² slots on the whole surface are
derived from finite independent regular ends, the common weight and properness. -/
theorem original_coordinate_weightedSlots
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ)
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let rho := globalWeight D R₀
    MemLp (F.immersionCoordinate i) 2 (inducedWeightedMeasure F volume b rho (2 * δ)) ∧
      MemLp (inducedDifferentialNorm F (F.immersionCoordinate i)) 2
        (inducedWeightedMeasure F volume b rho (2 * δ + 2)) ∧
      MemLp (inducedHessianNorm F hE (F.immersionCoordinate i)) 2
        (inducedWeightedMeasure F volume b rho (2 * δ + 4)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let rho := globalWeight D R₀
  have hRS : ∀ e, (D e).R < 2 * R₀ e := by
    intro e
    have := hDR e
    have := hR₀ e
    linarith
  obtain ⟨K', hK', _, hcover'⟩ := exists_compact_core_with_framed_data
    D (fun e ↦ 2 * R₀ e) hRS hproper hK hcover
  have hc := F.immersionCoordinate_contMDiff_two i
  have hd := ContGrad.continuous_dfNorm_of_contMDiff I
    (show ContMDiff I 𝓘(ℝ, ℝ) 1 (F.immersionCoordinate i) from hc.of_le (by norm_num))
  have hh := hessianHilbertSchmidtNorm_continuous I hE (inducedLeviConnection F)
    (inducedLeviConnection_contMDiff_zero F) (ContGrad.contMDiff_grad_of_contMDiff_two I hc)
  have hcore := CoordinateWeightedIntegrability.compactCore_exactWeightedSlots
    I (volume : Measure GraphBase) b (δ := δ)
    (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p))
    hK' (Complex.continuous_ofReal.comp hc.continuous)
    (Complex.continuous_ofReal.comp hd) (Complex.continuous_ofReal.comp hh)
  have assemble (u : M → ℝ) (ν : Measure M) (hu : Continuous u)
      (hcompact : IntegrableOn (fun p ↦ ‖u p‖ ^ 2) K' ν)
      (hend : ∀ e, MemLp u 2
        (ν.restrict (framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet)) :
      MemLp u 2 ν := by
    have hends : IntegrableOn (fun p ↦ ‖u p‖ ^ 2)
        (⋃ e, (framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet) ν := by
      apply integrableOn_finite_iUnion.mpr
      intro e
      exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 (hend e)
    have hall := hcompact.union hends
    rw [hcover', integrableOn_univ] at hall
    exact (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2 hall
  refine ⟨original_coordinate_value_memLp F hE D R₀ hdisj hDR hR₀ hproper hK hcover hδ i,
    ?_, ?_⟩
  · apply assemble (Pointwise.dfNorm I (F.immersionCoordinate i)) (MS.mu1 I volume b rho δ) hd
    · simpa only [Function.comp_apply, Complex.norm_real] using hcore.2.1
    · intro e
      exact (original_coordinate_derivativeSlots_on_end F hE D R₀ hdisj e
        (zero_lt_one.trans (hR₀ e)) (hRS e) le_rfl hδ i).d1
  · apply assemble (hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
      (F.immersionCoordinate i)) (MS.mu2 I volume b rho δ) hh
    · simpa only [Function.comp_apply, Complex.norm_real] using hcore.2.2
    · intro e
      exact (original_coordinate_derivativeSlots_on_end F hE D R₀ hdisj e
        (zero_lt_one.trans (hR₀ e)) (hRS e) le_rfl hδ i).d2

section Kernel

variable {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
  (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
  (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
  (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
  (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ)
  (δ : ℝ) (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
  (C : CountableChartCover (M := M) I)

/-- The actual original coordinate and both canonical weak derivatives,
constructed from independent end geometry without supplied analytic slots. -/
def canonicalCoordinate (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    BoundaryCoordinateSemanticPackage I (volume : Measure GraphBase)
      RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis (globalWeight D R₀) δ hE F C i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hs := original_coordinate_weightedSlots F hE D R₀ hdisj hDR hR₀ hproper hK hcover hδ i
  exact canonicalBoundaryCoordinateOfSlots F (volume : Measure GraphBase)
    RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis (globalWeight D R₀) δ hE C i
    hs.1 hs.2.1 hs.2.2

variable (hminimal : IsMinimalImmersion F hE)

/-- Original coordinates inhabit the kernel of the completed geometric
Laplacian on the same boundary-compatible carrier as its proved lap field. -/
def coordinateKernel :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let rho := globalWeight D R₀
    Fin 3 → LinearMap.ker ((inducedLaplacianFields I volume b F C rho δ hE).lap :
      UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) volume rho δ hE) →ₗ[ℝ]
        W02 I volume b rho (δ + 2)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let rho := globalWeight D R₀
  dsimp only
  intro i
  let T := canonicalCoordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i
  let u := pullbackBoundaryCoordinateToCompatible I volume b rho δ hE F C i T
  refine ⟨(u : UniformSpace.Completion
    (CompatibleWeakW22 I b F (C.fullAtlas I) volume rho δ hE)), ?_⟩
  change (inducedLaplacianFields I volume b F C rho δ hE).lap
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) volume rho δ hE)) = 0
  rw [inducedLaplacianFields_coe]
  exact pullbackBoundaryCoordinate_trace_zero_of_minimal I volume b rho δ hE F C i T hminimal

/-- The scalar realization of each constructed kernel element is exactly
the original coordinate as a global weighted L² equivalence class. -/
theorem coordinateKernel_scalar_ae (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let rho := globalWeight D R₀
    ((show Lp ℝ 2 (MS.mu0 I volume b rho δ) from
      inducedScalarProjection I volume b F C rho δ hE
        (coordinateKernel F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C hminimal i).1) : M → ℝ)
      =ᵐ[MS.mu0 I volume b rho δ] F.immersionCoordinate i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let rho := globalWeight D R₀
  let T := canonicalCoordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i
  let u := pullbackBoundaryCoordinateToCompatible I volume b rho δ hE F C i T
  exact CompatibleWeakLaplacian.completedValueToW02_coe_ae I volume b C F rho δ hE u

/-- The exact dependent lap/xco fragment, now constructed from independent
regular ends on the original immersion and the common paper cutoff weight. -/
def coordinateCarrier :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let rho := globalWeight D R₀
    Paper1CoordinateCarrierAdapter.Paper1CoordinateCarrierFields
      (UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) volume rho δ hE))
      (W02 I volume b rho (δ + 2)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact
    { lap := (inducedLaplacianFields I volume RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
        F C (globalWeight D R₀) δ hE).lap
      xco := coordinateKernel F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C hminimal }

/-- The coordinate record retains the already constructed geometric lap;
there is no change of operator or family of separate end operators. -/
theorem coordinateCarrier_lap :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (coordinateCarrier F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C hminimal).lap =
      (inducedLaplacianFields I volume RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
        F C (globalWeight D R₀) δ hE).lap := by
  rfl

end Kernel

end SteklovLean.IndependentEndCoordinateAssembly

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.original_coordinate_derivativeSlots_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.original_coordinate_derivativeSlots_on_end

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.original_coordinate_weightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.original_coordinate_weightedSlots

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.canonicalCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.canonicalCoordinate

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.coordinateKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.coordinateKernel

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.coordinateKernel_scalar_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.coordinateKernel_scalar_ae

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.coordinateCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.coordinateCarrier

/-- info: 'SteklovLean.IndependentEndCoordinateAssembly.coordinateCarrier_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndCoordinateAssembly.coordinateCarrier_lap
