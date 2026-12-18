module

public import SteklovLean.IndependentEndCoordinateAssembly
public import SteklovLean.FullChartGlobalSmoothTrace

@[expose] public section

/-!
# The original regular-end coordinates in the physical boundary trace carrier

The orthonormal graph basis determines a half-space model equivalence. Its
aligned basis is proved equal to the basis of the existing regular-end
construction. Thus the canonical coordinates, all their weighted slots and
their Laplacian kernels live in the same original completion used by the
physical traces. No coordinate membership or boundary reading is an input.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal

namespace SteklovLean.IndependentEndBoundaryCoordinates

open ImmersionCoordinates ImmersionPullbackMetric BoundaryInteriorAtlas
open FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open IndependentEndCoordinateAssembly RegularEndFramedConstruction RegularEndCutoffWeight RegularEndCompactCore
open BoundaryCoordinateConstruction BoundaryCoordinateCarrier LeviCompatibleWeakW22
open Paper1CompatibleLaplacianCarrier ImmersionMinimalCoordinates

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- The graph basis gives a concrete identification of the half-space model. -/
def modelEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] GraphBase :=
  RegularEndGraph.polarCoordinateOrthonormalBasis.repr.symm.toContinuousLinearEquiv

/-- The physical trace basis is exactly the regular-end coordinate basis. -/
theorem halfSpaceBasis_eq :
    halfSpaceBasis modelEquiv = RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis := by
  apply DFunLike.ext
  intro i
  change RegularEndGraph.polarCoordinateOrthonormalBasis.repr.symm
    ((EuclideanSpace.basisFun (Fin 2) ℝ) i) = RegularEndGraph.polarCoordinateOrthonormalBasis i
  rw [EuclideanSpace.basisFun_apply]
  exact RegularEndGraph.polarCoordinateOrthonormalBasis.repr_symm_single i

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) ∞ M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv))
  (hE : Module.finrank ℝ GraphBase = 2)
  {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
  (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
  (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
  (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
  (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ)
  (δ : ℝ) (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ))
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv))

/-- The previous geometric coordinate package is carried to the exactly
equal aligned basis of the physical trace construction. -/
def canonicalCoordinate (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    BoundaryCoordinateSemanticPackage ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv)
      volume (halfSpaceBasis modelEquiv) (globalWeight D R₀) δ hE F C i := by
  simpa only [halfSpaceBasis_eq] using
    IndependentEndCoordinateAssembly.canonicalCoordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i

/-- The actual weak coordinate, in the same completed source as both physical traces. -/
def coordinate (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Domain modelEquiv volume C F (globalWeight D R₀) δ hE := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let T := canonicalCoordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i
  exact (pullbackBoundaryCoordinateToCompatible ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv)
    volume (halfSpaceBasis modelEquiv) (globalWeight D R₀) δ hE F C i T :
      Domain modelEquiv volume C F (globalWeight D R₀) δ hE)

/-- The completed coordinate has its original scalar value on the full surface. -/
theorem coordinate_scalar_ae (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ((show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume
        (halfSpaceBasis modelEquiv) (globalWeight D R₀) δ) from
      CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv)
        volume (halfSpaceBasis modelEquiv) C F (globalWeight D R₀) δ hE
          (coordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i)) : M → ℝ)
      =ᵐ[MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume
        (halfSpaceBasis modelEquiv) (globalWeight D R₀) δ] F.immersionCoordinate i := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact CompatibleWeakLaplacian.completedValueToW02_coe_ae
    ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume (halfSpaceBasis modelEquiv) C F
      (globalWeight D R₀) δ hE _

set_option maxHeartbeats 800000 in
/-- Minimality puts these same coordinates in the original completed Laplacian kernel. -/
theorem lap_coordinate (hminimal : IsMinimalImmersion F hE) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase
        (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (inducedLaplacianFields ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume
      (halfSpaceBasis modelEquiv) F C (globalWeight D R₀) δ hE).lap
        (coordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i) = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase
      (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let T := canonicalCoordinate F hE D R₀ hdisj hDR hR₀ hproper hK hcover δ hδ C i
  change (inducedLaplacianFields ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume
    (halfSpaceBasis modelEquiv) F C (globalWeight D R₀) δ hE).lap
      (pullbackBoundaryCoordinateToCompatible ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv)
        volume (halfSpaceBasis modelEquiv) (globalWeight D R₀) δ hE F C i T :
          Domain modelEquiv volume C F (globalWeight D R₀) δ hE) = 0
  rw [inducedLaplacianFields_coe]
  exact pullbackBoundaryCoordinate_trace_zero_of_minimal
    ((𝓡∂ 2).transContinuousLinearEquiv modelEquiv) volume (halfSpaceBasis modelEquiv)
      (globalWeight D R₀) δ hE F C i T hminimal

end SteklovLean.IndependentEndBoundaryCoordinates

section AxiomCheck

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.modelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.modelEquiv

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.halfSpaceBasis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.halfSpaceBasis_eq

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.canonicalCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.canonicalCoordinate

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.coordinate

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.coordinate_scalar_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.coordinate_scalar_ae

/-- info: 'SteklovLean.IndependentEndBoundaryCoordinates.lap_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IndependentEndBoundaryCoordinates.lap_coordinate

end AxiomCheck
