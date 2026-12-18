module

public import SteklovLean.HalfSpaceDirichletOddLpExtensionOperator
public import SteklovLean.FullChartBoundaryNormalizedOddExtension

@[expose] public section

/-!
# Bounded normalized odd continuation of a boundary L2 right-hand side

The actual boundary normalizer, parity-correct odd continuation, and final
standard-plane identification are composed into one bounded operator.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryNormalizedOddL2Operator

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceDirichletOddExtension
open HalfSpaceDirichletOddLpExtensionOperator
open FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartBoundaryFrozenNormalizer FullChartBoundaryH2Rellich
open AffineHaarWeakTransport
open ImmersionCoordinates BoundaryInteriorAtlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Normalize the centered plane, perform the Dirichlet odd continuation,
and identify the result with the standard Fourier plane. -/
def normalizedOddL2PostOperator
    (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) :
    PlaneL2 →L[ℝ] Lp ℝ 2
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (transportL2 volume volume planeEquiv 0).comp
    ((oddLp 0).comp
      (transportL2 volume volume (boundaryNormalizerEquiv e C F P) 0))

/-- The postoperator has exactly the normalized odd representative appearing
in the boundary coefficient-absorption theorem. -/
theorem normalizedOddL2PostOperator_coe_ae
    (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) (f : PlaneL2) :
    (normalizedOddL2PostOperator e C F P f :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun y ↦ oddExtendValue
        (fun q ↦ (f : CoordinatePlane → ℝ)
          ((affine (boundaryNormalizerEquiv e C F P) 0).symm q))
        (planeEquiv.symm y) := by
  let Ln := boundaryNormalizerEquiv e C F P
  let nf := transportL2 volume volume Ln 0 f
  have hn := transportL2_coe_ae volume volume Ln 0 f
    (Filter.EventuallyEq.rfl : (f : CoordinatePlane → ℝ) =ᵐ[volume] f)
  have hodd0 := oddLp_coe_ae 0 nf
  have hcongr := oddJetExtension_congr_ae 0 hn
  have hodd : (oddLp 0 nf : CoordinatePlane → ℝ) =ᵐ[volume]
      oddExtendValue (fun q ↦ (f : CoordinatePlane → ℝ)
        ((affine Ln 0).symm q)) := by
    exact hodd0.trans hcongr
  have hstandard := transportL2_coe_ae volume volume planeEquiv 0
    (oddLp 0 nf) hodd
  rw [normalizedOddL2PostOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [hstandard] with y hy
  simpa only [Ln, nf, Function.comp_apply,
    AffineHaarWeakTransport.affine_symm_apply, sub_zero] using hy

/-- The normalized odd postoperator may be read using any almost-everywhere
representative of its input class. -/
theorem normalizedOddL2PostOperator_coe_ae_of
    (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) (f : PlaneL2)
    {g : CoordinatePlane → ℝ} (hfg : (f : CoordinatePlane → ℝ) =ᵐ[volume] g) :
    (normalizedOddL2PostOperator e C F P f :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      fun y ↦ oddExtendValue
        (fun q ↦ g ((boundaryNormalizerEquiv e C F P).symm q))
        (planeEquiv.symm y) := by
  let Ln := boundaryNormalizerEquiv e C F P
  let nf := transportL2 volume volume Ln 0 f
  have hn := transportL2_coe_ae volume volume Ln 0 f hfg
  have hodd0 := oddLp_coe_ae 0 nf
  have hcongr := oddJetExtension_congr_ae 0 hn
  have heq : g ∘ (affine Ln 0).symm = fun q ↦ g (Ln.symm q) := by
    funext q
    simp only [Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply,
      sub_zero]
  have hodd : (oddLp 0 nf : CoordinatePlane → ℝ) =ᵐ[volume]
      oddExtendValue (fun q ↦ g (Ln.symm q)) := by
    rw [← heq]
    exact hodd0.trans hcongr
  have hstandard := transportL2_coe_ae volume volume planeEquiv 0
    (oddLp 0 nf) hodd
  rw [normalizedOddL2PostOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [hstandard] with y hy
  simpa only [Ln, nf, Function.comp_apply,
    AffineHaarWeakTransport.affine_symm_apply, sub_zero] using hy

/-- Every normalized odd right-hand side is bounded by the operator norm of
the fixed geometric postprocessor. -/
theorem norm_normalizedOddL2PostOperator_le
    (C : CountableChartCover (M := M) I)
    (F : C2Immersion (M := M) I) (P : Patch I C) (f : PlaneL2) :
    ‖normalizedOddL2PostOperator e C F P f‖ ≤
      ‖normalizedOddL2PostOperator e C F P‖ * ‖f‖ :=
  (normalizedOddL2PostOperator e C F P).le_opNorm f

end SteklovLean.FullChartBoundaryNormalizedOddL2Operator

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator_coe_ae_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddL2Operator.normalizedOddL2PostOperator_coe_ae_of

/-- info: 'SteklovLean.FullChartBoundaryNormalizedOddL2Operator.norm_normalizedOddL2PostOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryNormalizedOddL2Operator.norm_normalizedOddL2PostOperator_le

end AxiomCheck
