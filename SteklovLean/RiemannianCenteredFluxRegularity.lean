module

public import SteklovLean.HalfSpaceTangentCoefficientBound
public import SteklovLean.RiemannianFluxRegularity
public import SteklovLean.OriginalCenteredFluxRegularity
public import SteklovLean.BoundaryNormalDerivativeClosure

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Set Manifold Module MeasureTheory
open scoped Topology Manifold ContDiff
namespace SteklovLean.RiemannianCenteredFluxRegularity
open FullChartAffineWeakJet RiemannianChartFlux
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakDeriv
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

variable [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]


local notation "T" z => AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)

variable [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The actual coefficients remain C1 on the entire centered chart target. -/
theorem regular (c : M) (z : E) (i j : Fin 2) :
    ContDiffOn ℝ 1
      (fun x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x)))
      ((T z).symm ⁻¹' (extChartAt I c).target) := by
  have ht : ContDiff ℝ 1 (T z).symm := by
    change ContDiff ℝ 1 (fun x ↦ (T z).symm x)
    simp only [AffineHaarWeakTransport.affine_symm_apply]
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (RiemannianFluxRegularity.regular I (halfSpaceBasis e) c i j).comp
    ht.contDiffOn (fun _ hx ↦ hx)

/-- Positivity is derived from the intrinsic metric, also at the boundary. -/
theorem diagonal_pos (c : M) (z : E)
    (i : Fin 2) {x : HalfSpaceW22Extension.CoordinatePlane}
    (hx : x ∈ (T z).symm ⁻¹' (extChartAt I c).target) :
    0 < fluxCoeff I (halfSpaceBasis e) c i i ((extChartAt I c).symm ((T z).symm x)) := by
  have hp : (extChartAt I c).symm ((T z).symm x) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hx
  exact (RiemannianChartFlux.flux_posDef I (halfSpaceBasis e) c _ hp).diag_pos

/-- Inversion of the real normal coefficient needs no extra nonvanishing premise. -/
theorem inverse_regular (c : M) (z : E) :
    ContDiffOn ℝ 1
      (fun x ↦ (fluxCoeff I (halfSpaceBasis e) c 0 0 ((extChartAt I c).symm ((T z).symm x)))⁻¹)
      ((T z).symm ⁻¹' (extChartAt I c).target) := by
  exact (regular e c z 0 0).inv (fun x hx ↦ (diagonal_pos e c z 0 hx).ne')


/-- Normal closure for the intrinsic metric coefficients. All coefficient
regularity, uniqueness, and nonvanishing are discharged geometrically. The
common readings, load, regions, and weak equation remain explicit inputs. -/
theorem close (c : M) (z : E) {K U : Set CoordinatePlane} (hK : IsCompact K) (hKS : K ⊆ ((T z).symm ⁻¹' (extChartAt I c).target))
    (hU : IsOpen U) (hUK : U ⊆ K) (hUS : U ⊆ interior ((T z).symm ⁻¹' (extChartAt I c).target))
    (J H : Fin 2 → CoordinatePlane → ℝ)
    (R M : CoordinatePlane → ℝ)
    (hJL : ∀ j, MemLp (J j) 2 (volume.restrict K))
    (hHL : ∀ j, MemLp (H j) 2 (volume.restrict K))
    (hRL : MemLp R 2 (volume.restrict K)) (hML : MemLp M 2 (volume.restrict K))
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 volume (J 1) M (coordinateAxis 0) U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, (fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) i j x*J j x)*fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x*φ x) :
    let G := fun x ↦ -R x-∑ j : Fin 2,
      ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 1 j x*H j x+J j x*fderivWithin ℝ ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 1 j) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 1))
    let N := fun x ↦ ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 x)⁻¹*(G x-((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 1 x*M x+J 1 x*
      fderivWithin ℝ ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 1) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 0))) +
      ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 x*J 0 x)*fderivWithin ℝ (fun y ↦ ((fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 y)⁻¹) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 0)
    MemLp N 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume (J 0) N (coordinateAxis 0) U := by
  exact BoundaryNormalDerivativeClosure.close hK hKS (OriginalCenteredFluxRegularity.uniqueDiff e c z) hU hUK hUS
    (fun i j x ↦ fluxCoeff I (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) J H R M (regular e c z)
    (fun x hx ↦ (diagonal_pos e c z 0 hx).ne') hJL hHL hRL hML hJ hmixed he

end SteklovLean.RiemannianCenteredFluxRegularity

/-- info: 'SteklovLean.RiemannianCenteredFluxRegularity.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredFluxRegularity.regular

/-- info: 'SteklovLean.RiemannianCenteredFluxRegularity.diagonal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredFluxRegularity.diagonal_pos

/-- info: 'SteklovLean.RiemannianCenteredFluxRegularity.inverse_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredFluxRegularity.inverse_regular

/-- info: 'SteklovLean.RiemannianCenteredFluxRegularity.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredFluxRegularity.close
