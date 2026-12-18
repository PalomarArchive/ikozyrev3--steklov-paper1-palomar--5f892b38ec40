module

public import SteklovLean.HalfSpaceTangentCoefficientBound
public import SteklovLean.ImmersionFluxPositive
public import SteklovLean.BoundaryNormalDerivativeClosure

@[expose] public section

noncomputable section
open Set Manifold Module MeasureTheory
open scoped Topology Manifold ContDiff
namespace SteklovLean.OriginalCenteredFluxRegularity
open FullChartAffineWeakJet ImmersionCoordinates ImmersionFluxDerivatives
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakDeriv
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

variable [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]


local notation "T" z => AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- The centered full target retains uniqueness of within derivatives. -/
theorem uniqueDiff (c : M) (z : E) :
    UniqueDiffOn ℝ ((T z).symm ⁻¹' (extChartAt I c).target) := by
  have hi : (T z) '' (extChartAt I c).target =
      (T z).symm ⁻¹' (extChartAt I c).target := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(T z).symm x, hx, (T z).apply_symm_apply x⟩
  rw [← hi]
  apply (show UniqueDiffOn ℝ (extChartAt I c).target from uniqueDiffOn_extChartAt_target c).image
    (f' := fun _ ↦ (coordinateFrame e).toContinuousLinearMap)
  · intro x hx
    exact ((coordinateFrame e).hasFDerivAt.add_const _).hasFDerivWithinAt
  · intro x hx
    exact (coordinateFrame e).surjective.denseRange

/-- The actual coefficients remain C1 on the entire centered chart target. -/
theorem regular (F : C2Immersion (M := M) I) (c : M) (z : E) (i j : Fin 2) :
    ContDiffOn ℝ 1
      (fun x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x)))
      ((T z).symm ⁻¹' (extChartAt I c).target) := by
  have ht : ContDiff ℝ 1 (T z).symm := by
    change ContDiff ℝ 1 (fun x ↦ (T z).symm x)
    simp only [AffineHaarWeakTransport.affine_symm_apply]
    exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (BoundaryFluxDifferenceBound.regular F (halfSpaceBasis e) c i j).comp
    ht.contDiffOn (fun _ hx ↦ hx)

/-- Positivity is derived from the original immersion, also at the boundary. -/
theorem diagonal_pos (F : C2Immersion (M := M) I) (c : M) (z : E)
    (i : Fin 2) {x : HalfSpaceW22Extension.CoordinatePlane}
    (hx : x ∈ (T z).symm ⁻¹' (extChartAt I c).target) :
    0 < fluxCoeff F (halfSpaceBasis e) c i i ((extChartAt I c).symm ((T z).symm x)) := by
  have hp : (extChartAt I c).symm ((T z).symm x) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hx
  exact (ImmersionFluxPositive.flux_posDef F (halfSpaceBasis e) c _ hp).diag_pos

/-- Inversion of the real normal coefficient needs no extra nonvanishing premise. -/
theorem inverse_regular (F : C2Immersion (M := M) I) (c : M) (z : E) :
    ContDiffOn ℝ 1
      (fun x ↦ (fluxCoeff F (halfSpaceBasis e) c 0 0 ((extChartAt I c).symm ((T z).symm x)))⁻¹)
      ((T z).symm ⁻¹' (extChartAt I c).target) := by
  exact (regular e F c z 0 0).inv (fun x hx ↦ (diagonal_pos e F c z 0 hx).ne')


/-- Normal closure for the original immersion coefficients. All coefficient
regularity, uniqueness, and nonvanishing are discharged geometrically. The
common readings, load, regions, and weak equation remain explicit inputs. -/
theorem close (F : C2Immersion (M := M) I) (c : M) (z : E) {K U : Set CoordinatePlane} (hK : IsCompact K) (hKS : K ⊆ ((T z).symm ⁻¹' (extChartAt I c).target))
    (hU : IsOpen U) (hUK : U ⊆ K) (hUS : U ⊆ interior ((T z).symm ⁻¹' (extChartAt I c).target))
    (J H : Fin 2 → CoordinatePlane → ℝ)
    (R M : CoordinatePlane → ℝ)
    (hJL : ∀ j, MemLp (J j) 2 (volume.restrict K))
    (hHL : ∀ j, MemLp (H j) 2 (volume.restrict K))
    (hRL : MemLp R 2 (volume.restrict K)) (hML : MemLp M 2 (volume.restrict K))
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 volume (J 1) M (coordinateAxis 0) U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, (fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) i j x*J j x)*fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x*φ x) :
    let G := fun x ↦ -R x-∑ j : Fin 2,
      ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 1 j x*H j x+J j x*fderivWithin ℝ ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 1 j) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 1))
    let N := fun x ↦ ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 x)⁻¹*(G x-((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 1 x*M x+J 1 x*
      fderivWithin ℝ ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 1) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 0))) +
      ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 x*J 0 x)*fderivWithin ℝ (fun y ↦ ((fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) 0 0 y)⁻¹) ((T z).symm ⁻¹' (extChartAt I c).target) x (coordinateAxis 0)
    MemLp N 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume (J 0) N (coordinateAxis 0) U := by
  exact BoundaryNormalDerivativeClosure.close hK hKS (uniqueDiff e c z) hU hUK hUS
    (fun i j x ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T z).symm x))) J H R M (regular e F c z)
    (fun x hx ↦ (diagonal_pos e F c z 0 hx).ne') hJL hHL hRL hML hJ hmixed he

end SteklovLean.OriginalCenteredFluxRegularity

/-- info: 'SteklovLean.OriginalCenteredFluxRegularity.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredFluxRegularity.regular

/-- info: 'SteklovLean.OriginalCenteredFluxRegularity.diagonal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredFluxRegularity.diagonal_pos

/-- info: 'SteklovLean.OriginalCenteredFluxRegularity.inverse_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredFluxRegularity.inverse_regular

/-- info: 'SteklovLean.OriginalCenteredFluxRegularity.uniqueDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredFluxRegularity.uniqueDiff

/-- info: 'SteklovLean.OriginalCenteredFluxRegularity.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredFluxRegularity.close
