module

public import SteklovLean.FullChartMetricConormal
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# The genuine boundary parameter of a full half-space chart

The affine trace parameter is transported back through the actual chart.
Although a full chart target is not open in the ambient model vector space,
its preimage on the boundary line is open in the real parameter. Smoothness
of this curve is proved using the inverse chart within the model range.
-/

noncomputable section

open Bundle Manifold Set Module Filter Function
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartBoundaryParameter

open FullChartAffineWeakJet FullChartMetricConormal AffineHaarWeakTransport
open HalfSpaceW22SeamClosure ImmersionCoordinates ImmersionChartConormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- The boundary line in the original model coordinates, centered at z. -/
def linePoint (t : ℝ) : E := z + t • halfSpaceBasis e 1

theorem linePoint_eq_inverse_affine (t : ℝ) :
    linePoint e z t = (affine (coordinateFrame e) (-coordinateFrame e z)).symm
      (boundaryPoint t) := by
  apply (affine (coordinateFrame e) (-coordinateFrame e z)).injective
  rw [Homeomorph.apply_symm_apply, affine_apply]
  simp only [linePoint, map_add, map_smul, coordinateFrame_basis]
  ext i
  fin_cases i <;> simp [coordinateAxis_apply, boundaryPoint]

theorem contDiff_linePoint : ContDiff ℝ ∞ (linePoint e z) := by
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem linePoint_mem_frontier
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (t : ℝ) :
    linePoint e z t ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
  have hz0 := coordinate_zero_of_model_boundary e z hz
  have hefr : frontier (e '' range (𝓡∂ 2)) = e '' frontier (range (𝓡∂ 2)) :=
    (e.toHomeomorph.image_frontier _).symm
  rw [ModelWithCorners.transContinuousLinearEquiv_range, hefr]
  refine ⟨e.symm (linePoint e z t), ?_, by simp⟩
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [linePoint, halfSpaceBasis_image, hz0]

theorem linePoint_mem_range
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (t : ℝ) :
    linePoint e z t ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) := by
  have h := frontier_subset_closure (linePoint_mem_frontier e z hz t)
  rwa [((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_range.closure_eq] at h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : M)

/-- Exactly those parameters for which the actual inverse chart is valid. -/
def parameterDomain : Set ℝ :=
  (linePoint e z) ⁻¹' (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target

/-- The physical curve underlying the line traces. -/
def physicalPoint (t : ℝ) : M :=
  (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm (linePoint e z t)

theorem zero_mem_parameterDomain
    (hz : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    0 ∈ parameterDomain e z c := by
  simpa only [parameterDomain, mem_preimage, linePoint, zero_smul, add_zero] using hz

/-- Relative openness of the full chart target gives actual openness on
the boundary parameter line. Boundary points have not been deleted. -/
theorem isOpen_parameterDomain
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    IsOpen (parameterDomain e z c) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have hline : Tendsto (linePoint e z) (𝓝 t)
      (𝓝[range ((𝓡∂ 2).transContinuousLinearEquiv e)] (linePoint e z t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(contDiff_linePoint e z).continuous.tendsto t,
      Filter.Eventually.of_forall (linePoint_mem_range e z hz)⟩
  exact hline (extChartAt_target_mem_nhdsWithin_of_mem ht)

theorem physicalPoint_mem_source {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    physicalPoint e z c t ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
  have h := (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).map_target ht
  rw [extChartAt_source] at h
  exact h

theorem physicalPoint_coordinates {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c (physicalPoint e z c t) =
      linePoint e z t :=
  (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).right_inv ht

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]

/-- Valid line parameters give actual manifold boundary points. -/
theorem physicalPoint_isBoundaryPoint
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint (physicalPoint e z c t) := by
  apply (((𝓡∂ 2).transContinuousLinearEquiv e).isBoundaryPoint_iff_of_mem_atlas
    (n := 1) (by decide) (chart_mem_atlas (EuclideanHalfSpace 2) c)
    (physicalPoint_mem_source e z c ht)).mpr
  change extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c (physicalPoint e z c t) ∈
    frontier (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
  have ht' : linePoint e z t ∈
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target := ht
  rw [physicalPoint_coordinates e z c ht, mem_frontier_iff_notMem_interior ht']
  intro h
  exact (linePoint_mem_frontier e z hz t).2
    (interior_mono (extChartAt_target_subset_range c) h)

/-- The physical boundary parameter is C¹ at every valid parameter,
using smoothness of the inverse chart only within the model range. -/
theorem contMDiffAt_physicalPoint
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (physicalPoint e z c) t := by
  have hInv := contMDiffWithinAt_extChartAt_symm_range (n := 1) c ht
  have hLine := ((contDiff_linePoint e z).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiff
  have h := hInv.comp t (hLine t)
    (show MapsTo (linePoint e z) univ (range ((𝓡∂ 2).transContinuousLinearEquiv e)) from
      fun s _ ↦ linePoint_mem_range e z hz s)
  exact h

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The actual metric conormal coefficient along the physical boundary parameter. -/
def lineCoeff (i : Fin 2) (t : ℝ) : ℝ :=
  conormalCoeff F (halfSpaceBasis e) c i (physicalPoint e z c t)

theorem contDiffAt_lineCoeff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) (i : Fin 2) :
    ContDiffAt ℝ 1 (lineCoeff e z c F i) t := by
  have hCoeff := contMDiffAt_conormalCoeff F (halfSpaceBasis e) c
    (physicalPoint e z c t) (physicalPoint_mem_source e z c ht) i
  have h := hCoeff.comp t (contMDiffAt_physicalPoint e z c hz ht)
  exact h.contDiffAt

/-- On every compact interval contained in the physical parameter domain,
the Lipschitz constant follows from the original C² immersion. -/
theorem exists_lipschitzOnWith_lineCoeff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {a b : ℝ} (hab : Icc a b ⊆ parameterDomain e z c) (i : Fin 2) :
    ∃ L : ℝ≥0, LipschitzOnWith L (lineCoeff e z c F i) (Icc a b) := by
  have h : ContDiffOn ℝ 1 (lineCoeff e z c F i) (Icc a b) :=
    fun t ht ↦ (contDiffAt_lineCoeff e z c F hz (hab ht) i).contDiffWithinAt
  exact h.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc

end SteklovLean.FullChartBoundaryParameter

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryParameter.linePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.linePoint

/-- info: 'SteklovLean.FullChartBoundaryParameter.linePoint_eq_inverse_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.linePoint_eq_inverse_affine

/-- info: 'SteklovLean.FullChartBoundaryParameter.contDiff_linePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.contDiff_linePoint

/-- info: 'SteklovLean.FullChartBoundaryParameter.linePoint_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.linePoint_mem_frontier

/-- info: 'SteklovLean.FullChartBoundaryParameter.linePoint_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.linePoint_mem_range

/-- info: 'SteklovLean.FullChartBoundaryParameter.parameterDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.parameterDomain

/-- info: 'SteklovLean.FullChartBoundaryParameter.physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.physicalPoint

/-- info: 'SteklovLean.FullChartBoundaryParameter.zero_mem_parameterDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.zero_mem_parameterDomain

/-- info: 'SteklovLean.FullChartBoundaryParameter.isOpen_parameterDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.isOpen_parameterDomain

/-- info: 'SteklovLean.FullChartBoundaryParameter.physicalPoint_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.physicalPoint_mem_source

/-- info: 'SteklovLean.FullChartBoundaryParameter.physicalPoint_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.physicalPoint_coordinates

/-- info: 'SteklovLean.FullChartBoundaryParameter.physicalPoint_isBoundaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.physicalPoint_isBoundaryPoint

/-- info: 'SteklovLean.FullChartBoundaryParameter.contMDiffAt_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.contMDiffAt_physicalPoint

/-- info: 'SteklovLean.FullChartBoundaryParameter.lineCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.lineCoeff

/-- info: 'SteklovLean.FullChartBoundaryParameter.contDiffAt_lineCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.contDiffAt_lineCoeff

/-- info: 'SteklovLean.FullChartBoundaryParameter.exists_lipschitzOnWith_lineCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryParameter.exists_lipschitzOnWith_lineCoeff

end AxiomCheck
