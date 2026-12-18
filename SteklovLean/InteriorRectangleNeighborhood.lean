module

public import SteklovLean.InteriorOverlapRectangle

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorRectangleNeighborhood
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every original interior point has a compact translated chart rectangle
neighbourhood inside any prescribed open neighbourhood, entirely within the
true interior chart target. Its centre is the original point. -/
theorem exists_rectangle (k : M) (hk : k ∈ (I).interior M)
    {V : Set M} (hV : IsOpen V) (hkV : k ∈ V) :
    ∃ p : ℝ × ℝ, ∃ r > 0,
      (∀ z ∈ (Icc 0 (2*r)).prod (Icc 0 (2*r)),
        fromPair e (p+z) ∈ interior (extChartAt I k).target) ∧
      (let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
       q (r,r) = k ∧ IsCompact (q '' ((Icc 0 (2*r)).prod (Icc 0 (2*r)))) ∧
         q '' ((Icc 0 (2*r)).prod (Icc 0 (2*r))) ∈ 𝓝 k ∧
         q '' ((Icc 0 (2*r)).prod (Icc 0 (2*r))) ⊆ V) := by
  let v := (fromPair e).symm (extChartAt I k k)
  let q₀ := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e z)
  let U := (fromPair e) ⁻¹' interior (extChartAt I k).target
  have hU : IsOpen U := isOpen_interior.preimage (fromPair e).continuous
  have hv : v ∈ U := by
    change fromPair e ((fromPair e).symm (extChartAt I k k)) ∈ interior (extChartAt I k).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (I).isInteriorPoint_iff.mp hk
  have hq₀ : ContinuousOn q₀ U := (continuousOn_extChartAt_symm k).comp
    (fromPair e).continuous.continuousOn (fun z hz ↦ interior_subset hz)
  have hqv : q₀ v = k := by
    change (extChartAt I k).symm (fromPair e ((fromPair e).symm (extChartAt I k k))) = k
    rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I k).left_inv (mem_extChartAt_source k)]
  have hnear : U ∩ q₀ ⁻¹' V ∈ 𝓝 v := inter_mem (hU.mem_nhds hv)
    ((hq₀.continuousAt (hU.mem_nhds hv)).preimage_mem_nhds (by rw [hqv]; exact hV.mem_nhds hkV))
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := s/2
  let p := v - (r,r)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r < s := by dsimp [r]; linarith
  have hshift : ∀ z ∈ (Icc 0 (2*r)).prod (Icc 0 (2*r)), p+z ∈ U ∩ q₀ ⁻¹' V := by
    intro z hz
    apply hball
    change dist (p+z) v < s
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    change |(v.1-r+z.1)-v.1| < s ∧ |(v.2-r+z.2)-v.2| < s
    constructor
    · exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩) hrs
    · exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩) hrs
  have hT : ∀ z ∈ (Icc 0 (2*r)).prod (Icc 0 (2*r)),
      fromPair e (p+z) ∈ interior (extChartAt I k).target := fun z hz ↦ (hshift z hz).1
  let q := fun z : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+z))
  have hcentre : q (r,r) = k := by
    have hp : p+(r,r) = v := sub_add_cancel _ _
    change q₀ (p+(r,r)) = k
    rw [hp,hqv]
  have hq : ContinuousOn q ((Icc 0 (2*r)).prod (Icc 0 (2*r))) :=
    (continuousOn_extChartAt_symm k).comp
      ((fromPair e).continuous.comp (continuous_const.add continuous_id)).continuousOn
      (fun z hz ↦ interior_subset (hT z hz))
  refine ⟨p,r,hr,hT,hcentre,(isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hq,?_,?_⟩
  · have hN := InteriorOverlapRectangle.image_mem_nhds e k p 0 (2*r) 0 (2*r)
      ⟨hr,by linarith⟩ ⟨hr,by linarith⟩
      (interior_subset (hT (r,r) ⟨⟨hr.le,by linarith⟩,⟨hr.le,by linarith⟩⟩))
    change q '' ((Icc 0 (2*r)).prod (Icc 0 (2*r))) ∈ 𝓝 (q (r,r)) at hN
    rwa [hcentre] at hN
  · rintro x ⟨z,hz,rfl⟩
    exact (hshift z hz).2

end SteklovLean.InteriorRectangleNeighborhood

/-- info: 'SteklovLean.InteriorRectangleNeighborhood.exists_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorRectangleNeighborhood.exists_rectangle
