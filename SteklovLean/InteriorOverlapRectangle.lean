module

public import SteklovLean.InteriorPairScalarReading
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.InteriorOverlapRectangle

/-- An open set meeting the interior of a rectangle contains a positive
closed subrectangle around that meeting point, strictly inside the large one. -/
theorem exists_subrectangle {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {z : ℝ × ℝ} (hz : z ∈ U) {R S : ℝ}
    (hx : z.1 ∈ Ioo 0 R) (hy : z.2 ∈ Ioo 0 S) :
    ∃ a b c d : ℝ, 0 < a ∧ a < z.1 ∧ z.1 < b ∧ b < R ∧
      0 < c ∧ c < z.2 ∧ z.2 < d ∧ d < S ∧ (Icc a b).prod (Icc c d) ⊆ U := by
  have hopen : IsOpen (U ∩ (Ioo 0 R).prod (Ioo 0 S)) :=
    hU.inter (isOpen_Ioo.prod isOpen_Ioo)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz,hx,hy⟩
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s < r := by dsimp [s]; linarith
  have hrect : (Icc (z.1-s) (z.1+s)).prod (Icc (z.2-s) (z.2+s)) ⊆
      U ∩ (Ioo 0 R).prod (Ioo 0 S) := by
    intro w hw
    apply hball
    change dist w z < r
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · apply lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩) hsr
    · apply lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩) hsr
  have hlo := hrect (show (z.1-s,z.2-s) ∈
      (Icc (z.1-s) (z.1+s)).prod (Icc (z.2-s) (z.2+s)) from
    ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩)
  have hhi := hrect (show (z.1+s,z.2+s) ∈
      (Icc (z.1-s) (z.1+s)).prod (Icc (z.2-s) (z.2+s)) from
    ⟨⟨by linarith,le_rfl⟩,⟨by linarith,le_rfl⟩⟩)
  exact ⟨z.1-s,z.1+s,z.2-s,z.2+s,hlo.2.1.1,by linarith,by linarith,hhi.2.1.2,
    hlo.2.2.1,by linarith,by linarith,hhi.2.2.2,fun w hw ↦ (hrect hw).1⟩

open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A genuine open physical overlap meeting the interior of a chart rectangle
contains the exact image of a positive smaller rectangle. No choice of an
anchor region is imposed as an additional geometric premise. -/
theorem exists_physical_subrectangle (k : M) (p : ℝ × ℝ) (R S : ℝ)
    (hT : ∀ z ∈ (Icc 0 R).prod (Icc 0 S),
      fromPair e (p+z) ∈ interior (extChartAt I k).target)
    {V : Set M} (hV : IsOpen V) {z : ℝ × ℝ}
    (hx : z.1 ∈ Ioo 0 R) (hy : z.2 ∈ Ioo 0 S)
    (hz : (extChartAt I k).symm (fromPair e (p+z)) ∈ V) :
    ∃ a b c d : ℝ, 0 < a ∧ a < z.1 ∧ z.1 < b ∧ b < R ∧
      0 < c ∧ c < z.2 ∧ z.2 < d ∧ d < S ∧
      (fun w : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+w))) ''
        ((Icc a b).prod (Icc c d)) ⊆ V := by
  let q := fun w : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+w))
  let U := (fun w : ℝ × ℝ ↦ fromPair e (p+w)) ⁻¹' interior (extChartAt I k).target
  have hU : IsOpen U := isOpen_interior.preimage
    ((fromPair e).continuous.comp (continuous_const.add continuous_id))
  have hq : ContinuousOn q U := (continuousOn_extChartAt_symm k).comp
    ((fromPair e).continuous.comp (continuous_const.add continuous_id)).continuousOn
    (fun w hw ↦ interior_subset hw)
  have hzU : z ∈ U := hT z ⟨⟨hx.1.le,hx.2.le⟩,⟨hy.1.le,hy.2.le⟩⟩
  have hnear : q ⁻¹' V ∈ 𝓝 z := (hq.continuousAt (hU.mem_nhds hzU)).preimage_mem_nhds
    (hV.mem_nhds hz)
  obtain ⟨W,hWV,hW,hzW⟩ := mem_nhds_iff.mp hnear
  obtain ⟨a,b,c,d,ha,haz,hzb,hb,hc,hcz,hzd,hd,hsub⟩ := exists_subrectangle hW hzW hx hy
  refine ⟨a,b,c,d,ha,haz,hzb,hb,hc,hcz,hzd,hd,?_⟩
  rintro x ⟨w,hw,rfl⟩
  exact hWV (hsub hw)

/-- A point with strict rectangle coordinates lies in the manifold interior
of its exact physical image. This makes the chosen anchor a real neighbourhood. -/
theorem image_mem_nhds (k : M) (p : ℝ × ℝ) (a b c d : ℝ) {z : ℝ × ℝ}
    (hx : z.1 ∈ Ioo a b) (hy : z.2 ∈ Ioo c d)
    (hz : fromPair e (p+z) ∈ (extChartAt I k).target) :
    (fun w : ℝ × ℝ ↦ (extChartAt I k).symm (fromPair e (p+w))) ''
      ((Icc a b).prod (Icc c d)) ∈
        𝓝 ((extChartAt I k).symm (fromPair e (p+z))) := by
  let x := (extChartAt I k).symm (fromPair e (p+z))
  let P := fun y : M ↦ (fromPair e).symm (extChartAt I k y) - p
  have hs : x ∈ (extChartAt I k).source := (extChartAt I k).map_target hz
  have hPx : P x = z := by
    change (fromPair e).symm (extChartAt I k ((extChartAt I k).symm (fromPair e (p+z)))) - p = z
    rw [(extChartAt I k).right_inv hz, ContinuousLinearEquiv.symm_apply_apply]
    simp only [add_sub_cancel_left]
  have hcont : ContinuousAt P x :=
    ((fromPair e).symm.continuous.continuousAt.comp
      (continuousAt_extChartAt' (by simpa only [extChartAt_source] using hs))).sub continuousAt_const
  have hrect : (Ioo a b).prod (Ioo c d) ∈ 𝓝 (P x) := by
    rw [hPx]
    exact (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx,hy⟩
  have hsource : (extChartAt I k).source ∈ 𝓝 x := by
    simpa only [extChartAt_source] using
      (chartAt (EuclideanHalfSpace 2) k).open_source.mem_nhds
        (show x ∈ (chartAt (EuclideanHalfSpace 2) k).source by simpa only [extChartAt_source] using hs)
  filter_upwards [hcont.preimage_mem_nhds hrect,hsource] with y hyR hyS
  refine ⟨P y,⟨⟨hyR.1.1.le,hyR.1.2.le⟩,⟨hyR.2.1.le,hyR.2.2.le⟩⟩,?_⟩
  have hcancel : p + P y = (fromPair e).symm (extChartAt I k y) := by dsimp [P]; abel
  change (extChartAt I k).symm (fromPair e (p + P y)) = y
  rw [hcancel,ContinuousLinearEquiv.apply_symm_apply,(extChartAt I k).left_inv hyS]

end SteklovLean.InteriorOverlapRectangle

/-- info: 'SteklovLean.InteriorOverlapRectangle.exists_subrectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorOverlapRectangle.exists_subrectangle

/-- info: 'SteklovLean.InteriorOverlapRectangle.exists_physical_subrectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorOverlapRectangle.exists_physical_subrectangle

/-- info: 'SteklovLean.InteriorOverlapRectangle.image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InteriorOverlapRectangle.image_mem_nhds
