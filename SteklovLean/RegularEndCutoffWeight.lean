module

public import SteklovLean.RegularEndClosedTail

@[expose] public section

/-!
# A common cutoff weight for independent regular ends

The radial cutoff on each end is extended by one outside that end. Closed
radial tails make this extension locally constant at every point outside the
end, so no matching-jet premise is needed. A finite product assembles the
weights on independent, pairwise disjoint end neighbourhoods.
-/

noncomputable section

open Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RegularEndCutoffWeight

open ImmersionCoordinates ImmersionEuclideanFrame RegularEndCompactCore
open RegularEndClosedTail Paper1CutoffWeight

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The exact radial cutoff in one end's frame, extended by one outside the end. -/
def endWeight (D : ExteriorRegularGraphEnd F) (R₀ : ℝ) (p : M) : ℝ := by
  classical
  exact if p ∈ D.endSet then immersionCutoffWeight (postcompose F D.frame) R₀ p else 1

theorem endWeight_of_mem (D : ExteriorRegularGraphEnd F) (R₀ : ℝ) {p : M}
    (hp : p ∈ D.endSet) :
    endWeight D R₀ p = radialWeight R₀ (frameRadius D p) := by
  simp [endWeight, hp, immersionCutoffWeight, frameRadius]

theorem endWeight_of_not_mem (D : ExteriorRegularGraphEnd F) (R₀ : ℝ) {p : M}
    (hp : p ∉ D.endSet) : endWeight D R₀ p = 1 := by
  simp [endWeight, hp]

theorem one_le_endWeight (D : ExteriorRegularGraphEnd F) {R₀ : ℝ} (hR₀ : 1 ≤ R₀)
    (p : M) : 1 ≤ endWeight D R₀ p := by
  classical
  by_cases hp : p ∈ D.endSet
  · rw [endWeight_of_mem D R₀ hp]
    exact one_le_radialWeight hR₀ _
  · rw [endWeight_of_not_mem D R₀ hp]

theorem endWeight_eq_radius (D : ExteriorRegularGraphEnd F) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {p : M} (hp : p ∈ D.endSet) (hr : 2 * R₀ ≤ frameRadius D p) :
    endWeight D R₀ p = frameRadius D p := by
  rw [endWeight_of_mem D R₀ hp]
  exact radialWeight_eq_radius hR₀ hr

/-- The extended weight is identically one near every point outside the
closed radial tail, including all points outside the original end. -/
theorem endWeight_eventuallyEq_one [T2Space M] (D : ExteriorRegularGraphEnd F)
    {R₀ : ℝ} (hDR : D.R < R₀) (hR₀ : 1 < R₀) {p : M}
    (hp : p ∉ closedTail D R₀) : endWeight D R₀ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  filter_upwards [(isClosed_closedTail D hDR hR₀).isOpen_compl.mem_nhds hp] with q hq
  by_cases hqe : q ∈ D.endSet
  · have hr : frameRadius D q < R₀ := lt_of_not_ge (fun h ↦ hq ⟨hqe, h⟩)
    rw [endWeight_of_mem D R₀ hqe]
    exact radialWeight_eq_one (zero_lt_one.trans hR₀) hr.le
  · exact endWeight_of_not_mem D R₀ hqe

/-- Every regularity order supplied by the original immersion is preserved
by the end-local extension; in particular smooth immersions give smooth weights. -/
theorem contMDiff_endWeight [T2Space M] (D : ExteriorRegularGraphEnd F)
    {R₀ : ℝ} (hDR : D.R < R₀) (hR₀ : 1 < R₀) (n : ℕ∞)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) n F.toFun) :
    ContMDiff I 𝓘(ℝ, ℝ) n (endWeight D R₀) := by
  have hcoord (i : Fin 3) :
      ContMDiff I 𝓘(ℝ, ℝ) n ((postcompose F D.frame).immersionCoordinate i) :=
    (ambientCoordinate i).contMDiff.comp
      (D.frame.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.comp hF)
  have hcut := contMDiff_immersionCutoffWeight (postcompose F D.frame)
    (zero_lt_one.trans hR₀) n hcoord
  intro p
  by_cases hp : p ∈ D.endSet
  · apply (hcut p).congr_of_eventuallyEq
    filter_upwards [D.endSet_open.mem_nhds hp] with q hq
    simp [endWeight, hq]
  · apply contMDiffAt_const.congr_of_eventuallyEq
    exact endWeight_eventuallyEq_one D hDR hR₀
      (fun h ↦ hp (closedTail_subset D R₀ h))

theorem contMDiff_two_endWeight [T2Space M] (D : ExteriorRegularGraphEnd F)
    {R₀ : ℝ} (hDR : D.R < R₀) (hR₀ : 1 < R₀) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (endWeight D R₀) :=
  contMDiff_endWeight D hDR hR₀ 2 F.contMDiff_two

/-- Finite product of end-local weights, all on the same original surface. -/
def globalWeight {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F)
    (R₀ : κ → ℝ) (p : M) : ℝ := ∏ e, endWeight (D e) (R₀ e) p

theorem one_le_globalWeight {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ) (hR₀ : ∀ e, 1 ≤ R₀ e) (p : M) :
    1 ≤ globalWeight D R₀ p :=
  Finset.one_le_prod₀ (fun e _ ↦ one_le_endWeight (D e) (hR₀ e) p)

/-- Pairwise disjoint end neighbourhoods make the product exactly the
original radial formula on each end, even across different ambient frames. -/
theorem globalWeight_on_end {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) {p : M} (hp : p ∈ (D e).endSet) :
    globalWeight D R₀ p = radialWeight (R₀ e) (frameRadius (D e) p) := by
  classical
  unfold globalWeight
  rw [Finset.prod_eq_single e]
  · exact endWeight_of_mem (D e) (R₀ e) hp
  · intro d _ hde
    apply endWeight_of_not_mem
    intro hd
    exact Set.disjoint_left.mp (hdisj hde) hd hp
  · simp

theorem globalWeight_eq_radius {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {p : M} (hp : p ∈ (D e).endSet)
    (hr : 2 * R₀ e ≤ frameRadius (D e) p) :
    globalWeight D R₀ p = frameRadius (D e) p := by
  rw [globalWeight_on_end D R₀ hdisj e hp]
  exact radialWeight_eq_radius hR₀ hr

theorem globalWeight_eventuallyEq_one [T2Space M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    {p : M} (hp : ∀ e, p ∉ closedTail (D e) (R₀ e)) :
    globalWeight D R₀ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  have h : ∀ᶠ q in 𝓝 p, ∀ e, endWeight (D e) (R₀ e) q = 1 :=
    Filter.eventually_all.mpr (fun e ↦ endWeight_eventuallyEq_one (D e) (hDR e) (hR₀ e) (hp e))
  filter_upwards [h] with q hq
  simp [globalWeight, hq]

private theorem contMDiff_finset_prod {κ : Type*} (s : Finset κ) (f : κ → M → ℝ)
    (n : ℕ∞) (hf : ∀ e, ContMDiff I 𝓘(ℝ, ℝ) n (f e)) :
    ContMDiff I 𝓘(ℝ, ℝ) n (fun p ↦ ∏ e ∈ s, f e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) n (fun _ : M ↦ (1 : ℝ)))
  | @insert e s he ih =>
    simp only [Finset.prod_insert he]
    change ContMDiff I 𝓘(ℝ, ℝ) n (f e * (fun p ↦ ∏ d ∈ s, f d p))
    exact (hf e).mul ih

theorem contMDiff_globalWeight [T2Space M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) (n : ℕ∞)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) n F.toFun) :
    ContMDiff I 𝓘(ℝ, ℝ) n (globalWeight D R₀) :=
  contMDiff_finset_prod Finset.univ (fun e ↦ endWeight (D e) (R₀ e)) n
    (fun e ↦ contMDiff_endWeight (D e) (hDR e) (hR₀ e) n hF)

theorem contMDiff_two_globalWeight [T2Space M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (globalWeight D R₀) :=
  contMDiff_globalWeight D R₀ hDR hR₀ 2 F.contMDiff_two

theorem contMDiff_inv_globalWeight [T2Space M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e) (n : ℕ∞)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) n F.toFun) :
    ContMDiff I 𝓘(ℝ, ℝ) n (fun p ↦ (globalWeight D R₀ p)⁻¹) :=
  (contMDiff_globalWeight D R₀ hDR hR₀ n hF).inv₀
    (fun p ↦ ne_of_gt (zero_lt_one.trans_le
      (one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p)))

theorem inverse_globalWeight_bounds {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hR₀ : ∀ e, 1 ≤ R₀ e) (p : M) :
    0 < (globalWeight D R₀ p)⁻¹ ∧ (globalWeight D R₀ p)⁻¹ ≤ 1 := by
  have h := one_le_globalWeight D R₀ hR₀ p
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

/-- The constructed common weight is uniformly bounded above and away
from zero on every compact subset of the original surface. -/
theorem globalWeight_bounds_on_compact [T2Space M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, 1 ≤ globalWeight D R₀ p ∧ globalWeight D R₀ p ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous.continuousOn
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro p hp
  exact ⟨one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p,
    (hC (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

/-- Every point in a genuine regular-end chart is interior to the original
manifold; the physical boundary is retained and lies outside all such ends. -/
theorem isInteriorPoint_of_mem_end [IsManifold I 1 M]
    (D : ExteriorRegularGraphEnd F) {p : M} (hp : p ∈ D.endSet) : I.IsInteriorPoint p := by
  let x := D.chart.symm ⟨p, hp⟩
  let : ChartedSpace GraphBase (RegularEndSmoothParametrization.positiveExteriorBase D.R) :=
    RegularEndSmoothParametrization.positiveExteriorBaseChartedSpace D.R
  have h := ((D.chart_isLocalDiffeomorph x).isInteriorPoint_iff (by norm_num)).1
    (RegularEndGraphTransitionVolume.positiveExteriorBase_isInteriorPoint x)
  simpa [x] using h

/-- The constructed common weight equals one in a neighbourhood of every
physical boundary point, without moving that boundary under any end frame. -/
theorem globalWeight_eventuallyEq_one_of_boundary [T2Space M] [IsManifold I 1 M]
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    {p : M} (hp : I.IsBoundaryPoint p) :
    globalWeight D R₀ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
  apply globalWeight_eventuallyEq_one D R₀ hDR hR₀
  intro e he
  exact (I.isBoundaryPoint_iff_not_isInteriorPoint p).mp hp
    (isInteriorPoint_of_mem_end (D e) he.1)

/-- The common weight equals the individual end radius on every restricted
end chosen beyond that end's transition annulus. -/
theorem globalWeight_on_restrictedEnd {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R ≤ S)
    (hS : 2 * R₀ e ≤ S) {p : M}
    (hp : p ∈ RegularEndCartesianRestriction.restrictedEnd hRS (D e).chart) :
    globalWeight D R₀ p = frameRadius (D e) p := by
  rcases hp with ⟨x, rfl⟩
  apply globalWeight_eq_radius D R₀ hdisj e hR₀ ((D e).chart _).2
  rw [frameRadius_chart]
  exact hS.trans x.2.1.le

/-- Exact common-weight formula on the actual constructed C² end datum. -/
theorem globalWeight_on_framedDatum {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R < S)
    (hS : 2 * R₀ e ≤ S) {p : M}
    (hp : p ∈ (RegularEndFramedConstruction.framedDatum (D e) hRS).identification.toSmooth.toImmersed.endSet) :
    globalWeight D R₀ p = frameRadius (D e) p := by
  rw [RegularEndFramedConstruction.framedDatum_endSet] at hp
  exact globalWeight_on_restrictedEnd D R₀ hdisj e hR₀ hRS.le hS hp

/-- On the actual constructed cylindrical chart the one common global
weight is exactly exp(t), the radial identity consumed by end integrability. -/
theorem globalWeight_framedDatum_cylinder {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R < S)
    (hS : 2 * R₀ e ≤ S) :
    let Q := RegularEndFramedConstruction.framedDatum (D e) hRS
    ∀ p : RegularEndCoordinateGrowth.positiveExteriorCylinderDomain Q.R,
      globalWeight D R₀ (Q.identification.toSmooth.toImmersed.chart I Q.hf.continuous p : M) =
        Real.exp (p.1.1 : ℝ) := by
  let Q := RegularEndFramedConstruction.framedDatum (D e) hRS
  dsimp only
  intro p
  calc
    _ = frameRadius (D e)
        (Q.identification.toSmooth.toImmersed.chart I Q.hf.continuous p : M) :=
      globalWeight_on_framedDatum D R₀ hdisj e hR₀ hRS hS
        (Q.identification.toSmooth.toImmersed.chart I Q.hf.continuous p).2
    _ = _ := Q.identification.toSmooth.toImmersed.immersionPlanarRadius_chart I Q.hf.continuous p

/-- Actual independently framed C² end data, a proper compact core and
one common weight are compatible on the same original surface. -/
theorem exists_compact_core_with_weighted_framed_data
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ S : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hR₀ : ∀ e, 0 < R₀ e) (hRS : ∀ e, (D e).R < S e) (hS : ∀ e, 2 * R₀ e ≤ S e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ) :
    ∃ K' : Set M, IsCompact K' ∧ K ⊆ K' ∧
      (K' ∪ ⋃ e, (RegularEndFramedConstruction.framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet = Set.univ) ∧
      ∀ e p, p ∈ (RegularEndFramedConstruction.framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet →
        globalWeight D R₀ p = frameRadius (D e) p := by
  obtain ⟨K', hK', hKK', hcov⟩ :=
    RegularEndFramedConstruction.exists_compact_core_with_framed_data D S hRS hproper hK hcover
  refine ⟨K', hK', hKK', hcov, ?_⟩
  intro e p hp
  exact globalWeight_on_framedDatum D R₀ hdisj e (hR₀ e) (hRS e) (hS e) hp

/-- A constructed choice of transition radii and one globally regular
positive weight, with the exact radial formulas and the physical boundary
normalization. Only genuine source end geometry and regularity are inputs. -/
theorem construct_global_cutoff_weight_for_independent_regular_ends
    [T2Space M] [IsManifold I 1 M] {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (n : ℕ∞) (hF : ContMDiff I 𝓘(ℝ, Ambient3) n F.toFun) :
    ∃ R₀ : κ → ℝ, (∀ e, (D e).R < R₀ e ∧ 1 < R₀ e) ∧
      ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) n ρ ∧ (∀ p, 1 ≤ ρ p) ∧
        (∀ e p, p ∈ (D e).endSet → ρ p = radialWeight (R₀ e) (frameRadius (D e) p)) ∧
        (∀ e p, p ∈ (D e).endSet → 2 * R₀ e ≤ frameRadius (D e) p →
          ρ p = frameRadius (D e) p) ∧
        (∀ p, I.IsBoundaryPoint p → ρ =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ))) := by
  let R₀ : κ → ℝ := fun e ↦ max (D e).R 1 + 1
  have hDR (e : κ) : (D e).R < R₀ e := by
    dsimp [R₀]
    linarith [le_max_left (D e).R 1]
  have hR₀ (e : κ) : 1 < R₀ e := by
    dsimp [R₀]
    linarith [le_max_right (D e).R 1]
  refine ⟨R₀, fun e ↦ ⟨hDR e, hR₀ e⟩, globalWeight D R₀,
    contMDiff_globalWeight D R₀ hDR hR₀ n hF,
    one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le), ?_, ?_, ?_⟩
  · intro e p hp
    exact globalWeight_on_end D R₀ hdisj e hp
  · intro e p hp hr
    exact globalWeight_eq_radius D R₀ hdisj e (zero_lt_one.trans (hR₀ e)) hp hr
  · intro p hp
    exact globalWeight_eventuallyEq_one_of_boundary D R₀ hDR hR₀ hp

end SteklovLean.RegularEndCutoffWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.endWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.endWeight_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.endWeight_of_mem

/-- info: 'SteklovLean.RegularEndCutoffWeight.endWeight_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.endWeight_of_not_mem

/-- info: 'SteklovLean.RegularEndCutoffWeight.one_le_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.one_le_endWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.endWeight_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.endWeight_eq_radius

/-- info: 'SteklovLean.RegularEndCutoffWeight.endWeight_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.endWeight_eventuallyEq_one

/-- info: 'SteklovLean.RegularEndCutoffWeight.contMDiff_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.contMDiff_endWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.contMDiff_two_endWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.contMDiff_two_endWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.one_le_globalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.one_le_globalWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_on_end

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_eq_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_eq_radius

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_eventuallyEq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_eventuallyEq_one

/-- info: 'SteklovLean.RegularEndCutoffWeight.contMDiff_globalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.contMDiff_globalWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.contMDiff_two_globalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.contMDiff_two_globalWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.contMDiff_inv_globalWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.contMDiff_inv_globalWeight

/-- info: 'SteklovLean.RegularEndCutoffWeight.inverse_globalWeight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.inverse_globalWeight_bounds

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_bounds_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_bounds_on_compact

/-- info: 'SteklovLean.RegularEndCutoffWeight.isInteriorPoint_of_mem_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.isInteriorPoint_of_mem_end

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_eventuallyEq_one_of_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_eventuallyEq_one_of_boundary

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_on_restrictedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_on_restrictedEnd

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_on_framedDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_on_framedDatum

/-- info: 'SteklovLean.RegularEndCutoffWeight.exists_compact_core_with_weighted_framed_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.exists_compact_core_with_weighted_framed_data

/-- info: 'SteklovLean.RegularEndCutoffWeight.construct_global_cutoff_weight_for_independent_regular_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.construct_global_cutoff_weight_for_independent_regular_ends

/-- info: 'SteklovLean.RegularEndCutoffWeight.globalWeight_framedDatum_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCutoffWeight.globalWeight_framedDatum_cylinder
