module

public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.FinitePunctureCompactness

@[expose] public section

/-!
# A genuine smooth compact-core cutoff for conformal puncture ends

The global Green argument needs a smooth function which is one on the
physical compact core and vanishes sufficiently far down every puncture end.
This file constructs that function from the literal standing end geometry.
No proper immersion, exhaustion package, or Green identity is assumed.

For each end we use the canonical smooth bump on the complex coordinate disk,
with inner radius equal to the stored compact truncation radius and outer
radius halfway to the chart radius.  Its zero extension is smooth because it
already vanishes on a collar of the artificial outer edge.  Subtracting the
finite sum of these disjoint end bumps from one gives the desired cutoff.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalCompactCoreCutoff

open FinitePunctureCompactness
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing

attribute [local instance] Classical.propDecidable

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}

/-- The outer transition radius, strictly between the compact truncation
radius and the full puncture-chart radius. -/
def outerRadius (geom : StandingEndGeometry p R) (l : J) : ℝ :=
  (geom.truncationRadius l + R l) / 2

theorem truncationRadius_lt_outerRadius
    (geom : StandingEndGeometry p R) (l : J) :
    geom.truncationRadius l < outerRadius geom l := by
  unfold outerRadius
  linarith [geom.truncationRadius_lt l]

theorem outerRadius_lt_radius
    (geom : StandingEndGeometry p R) (l : J) :
    outerRadius geom l < R l := by
  unfold outerRadius
  linarith [geom.truncationRadius_lt l]

/-- The explicit radial complex bump for one end.  We deliberately use the
inner-product bump base itself instead of the ContDiffBump coercion: that
coercion is parameterized by an ambient HasContDiffBump instance, whose
finite-dimensional implementation need not expose radiality. -/
def endBump (geom : StandingEndGeometry p R) (l : J) (z : ℂ) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun
    (outerRadius geom l / geom.truncationRadius l)
    ((geom.truncationRadius l)⁻¹ • z)

/-- The explicit end bump is smooth on the whole complex plane. -/
theorem contDiff_endBump (geom : StandingEndGeometry p R) (l : J) :
    ContDiff ℝ ∞ (endBump geom l) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  change ContDiffAt ℝ ∞
    (Function.uncurry (ContDiffBumpBase.ofInnerProductSpace ℂ).toFun ∘
      fun w : ℂ ↦
        (outerRadius geom l / geom.truncationRadius l,
          (geom.truncationRadius l)⁻¹ • w)) z
  have hratio : 1 < outerRadius geom l / geom.truncationRadius l := by
    rw [one_lt_div (geom.truncationRadius_pos l)]
    exact truncationRadius_lt_outerRadius geom l
  refine (((ContDiffBumpBase.ofInnerProductSpace ℂ).smooth.contDiffAt ?_).of_le
    le_rfl).comp z ?_
  · exact prod_mem_nhds (Ioi_mem_nhds hratio) univ_mem
  · fun_prop

/-- The explicit end bump is one on the retained inner closed disk. -/
theorem endBump_one_of_mem_closedBall
    (geom : StandingEndGeometry p R) (l : J) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (geom.truncationRadius l)) :
    endBump geom l z = 1 := by
  apply (ContDiffBumpBase.ofInnerProductSpace ℂ).eq_one
  · rw [one_lt_div (geom.truncationRadius_pos l)]
    exact truncationRadius_lt_outerRadius geom l
  · simpa only [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (geom.truncationRadius_pos l).le, ← div_eq_inv_mul,
      div_le_one (geom.truncationRadius_pos l)] using
      (by simpa using (mem_closedBall_iff_norm.mp hz))

/-- The explicit end bump vanishes on and outside the outer circle. -/
theorem endBump_zero_of_outerRadius_le_norm
    (geom : StandingEndGeometry p R) (l : J) {z : ℂ}
    (hz : outerRadius geom l ≤ ‖z‖) : endBump geom l z = 0 := by
  unfold endBump ContDiffBumpBase.ofInnerProductSpace
  rw [Real.smoothTransition.zero_iff_nonpos]
  have hin : 0 < geom.truncationRadius l := geom.truncationRadius_pos l
  have hden : 0 < outerRadius geom l / geom.truncationRadius l - 1 := by
    rw [sub_pos, one_lt_div hin]
    exact truncationRadius_lt_outerRadius geom l
  rw [div_nonpos_iff]
  right
  refine ⟨?_, hden.le⟩
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hin,
    inv_mul_eq_div]
  rw [sub_nonpos, div_le_div_iff_of_pos_right hin]
  exact hz

/-- The chosen bump depends only on the Euclidean radius.  This is the
property that the abstract ContDiffBump API does not provide. -/
theorem endBump_eq_of_norm_eq
    (geom : StandingEndGeometry p R) (l : J) {z w : ℂ}
    (hzw : ‖z‖ = ‖w‖) : endBump geom l z = endBump geom l w := by
  unfold endBump ContDiffBumpBase.ofInnerProductSpace
  simp only [norm_smul, Real.norm_eq_abs, abs_inv]
  rw [hzw]

/-- One end bump pulled back to the original surface and extended by zero
off its chart source. -/
def singleEndBump (geom : StandingEndGeometry p R) (l : J) (q : M) : ℝ :=
  if q ∈ (p l).source then endBump geom l (p l q) else 0

/-- The compact-core cutoff: one away from the ends and zero on a whole tail
of every end. -/
def coreCutoff (geom : StandingEndGeometry p R) (q : M) : ℝ :=
  1 - ∑ l, singleEndBump geom l q

theorem singleEndBump_apply_of_mem
    (geom : StandingEndGeometry p R) (l : J) {q : M}
    (hq : q ∈ (p l).source) :
    singleEndBump geom l q = endBump geom l (p l q) := by
  simp [singleEndBump, hq]

theorem singleEndBump_apply_of_not_mem
    (geom : StandingEndGeometry p R) (l : J) {q : M}
    (hq : q ∉ (p l).source) : singleEndBump geom l q = 0 := by
  simp [singleEndBump, hq]

/-- In end `l`, every other pulled-back bump vanishes. -/
theorem singleEndBump_other_end_eq_zero
    (geom : StandingEndGeometry p R) {l k : J} (hkl : k ≠ l)
    {z : ℂ} (hz : z ∈ (p l).target) :
    singleEndBump geom k ((p l).symm z) = 0 := by
  have hsource : (p l).symm z ∈ (p l).source := (p l).symm.map_source hz
  have hnot : (p l).symm z ∉ (p k).source := by
    intro hk
    exact Set.disjoint_left.1 (geom.source_disjoint hkl) hk hsource
  exact singleEndBump_apply_of_not_mem geom k hnot

/-- The cutoff has the literal radial reading `1 - bump(z)` on every end
chart. -/
theorem coreCutoff_chartReading
    (geom : StandingEndGeometry p R) (l : J) {z : ℂ}
    (hz : z ∈ (p l).target) :
    coreCutoff geom ((p l).symm z) = 1 - endBump geom l z := by
  have hsource : (p l).symm z ∈ (p l).source := (p l).symm.map_source hz
  unfold coreCutoff
  rw [Finset.sum_eq_single l]
  · rw [singleEndBump_apply_of_mem geom l hsource, (p l).right_inv hz]
  · intro k _ hkl
    exact singleEndBump_other_end_eq_zero geom hkl hz
  · simp

/-- On the retained inner disk the compact-core cutoff is exactly zero. -/
theorem coreCutoff_eq_zero_of_mem_inner
    (geom : StandingEndGeometry p R) (l : J) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (geom.truncationRadius l))
    (hzTarget : z ∈ (p l).target) :
    coreCutoff geom ((p l).symm z) = 0 := by
  rw [coreCutoff_chartReading geom l hzTarget,
    endBump_one_of_mem_closedBall geom l (by simpa using hz)]
  norm_num

/-- A point outside an end source cannot belong to the corresponding filled
closed outer disk. -/
theorem ofOriginal_not_mem_filledClosedDisk_of_not_mem_source
    (geom : StandingEndGeometry p R) (l : J) {q : M}
    (hq : q ∉ (p l).source) :
    let rho : J → ℝ := fun k ↦ outerRadius geom k
    ofOriginal q ∉ Set.range
      (filledClosedDiskMap p R rho (outerRadius_lt_radius geom) l) := by
  intro rho
  rintro ⟨z, hz⟩
  have hz0 : (z : ℂ) ≠ 0 := by
    intro hzero
    have hpunc : puncture l = ofOriginal q := by
      simpa [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
        filledChartInverse, hzero] using hz
    exact ofOriginal_ne_puncture q l hpunc.symm
  have hzBall : (z : ℂ) ∈ ball (0 : ℂ) (R l) :=
    z.property.trans_lt (outerRadius_lt_radius geom l)
  have hzTarget : (z : ℂ) ∈ (p l).target := by
    rw [geom.target_eq l]
    exact ⟨hzBall, by simpa using hz0⟩
  have heq : (p l).symm (z : ℂ) = q := by
    apply ofOriginal_injective
    simpa [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
      filledChartInverse, hz0] using hz
  exact hq (heq ▸ (p l).symm.map_source hzTarget)

/-- Outside an end source, the corresponding extended bump is identically
zero on a whole neighborhood.  This local statement is what is needed to
show that the gradient of the global cutoff is supported in the end
sources, including at their artificial boundaries. -/
theorem singleEndBump_eventuallyEq_zero_of_not_mem_source
    (geom : StandingEndGeometry p R) (l : J) {q : M}
    (hq : q ∉ (p l).source) :
    singleEndBump geom l =ᶠ[𝓝 q] (fun _ : M ↦ (0 : ℝ)) := by
  let rho : J → ℝ := fun k ↦ outerRadius geom k
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  have hcompact : IsCompact (Set.range
      (filledClosedDiskMap p R rho (outerRadius_lt_radius geom) l)) :=
    isCompact_range_filledClosedDiskMap p R rho geom.radius_pos
      (outerRadius_lt_radius geom) l
  have hclosed : IsClosed (Set.range
      (filledClosedDiskMap p R rho (outerRadius_lt_radius geom) l)) :=
    hcompact.isClosed
  have hnot :=
    ofOriginal_not_mem_filledClosedDisk_of_not_mem_source geom l hq
  have hopen : IsOpen
      ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
        (Set.range (filledClosedDiskMap p R rho
          (outerRadius_lt_radius geom) l))ᶜ) :=
    hclosed.isOpen_compl.preimage (continuous_ofOriginal p R geom.radius_pos)
  have hqopen : q ∈
      ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
        (Set.range (filledClosedDiskMap p R rho
          (outerRadius_lt_radius geom) l))ᶜ) := hnot
  filter_upwards [hopen.mem_nhds hqopen] with y hy
  by_cases hys : y ∈ (p l).source
  · have hnorm : outerRadius geom l < ‖p l y‖ := by
      by_contra hle
      have hle' : ‖p l y‖ ≤ outerRadius geom l := le_of_not_gt hle
      have hzTarget := (p l).map_source hys
      have hzClosed : p l y ∈ closedBall (0 : ℂ) (rho l) := by
        simpa [rho, mem_closedBall, dist_eq_norm] using hle'
      let z : ClosedDisk rho l := ⟨p l y, hzClosed⟩
      apply hy
      refine ⟨z, ?_⟩
      have hz0 : p l y ≠ 0 := by
        rw [geom.target_eq l] at hzTarget
        simpa using hzTarget.2
      simp [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
        filledChartInverse, z, hz0, (p l).left_inv hys]
    rw [singleEndBump_apply_of_mem geom l hys]
    exact endBump_zero_of_outerRadius_le_norm geom l hnorm.le
  · exact singleEndBump_apply_of_not_mem geom l hys

/-- Each pulled-back end bump is globally smooth.  The proof uses the
closed filled outer disk to obtain a genuine zero neighborhood at points
outside the chart source. -/
theorem contMDiff_singleEndBump
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (l : J) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (singleEndBump geom l) := by
  let rho : J → ℝ := fun k ↦ outerRadius geom k
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  have hcompact : IsCompact (Set.range
      (filledClosedDiskMap p R rho (outerRadius_lt_radius geom) l)) :=
    isCompact_range_filledClosedDiskMap p R rho geom.radius_pos
      (outerRadius_lt_radius geom) l
  have hclosed : IsClosed (Set.range
      (filledClosedDiskMap p R rho (outerRadius_lt_radius geom) l)) :=
    hcompact.isClosed
  intro q
  by_cases hq : q ∈ (p l).source
  · have hpAt : ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) q :=
      (hp l).contMDiffAt ((p l).open_source.mem_nhds hq)
    have hcomp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        ((endBump geom l : ℂ → ℝ) ∘ p l) q :=
      (contDiff_endBump geom l).contDiffAt.contMDiffAt.comp q hpAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(p l).open_source.mem_nhds hq] with y hy
    simp [singleEndBump, hy]
  · have hnot :=
      ofOriginal_not_mem_filledClosedDisk_of_not_mem_source geom l hq
    have hopen : IsOpen
        ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
          (Set.range (filledClosedDiskMap p R rho
            (outerRadius_lt_radius geom) l))ᶜ) :=
      hclosed.isOpen_compl.preimage (continuous_ofOriginal p R geom.radius_pos)
    have hqopen : q ∈
        ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
          (Set.range (filledClosedDiskMap p R rho
            (outerRadius_lt_radius geom) l))ᶜ) := hnot
    apply (contMDiffAt_const : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun _ : M ↦ (0 : ℝ)) q).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hqopen] with y hy
    by_cases hys : y ∈ (p l).source
    · have hnorm : outerRadius geom l < ‖p l y‖ := by
        by_contra hle
        have hle' : ‖p l y‖ ≤ outerRadius geom l := le_of_not_gt hle
        have hzTarget := (p l).map_source hys
        have hzClosed : p l y ∈ closedBall (0 : ℂ) (rho l) := by
          simpa [rho, mem_closedBall, dist_eq_norm] using hle'
        let z : ClosedDisk rho l := ⟨p l y, hzClosed⟩
        apply hy
        refine ⟨z, ?_⟩
        have hz0 : p l y ≠ 0 := by
          rw [geom.target_eq l] at hzTarget
          simpa using hzTarget.2
        simp [filledClosedDiskMap, closedDiskToDisk, filledDiskMap,
          filledChartInverse, z, hz0, (p l).left_inv hys]
      rw [singleEndBump_apply_of_mem geom l hys]
      exact endBump_zero_of_outerRadius_le_norm geom l hnorm.le
    · exact singleEndBump_apply_of_not_mem geom l hys

/-- The simultaneous compact-core cutoff is globally smooth. -/
theorem contMDiff_coreCutoff
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (coreCutoff geom) := by
  exact contMDiff_const.sub (ContMDiff.sum fun l _ ↦
    contMDiff_singleEndBump geom hp l)

/-- On the stored compact core, the cutoff is locally the constant one.
The neighborhood statement, rather than merely pointwise equality, records
that no artificial end boundary contributes to its gradient. -/
theorem coreCutoff_eventuallyEq_one_of_mem_core
    (geom : StandingEndGeometry p R) {q : M} (hq : q ∈ geom.core) :
    coreCutoff geom =ᶠ[𝓝 q] (fun _ : M ↦ (1 : ℝ)) := by
  have hnot : ∀ l, q ∉ (p l).source := by
    intro l hsource
    exact Set.disjoint_left.1 (geom.disjoint_core_source l) hq hsource
  have hall : ∀ᶠ y in 𝓝 q, ∀ l ∈ (Finset.univ : Finset J),
      singleEndBump geom l y = 0 :=
    (Filter.eventually_all_finset Finset.univ).2 fun l _ ↦
      singleEndBump_eventuallyEq_zero_of_not_mem_source geom l (hnot l)
  filter_upwards [hall] with y hy
  unfold coreCutoff
  simp [hy]

/-- The cutoff is exactly one on the physical boundary. -/
theorem coreCutoff_eq_one_on_boundary
    (geom : StandingEndGeometry p R) {q : M}
    (hq : q ∈ (𝓡∂ 2).boundary M) : coreCutoff geom q = 1 := by
  unfold coreCutoff
  have hz : ∀ l, singleEndBump geom l q = 0 := by
    intro l
    apply singleEndBump_apply_of_not_mem geom l
    intro hsource
    exact Set.disjoint_left.1 (geom.endSourcesAvoidBoundary l) hq hsource
  simp [hz]

/-- The cutoff has compact support, contained in the literal compact
truncated core stored by the standing article geometry. -/
theorem hasCompactSupport_coreCutoff
    (geom : StandingEndGeometry p R) :
    HasCompactSupport (coreCutoff geom) := by
  apply HasCompactSupport.intro geom.truncatedCore_compact
  intro q hq
  have hnot : q ∉ truncatedCore p geom.truncationRadius := hq
  simp only [truncatedCore, Set.mem_ofPred_eq] at hnot
  push Not at hnot
  obtain ⟨l, hql, hnorm⟩ := hnot
  have hl : singleEndBump geom l q = 1 := by
    rw [singleEndBump_apply_of_mem geom l hql]
    apply endBump_one_of_mem_closedBall geom l
    simpa [mem_closedBall, dist_eq_norm] using hnorm.le
  have hk : ∀ k ≠ l, singleEndBump geom k q = 0 := by
    intro k hkl
    apply singleEndBump_apply_of_not_mem geom k
    intro hqk
    exact Set.disjoint_left.1 (geom.source_disjoint hkl) hqk hql
  unfold coreCutoff
  rw [Finset.sum_eq_single l]
  · rw [hl]
    norm_num
  · intro k _ hkl
    exact hk k hkl
  · simp

/-- Multiplying any scalar by the constructed cutoff gives a genuine compactly
supported scalar, as required by the intrinsic finite Green theorem. -/
theorem hasCompactSupport_coreCutoff_mul
    (geom : StandingEndGeometry p R) (u : M → ℝ) :
    HasCompactSupport (fun q ↦ coreCutoff geom q * u q) :=
  (hasCompactSupport_coreCutoff geom).mul_right

end SteklovLean.ConformalCompactCoreCutoff

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalCompactCoreCutoff.contMDiff_coreCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactCoreCutoff.contMDiff_coreCutoff

/-- info: 'SteklovLean.ConformalCompactCoreCutoff.hasCompactSupport_coreCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCompactCoreCutoff.hasCompactSupport_coreCutoff
