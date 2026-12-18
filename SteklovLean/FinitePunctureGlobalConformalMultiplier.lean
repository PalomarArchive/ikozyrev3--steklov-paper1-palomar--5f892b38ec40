module

public import SteklovLean.FinitePunctureGlobalMetricSmooth

@[expose] public section

/-!
# The global conformal multiplier on the original surface

The patched metric differs from the transported original metric by one
positive smooth scalar on the whole original surface.  On an active end this
is `patchedCoefficient / μ`; away from all cutoff supports it is exactly one.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold

namespace SteklovLean.FinitePunctureGlobalConformalMultiplier

open ConformalMetricPatching FinitePunctureValueGluing
  FinitePunctureTopology FinitePunctureHalfSpaceCharts
  FinitePunctureSmoothTransitions FinitePunctureSmoothEmbedding
  FinitePunctureMetricTransport
  FinitePunctureConformalMetricOverlap FinitePunctureConformalFlatMetric
  FinitePuncturePatchedMetric FinitePunctureCutoffFamily
  FinitePunctureGlobalMetric FinitePunctureSupportCap
  FinitePunctureHausdorff

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Old points where some cutoff support is active. -/
def activeSupportSet
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) : Set M :=
  {q | ∃ l, IsActiveEnd p data q l}

/-- The end charts lie beyond the compact core containing the physical
boundary.  This is the part of the article's standing end decomposition
needed to keep the metric modification away from the boundary. -/
def EndSourcesAvoidBoundary
    (p : J → OpenPartialHomeomorph M ℂ) : Prop :=
  ∀ l, Disjoint ((𝓡∂ 2).boundary M) (p l).source

/-- The multiplier, defined using the unique active end and equal to one on
the unmodified core. -/
def globalConformalMultiplier
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M) : ℝ := by
  classical
  exact if h : ∃ l, IsActiveEnd p data q l then
    conformalMultiplier (data (Classical.choose h)).χ
      (μ (Classical.choose h)) (p (Classical.choose h) q)
  else 1

theorem globalConformalMultiplier_of_active
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (q : M) (l : J) (hl : IsActiveEnd p data q l) :
    globalConformalMultiplier p data q =
      conformalMultiplier (data l).χ (μ l) (p l q) := by
  classical
  rw [globalConformalMultiplier, dite_eq_left ⟨l, hl⟩]
  have hchosen : Classical.choose (⟨l, hl⟩ : ∃ k, IsActiveEnd p data q k) = l :=
    isActiveEnd_unique p hdisjoint data
      (Classical.choose_spec (⟨l, hl⟩ : ∃ k, IsActiveEnd p data q k)) hl
  rw [hchosen]

theorem globalConformalMultiplier_of_no_active
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (q : M) (hq : ¬ ∃ l, IsActiveEnd p data q l) :
    globalConformalMultiplier p data q = 1 := by
  rw [globalConformalMultiplier, dite_eq_right hq]

/-- On a whole end source, including the region where its cutoff has become
zero, the global multiplier is the local quotient formula. -/
theorem globalConformalMultiplier_eq_on_end_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J) (q : M) (hq : q ∈ (p l).source) :
    globalConformalMultiplier p data q =
      conformalMultiplier (data l).χ (μ l) (p l q) := by
  by_cases hl : IsActiveEnd p data q l
  · exact globalConformalMultiplier_of_active p hdisjoint data q l hl
  · have hnone : ¬ ∃ k, IsActiveEnd p data q k := by
      rintro ⟨k, hk⟩
      have hkl : k = l := by
        by_contra hkl
        exact Set.disjoint_left.1 (hdisjoint hkl) hk.1 hq
      subst k
      exact hl hk
    rw [globalConformalMultiplier_of_no_active p data q hnone]
    have hzTarget := (p l).map_source hq
    have hzBall : p l q ∈ ball (0 : ℂ) (R l) \ {0} := by
      rw [htarget l] at hzTarget
      exact hzTarget
    have hχ : (data l).χ (p l q) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hsupport ↦ hl ⟨hq, hsupport⟩)
    exact (conformalMultiplier_eq_one_of_eq_zero hχ
      ((data l).mu_pos hzBall).ne').symm

/-- The global multiplier is strictly positive. -/
theorem globalConformalMultiplier_pos
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M) :
    0 < globalConformalMultiplier p data q := by
  by_cases hactive : ∃ l, IsActiveEnd p data q l
  · rcases hactive with ⟨l, hl⟩
    rw [globalConformalMultiplier_of_active p hdisjoint data q l hl]
    have hzTarget := (p l).map_source hl.1
    have hzBall : p l q ∈ ball (0 : ℂ) (R l) \ {0} := by
      rw [htarget l] at hzTarget
      exact hzTarget
    exact (data l).multiplier_pos _ hzBall
  · rw [globalConformalMultiplier_of_no_active p data q hactive]
    exact zero_lt_one

/-- Active support is exactly the pullback of the filled total support cap. -/
theorem activeSupportSet_eq_preimage_totalSupportCap
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    activeSupportSet p data =
      (ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
        totalSupportCap p R r ρ data := by
  ext q
  simp only [activeSupportSet, Set.mem_ofPred_eq, Set.mem_preimage,
    totalSupportCap, mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, (ofOriginal_mem_range_filledSupportMap_iff
      p R r ρ htarget data l q).2 hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, (ofOriginal_mem_range_filledSupportMap_iff
      p R r ρ htarget data l q).1 hl⟩

/-- The active locus is closed under the end-at-infinity geometry. -/
theorem isClosed_activeSupportSet
    [Fintype J] [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    IsClosed (activeSupportSet p data) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [activeSupportSet_eq_preimage_totalSupportCap p R r ρ htarget data]
  exact (isClosed_totalSupportCap_of_puncturesLieAtInfinity
    p R r ρ hR htarget hdisjoint hinfinity data).preimage
      (continuous_ofOriginal p R hR)

/-- If all end charts avoid the physical boundary, then every boundary point
lies outside the cutoff supports. -/
theorem boundary_subset_compl_activeSupportSet
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hboundary : EndSourcesAvoidBoundary p) :
    (𝓡∂ 2).boundary M ⊆ (activeSupportSet p data)ᶜ := by
  intro q hq hactive
  rcases hactive with ⟨l, hl⟩
  exact Set.disjoint_left.1 (hboundary l) hq hl.1

/-- The global multiplier is identically one on an open neighborhood of the
physical boundary. -/
theorem exists_open_boundaryNeighborhood_eq_one
    [Fintype J] [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    (hboundary : EndSourcesAvoidBoundary p)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    ∃ U : Set M, IsOpen U ∧ (𝓡∂ 2).boundary M ⊆ U ∧
      Set.EqOn (globalConformalMultiplier p data) 1 U := by
  have hclosed : IsClosed (activeSupportSet p data) :=
    isClosed_activeSupportSet p R r ρ hR htarget hdisjoint hinfinity data
  refine ⟨(activeSupportSet p data)ᶜ, hclosed.isOpen_compl,
    boundary_subset_compl_activeSupportSet p data hboundary, ?_⟩
  intro q hq
  exact globalConformalMultiplier_of_no_active p data q (by
    intro hactive
    exact hq hactive)

/-- The piecewise multiplier is globally smooth. -/
theorem contMDiff_globalConformalMultiplier
    [Fintype J] [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R r ρ : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    {μ : J → ℂ → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (globalConformalMultiplier p data) := by
  have hclosed : IsClosed (activeSupportSet p data) :=
    isClosed_activeSupportSet p R r ρ hR htarget hdisjoint hinfinity data
  intro q
  by_cases hsource : ∃ l, q ∈ (p l).source
  · rcases hsource with ⟨l, hql⟩
    have hcomp : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (conformalMultiplier (data l).χ (μ l) ∘ p l) (p l).source :=
      (data l).contDiffOn_multiplier.contMDiffOn.comp
        ((hp l).of_le (by simp))
        (fun y hy ↦ by
          have ht := (p l).map_source hy
          rw [htarget l] at ht
          exact ht)
    have hlocal := hcomp.contMDiffAt ((p l).open_source.mem_nhds hql)
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(p l).open_source.mem_nhds hql] with y hy
    exact globalConformalMultiplier_eq_on_end_source
      p R htarget hdisjoint data l y hy
  · have hqNot : q ∉ activeSupportSet p data := by
      rintro ⟨l, hl⟩
      exact hsource ⟨l, hl.1⟩
    have hopen : IsOpen (activeSupportSet p data)ᶜ := hclosed.isOpen_compl
    have hqCompl : q ∈ (activeSupportSet p data)ᶜ := by simpa
    apply (contMDiff_const : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun _ : M ↦ (1 : ℝ))).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hqCompl] with y hy
    exact globalConformalMultiplier_of_no_active p data y (by
      intro hactive
      exact hy hactive)

/-- Exact conformal relation between the filled metric and the transported
original metric at every old point. -/
theorem globalPatchedInner_ofOriginal_eq_multiplier_smul
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) (q : M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) =
      globalConformalMultiplier p data q •
        transportedOriginalInner p R hR htarget hdisjoint hp hpInv g q := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  by_cases hactive : ∃ l, IsActiveEnd p data q l
  · rcases hactive with ⟨l, hl⟩
    rw [globalPatchedInner_ofOriginal_of_active
      p R hR htarget hdisjoint hp hpInv g μ r ρ data l q hl,
      globalConformalMultiplier_of_active p hdisjoint data q l hl]
    ext v w
    rw [patchedFilledChartInner_apply,
      complexFilledChartMap_ofOriginal p R hR htarget hdisjoint l hl.1]
    simp only [smul_apply, smul_eq_mul]
    rw [transportedOriginalInner_eq_mu_mul_conformalFlat
        p R hR htarget hdisjoint hp hpInv g μ hconformal l q hl.1 v w]
    rw [← mul_assoc, conformalMultiplier_mul_original
      ((data l).mu_pos (by
        have ht := (p l).map_source hl.1
        rw [htarget l] at ht
        exact ht)).ne']
  · rw [globalPatchedInner_ofOriginal_of_no_active
      p R hR htarget hdisjoint hp hpInv g μ r ρ data q hactive,
      globalConformalMultiplier_of_no_active p data q hactive]
    simp

/-- Pulling the filled metric back through the old-surface embedding gives
literally `φ • g`, which is the tensor identity stated in the article. -/
theorem globalPatchedInner_pullback_eq_multiplier_mul
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (q : M) (v w : TangentSpace (𝓡∂ 2) q) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    let e := ofOriginalTangentEquiv p R hR htarget hdisjoint hp hpInv q
    globalPatchedInner p R hR htarget hdisjoint hp hpInv g μ r ρ data
        (ofOriginal q) (e v) (e w) =
      globalConformalMultiplier p data q * g.inner q v w := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  let e := ofOriginalTangentEquiv p R hR htarget hdisjoint hp hpInv q
  rw [globalPatchedInner_ofOriginal_eq_multiplier_smul
    p R hR htarget hdisjoint hp hpInv g μ hconformal r ρ data q]
  simp only [smul_apply, smul_eq_mul, transportedOriginalInner_apply]
  rw [e.symm_apply_apply, e.symm_apply_apply]

end SteklovLean.FinitePunctureGlobalConformalMultiplier

section AxiomCheck

open SteklovLean.FinitePunctureGlobalConformalMultiplier

/-- info: 'SteklovLean.FinitePunctureGlobalConformalMultiplier.contMDiff_globalConformalMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_globalConformalMultiplier

/-- info: 'SteklovLean.FinitePunctureGlobalConformalMultiplier.globalPatchedInner_ofOriginal_eq_multiplier_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globalPatchedInner_ofOriginal_eq_multiplier_smul

/-- info: 'SteklovLean.FinitePunctureGlobalConformalMultiplier.exists_open_boundaryNeighborhood_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_open_boundaryNeighborhood_eq_one

/-- info: 'SteklovLean.FinitePunctureGlobalConformalMultiplier.globalPatchedInner_pullback_eq_multiplier_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globalPatchedInner_pullback_eq_multiplier_mul

end AxiomCheck
