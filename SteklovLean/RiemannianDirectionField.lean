module

public import SteklovLean.RiemannianDirectionCoverAtlas
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

@[expose] public section

/-! # The canonical smooth nonzero field of signed arclength directions

Positive-one transition derivatives make coordinate value one compatible
across the actual signed atlas. Smoothness is proved in actual tangent-bundle
trivializations, rather than supplied as an extra field assumption.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.RiemannianDirectionField
open RiemannianBoundaryArclength RiemannianBoundaryUnitCover RiemannianDirectionCoverAtlas
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "Cover" => FiberBundleCore.TotalSpace (core e g)

/-- Coordinate value one in the CONSTRUCTED signed atlas. -/
def directionField :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    (p : Cover) → TangentSpace 𝓘(ℝ,ℝ) p := fun _ ↦ (1 : ℝ)

theorem directionField_ne_zero (p : Cover) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    directionField e g p ≠ 0 := by
  change (1 : ℝ) ≠ 0
  exact one_ne_zero

/-- The actual tangent-bundle coordinate is one throughout any valid signed chart. -/
theorem trivialization_directionField (p q : Cover) (hq : q ∈ (signedChart e g p).source) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ,ℝ)) p
      (⟨q,directionField e g q⟩ : TangentBundle 𝓘(ℝ,ℝ) Cover)).2=1 := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  have hs : signedChart e g q q ∈ ((signedChart e g q).symm.trans (signedChart e g p)).source := by
    refine ⟨(signedChart e g q).map_source (signedChart_self_mem e g q),?_⟩
    change (signedChart e g q).symm (signedChart e g q q) ∈ (signedChart e g p).source
    rwa [(signedChart e g q).left_inv (signedChart_self_mem e g q)]
  rw [TangentBundle.trivializationAt_apply]
  simp only [mfld_simps]
  rw [fderivWithin_univ]
  change (fderiv ℝ ((signedChart e g q).symm.trans (signedChart e g p))
    (signedChart e g q q)) 1=1
  exact deriv_transition e g q p hs

/-- Global smoothness follows from the proved constant coordinate in every
actual tangent trivialization; no vector-field regularity is a premise. -/
theorem contMDiff_directionField :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) ∞
      (fun p ↦ (⟨p,directionField e g p⟩ : TangentBundle 𝓘(ℝ,ℝ) Cover)) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro p
  apply (Bundle.contMDiffAt_section p).mpr
  have he : (fun q ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ,ℝ)) p
      (⟨q,directionField e g q⟩ : TangentBundle 𝓘(ℝ,ℝ) Cover)).2) =ᶠ[𝓝 p]
      (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [(signedChart e g p).open_source.mem_nhds (signedChart_self_mem e g p)] with q hq
    exact trivialization_directionField e g p q hq
  exact ContMDiffAt.congr_of_eventuallyEq contMDiffAt_const he

/-- The inverse of each ACTUAL signed chart solves the canonical field equation
on its actual target. -/
theorem hasMFDerivAt_inverseChart (p : Cover) {s : ℝ}
    (hs : s ∈ (signedChart e g p).target) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (signedChart e g p).symm s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (directionField e g ((signedChart e g p).symm s))) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  refine ⟨(signedChart e g p).symm.continuousAt hs,?_⟩
  simp only [mfld_simps,hasFDerivWithinAt_univ]
  let q := (signedChart e g p).symm s
  have hq := signedChart_self_mem e g q
  have hsrc : s ∈ ((signedChart e g p).symm.trans (signedChart e g q)).source := ⟨hs,hq⟩
  have hD := (hasDerivAt_transition e g p q hsrc).hasFDerivAt
  exact hD

/-- A local integral curve on the complete actual signed-chart target. -/
theorem isMIntegralCurveOn_inverseChart (p : Cover) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    IsMIntegralCurveOn (signedChart e g p).symm (directionField e g) (signedChart e g p).target := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  intro t ht
  exact (hasMFDerivAt_inverseChart e g p ht).hasMFDerivWithinAt

/-- A neighborhood of each actual point has one positive local existence time
for ALL its starting points, obtained explicitly by translated inverse charts. -/
theorem exists_local_uniform_family (p : Cover) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set Cover, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∃ γ : ℝ → Cover, γ 0=q ∧
        IsMIntegralCurveOn γ (directionField e g) (Ioo (-ε) ε) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  let ψ := signedChart e g p
  have h0 : (0 : ℝ) ∈ ψ.target := by
    have hpzero : ψ p=0 := signedChart_self_zero e g p
    rw [←hpzero]
    exact ψ.map_source (signedChart_self_mem e g p)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds h0)
  have hsub : Ioo (-δ) δ ⊆ ψ.target := by
    simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hδsub
  let ε := δ/2
  have hε : 0 < ε := half_pos hδ
  let U : Set Cover := ψ.source ∩ ψ ⁻¹' Ioo (-ε) ε
  refine ⟨ε,hε,U,ψ.isOpen_inter_preimage isOpen_Ioo,?_,?_⟩
  · refine ⟨signedChart_self_mem e g p,?_⟩
    change -ε < ψ p ∧ ψ p < ε
    rw [signedChart_self_zero]
    exact ⟨neg_lt_zero.mpr hε,hε⟩
  · intro q hq
    refine ⟨ψ.symm ∘ (fun t : ℝ ↦ t+ψ q),?_,?_⟩
    · simpa only [Function.comp_apply,zero_add] using ψ.left_inv hq.1
    · apply ((isMIntegralCurveOn_inverseChart e g p).comp_add (ψ q)).mono
      intro t ht
      change t+ψ q ∈ ψ.target
      apply hsub
      have hq' : -ε < ψ q ∧ ψ q < ε := hq.2
      change -ε < t ∧ t < ε at ht
      dsimp [ε] at hq' ht
      constructor <;> linarith

/-- Compactness of the ORIGINAL boundary gives a common positive existence
time for all points of the ACTUAL cover; no uniform-time premise is assumed. -/
theorem exists_uniform_family (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Cover, ∃ γ : ℝ → Cover, γ 0=q ∧
      IsMIntegralCurveOn γ (directionField e g) (Ioo (-ε) ε) := by
  classical
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  let : CompactSpace Cover := RiemannianBoundaryUnitCover.compactSpace_totalSpace e g hb
  dsimp only
  choose ε hε U hU hpU hcur using exists_local_uniform_family e g
  obtain ⟨s,hs⟩ := finite_cover_nhds (fun p ↦ (hU p).mem_nhds (hpU p))
  by_cases hne : s.Nonempty
  · let δ := s.inf' hne ε
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun p _ ↦ hε p)
    refine ⟨δ,hδ,?_⟩
    intro q
    have hq : q ∈ ⋃ p ∈ s, U p := by rw [hs]; exact mem_univ q
    obtain ⟨p,hp,hqU⟩ := mem_iUnion₂.mp hq
    obtain ⟨γ,hγ0,hγ⟩ := hcur p q hqU
    refine ⟨γ,hγ0,hγ.mono ?_⟩
    exact Ioo_subset_Ioo (neg_le_neg (Finset.inf'_le ε hp)) (Finset.inf'_le ε hp)
  · refine ⟨1,zero_lt_one,?_⟩
    intro q
    have hq : q ∈ ⋃ p ∈ s, U p := by rw [hs]; exact mem_univ q
    obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp hq
    exact (hne ⟨p,hp⟩).elim

/-- Global trajectories of the actual nonzero smooth field are derived from
original-boundary compactness and the constructed common local existence time. -/
theorem exists_global_integralCurve
    (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary X)) (p : Cover) :
    let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
    let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
    ∃ γ : ℝ → Cover, γ 0=p ∧ IsMIntegralCurve γ (directionField e g) := by
  let : ChartedSpace ℝ Cover := RiemannianDirectionCoverAtlas.chartedSpace e g
  let : IsManifold 𝓘(ℝ,ℝ) ∞ Cover := smooth_cover e g
  dsimp only
  let : T2Space Cover := RiemannianBoundaryUnitCover.t2Space_totalSpace e g
  obtain ⟨ε,hε,hcur⟩ := exists_uniform_family e g hb
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn
    ((contMDiff_directionField e g).of_le (by simp)) hε hcur p

end SteklovLean.RiemannianDirectionField

/-- info: 'SteklovLean.RiemannianDirectionField.directionField_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.directionField_ne_zero

/-- info: 'SteklovLean.RiemannianDirectionField.trivialization_directionField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.trivialization_directionField

/-- info: 'SteklovLean.RiemannianDirectionField.contMDiff_directionField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.contMDiff_directionField

/-- info: 'SteklovLean.RiemannianDirectionField.hasMFDerivAt_inverseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.hasMFDerivAt_inverseChart

/-- info: 'SteklovLean.RiemannianDirectionField.isMIntegralCurveOn_inverseChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.isMIntegralCurveOn_inverseChart

/-- info: 'SteklovLean.RiemannianDirectionField.exists_local_uniform_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.exists_local_uniform_family

/-- info: 'SteklovLean.RiemannianDirectionField.exists_uniform_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.exists_uniform_family

/-- info: 'SteklovLean.RiemannianDirectionField.exists_global_integralCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirectionField.exists_global_integralCurve
