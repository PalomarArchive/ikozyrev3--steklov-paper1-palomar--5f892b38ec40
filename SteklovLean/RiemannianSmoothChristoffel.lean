module

public import SteklovLean.RiemannianChristoffelIdentification
public import SteklovLean.RiemannianSmoothFluxRegularity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! Smoothness of the actual intrinsic Levi-Civita coefficients, obtained
by differentiating the original smooth metric and its inverse Gram matrix. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianSmoothChristoffel
open ClosableManifold RiemannianMetricChristoffel
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

theorem smooth_gram (c : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => chartGram I b c ((extChartAt I c).symm z) i j)
      (extChartAt I c).target := by
  intro z hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  exact ((RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c _ hp i j).comp_contMDiffWithinAt z
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c z hz)).contDiffWithinAt

theorem smooth_metricDerivative (c : M) (d i j : Fin 2) :
    ContDiffOn ℝ ∞
      (fun z => metricDerivative I b c ((extChartAt I c).symm z) d i j)
      (extChartAt I c).target := by
  have hd := (smooth_gram I b c i j).fderivWithin
    (uniqueDiffOn_extChartAt_target c) (m := ∞) (by simp)
  have h := hd.clm_apply (contDiffOn_const (c := b d))
  apply h.congr
  intro z hz
  simp only [metricDerivative, (extChartAt I c).right_inv hz]

theorem smooth_inverseGramEntry (c : M) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => (chartGram I b c ((extChartAt I c).symm z))⁻¹ k l)
      (extChartAt I c).target := by
  let G := fun z => chartGram I b c ((extChartAt I c).symm z)
  have hg (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => G z i j) (extChartAt I c).target :=
    smooth_gram I b c i j
  have hd : ContDiffOn ℝ ∞ (fun z => (G z).det) (extChartAt I c).target := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hn : ∀ z ∈ (extChartAt I c).target, (G z).det ≠ 0 := by
    intro z hz
    exact (det_chartGram_pos I b ((extChartAt I c).map_target hz)).ne'
  rw [show (fun z => (G z)⁻¹ k l) = fun z => ((G z).det)⁻¹ * (G z).adjugate k l by
    funext z
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]]
  apply (hd.inv hn).mul
  fin_cases k <;> fin_cases l <;> simp only [Matrix.adjugate_fin_two]
  · exact hg 1 1
  · exact (hg 0 1).neg
  · exact (hg 1 0).neg
  · exact hg 0 0

theorem smooth_component (c : M) (k i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => component I b c ((extChartAt I c).symm z) k i j)
      (extChartAt I c).target := by
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro l _
  exact (smooth_inverseGramEntry I b c k l).mul
    (((smooth_metricDerivative I b c i j l).add (smooth_metricDerivative I b c j i l)).sub
      (smooth_metricDerivative I b c l i j))

theorem smooth_onBasis (c : M) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => onBasis I b c ((extChartAt I c).symm z) i j)
      (extChartAt I c).target := by
  apply ContDiffOn.sum
  intro k _
  exact (smooth_component I b c k i j).smul contDiffOn_const

theorem smooth_coefficients (c : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun z => coefficients I b c ((extChartAt I c).symm z) v w)
      (extChartAt I c).target := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.smul (smooth_onBasis I b c i j)

/-- Bundled coordinate reading of the constructed intrinsic connection. -/
def chartConnection (c : M) (z : E) : E →L[ℝ] E →L[ℝ] E :=
  InducedLeviChristoffelTransition.chartChristoffel
    (RiemannianLeviCivita.connection (M := M) I) c ((extChartAt I c).symm z)

include b in
theorem smooth_chartConnection (c : M) :
    ContDiffOn ℝ ∞ (chartConnection I c) (chartU I c) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  apply ((smooth_coefficients I b c v w).mono (chartU_subset_target I c)).congr
  intro z hz
  have hzT := chartU_subset_target I c hz
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hzT
  exact RiemannianChristoffelIdentification.coefficients_eq_explicit I b c _ hp
    (by simpa only [(extChartAt I c).right_inv hzT] using hz) v w
/-- Geodesic position/velocity system for the actual intrinsic connection. -/
def spray (c : M) (q : E × E) : E × E :=
  (q.2, -(chartConnection I c q.1 q.2 q.2))

include b in
theorem smooth_spray (c : M) :
    ContDiffOn ℝ ∞ (spray I c) (chartU I c ×ˢ (univ : Set E)) := by
  have hΓ : ContDiffOn ℝ ∞ (fun q : E × E => chartConnection I c q.1)
      (chartU I c ×ˢ (univ : Set E)) :=
    (smooth_chartConnection I b c).comp contDiffOn_fst (fun p hp => hp.1)
  exact contDiffOn_snd.prodMk (((hΓ.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd).neg)

include b in
/-- Local geodesics now EXIST for each position and velocity in an interior
chart. This does not yet assert smooth dependence on the initial data. -/
theorem exists_local_geodesic (c : M) {x : E} (hx : x ∈ chartU I c) (v : E) :
    ∃ γ V : ℝ → E, γ 0 = x ∧ V 0 = v ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ chartU I c ∧
        HasDerivAt γ (V t) t ∧
        HasDerivAt V (-(chartConnection I c (γ t) (V t) (V t))) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have ho : IsOpen (chartU I c ×ˢ (univ : Set E)) := (isOpen_chartU I c).prod isOpen_univ
  have hs : ContDiffAt ℝ 1 (spray I c) (x, v) :=
    ((smooth_spray I b c).contDiffAt (ho.mem_nhds ⟨hx, mem_univ v⟩)).of_le (by simp)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hs.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h00 : (0 : ℝ) ∈ Ioo (0-ε) (0+ε) := by constructor <;> linarith
  have hcont := (hα 0 h00).continuousAt.fst
  have hxn : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ∈ chartU I c := by
    apply hcont.preimage_mem_nhds
    rw [hα0]
    exact (isOpen_chartU I c).mem_nhds hx
  refine ⟨fun t => (α t).1, fun t => (α t).2,
    congrArg Prod.fst hα0, congrArg Prod.snd hα0, ?_⟩
  filter_upwards [Ioo_mem_nhds h00.1 h00.2, hxn] with t ht hxt
  exact ⟨hxt, (hα t ht).fst, (hα t ht).snd⟩

end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.smooth_metricDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.smooth_metricDerivative

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.smooth_inverseGramEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.smooth_inverseGramEntry

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.smooth_chartConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.smooth_chartConnection

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.smooth_spray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.smooth_spray

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_local_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_local_geodesic
