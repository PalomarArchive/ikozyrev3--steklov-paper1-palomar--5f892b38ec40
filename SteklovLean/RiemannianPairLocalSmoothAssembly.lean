module

public import SteklovLean.RiemannianPairLocalClassicalAssembly

@[expose] public section

/-! # Interior smooth germs of actual weak Poisson solutions

Extract the all-orders smooth-load bootstrap without requiring a principal
function whose Laplacian equals the load. All cutoffs and local domains are
constructed from the compatible carrier and the genuine interior chart.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairLocalSmoothAssembly

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22
open VariableEllipticSourceCancellation VariableEllipticWeakDivergence

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho)
  (hpos : ∀ p, 0 < rho p)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- Every compatible sourced weak solution has a smooth local interior
representative when its physical load and metric are smooth. -/
theorem exists_smooth_representative
    (load : M → ℝ) (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (u : Raw I μ b C rho δ hE)
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
        (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b))
    (q : M) (hq : I.IsInteriorPoint q) :
    ∃ (n : ℕ) (U : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ),
      IsOpen U ∧ L (extChartAt I (C.centres n) q) ∈ U ∧
      q ∈ (extChartAt I (C.centres n)).source ∧
      U ⊆ L '' ClosableManifold.chartU I (C.centres n) ∧
      ContDiffOn ℝ ∞ r U ∧
      (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
          =ᵐ[volume.restrict U] r := by
  obtain ⟨n, hqSource⟩ := C.cover q
  let x : E := extChartAt I (C.centres n) q
  have hxChart : x ∈ ClosableManifold.chartU I (C.centres n) :=
    (mem_chartU_iff_isInteriorPoint I (C.centres n) q hqSource).mpr hq
  obtain ⟨_rad, K, θ, hK, hKT, hKU, hθ, _hrad, hθc, hθs, hlocal⟩ :=
    RiemannianCompatibleLocalC2.exists_on_chart_pair
      I μ b C rho δ hE n x hxChart hrho hpos u load hload Hweak
  dsimp only at hlocal
  obtain ⟨U₀, hU₀, hyU₀, _r₀, _hr₀, _hfr₀, hU₀chart, hU₀K, hθone⟩ := hlocal
  let O : Set E := ClosableManifold.chartU I (C.centres n) ∩ L ⁻¹' U₀
  have hO : IsOpen O :=
    (ClosableManifold.isOpen_chartU I (C.centres n)).inter
      (hU₀.preimage (L).continuous)
  have hxO : x ∈ O := ⟨hxChart, hyU₀⟩
  obtain ⟨s, η, _ψ, ζ, _eps, _D, hs, _heps, _hD, _hcompact,
      _hconv, hballO, hη, hηc, hηs, hηone, _hηrange, _hηderiv,
      _hψ, _hψc, _hψs, _hψone, hζ, hζc, hζs, hζone,
      _hdisp₁, _hdisp₂⟩ :=
    PairInteriorCutoffs.triple b hO hxO
  let U : Set (ℝ × ℝ) := L '' Metric.ball x (4 * s)
  have hU : IsOpen U :=
    (L).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hyU : L x ∈ U := by
    exact ⟨x, Metric.mem_ball_self (mul_pos (by norm_num) hs), rfl⟩
  have hUclosed : U ⊆ L '' Metric.closedBall x (4 * s) :=
    image_mono Metric.ball_subset_closedBall
  have hUO : ∀ y ∈ U, (L).symm y ∈ O := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      hballO (Metric.ball_subset_closedBall hz)
  have hUU₀ : U ⊆ U₀ := by
    intro y hy
    simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using
      (hUO y hy).2
  have hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n) := by
    intro y hy
    exact ⟨(L).symm y, (hUO y hy).1, (L).apply_symm_apply y⟩
  have hUK : ∀ y ∈ U, (L).symm y ∈ K := by
    intro y hy
    exact hU₀K y (hUU₀ hy)
  have hθoneU : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1 := by
    intro y hy
    exact hθone y (hUU₀ hy)
  have hζsChart : tsupport ζ ⊆
      L '' ClosableManifold.chartU I (C.centres n) := by
    intro y hy
    obtain ⟨z, hzO, rfl⟩ := hζs hy
    exact ⟨z, hzO.1, rfl⟩
  have hζgerm : ∀ y ∈ U, ζ =ᶠ[𝓝 y] fun _ ↦ 1 := by
    intro y hy
    exact hζone y (hUclosed hy)
  have hζoneU : ∀ y ∈ U, ζ y = 1 := by
    intro y hy
    simpa using (hζgerm y hy).self_of_nhds
  let V : Set (ℝ × ℝ) := L '' Metric.ball x s
  let target : Set (ℝ × ℝ) := L '' Metric.closedBall x (2 * s)
  have hV : IsOpen V :=
    (L).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hyV : L x ∈ V := by
    exact ⟨x, Metric.mem_ball_self hs, rfl⟩
  have hballTarget : Metric.ball x s ⊆ Metric.closedBall x (2 * s) := by
    intro z hz
    rw [Metric.mem_closedBall]
    have hz' := Metric.mem_ball.mp hz
    linarith
  have htargetU : target ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [Metric.mem_ball]
    have hz' := Metric.mem_closedBall.mp hz
    linarith
  have hVtarget : V ⊆ target := image_mono hballTarget
  have hVU : V ⊆ U := hVtarget.trans htargetU
  have htargetCompact : IsCompact target :=
    (isCompact_closedBall x (2 * s)).image (L).continuous
  have hηoneV : ∀ y ∈ V, η y = 1 := by
    rintro y ⟨z, hz, rfl⟩
    exact hηone (L z) ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  obtain ⟨r, hr, _hrState, hfrV⟩ :=
    RiemannianPairSmoothLoadSeed.exists_contDiff_infty_ae_value
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ
        hUchart hUK hθs hθoneU ζ hζ hζc hζsChart hζoneU
          u load hload Hweak htargetCompact hU htargetU hV
            η hη hηc hηs hηoneV
  have hfrV' :
      (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
        =ᵐ[volume.restrict V] r := hfrV
  exact ⟨n, V, r, hV, hyV, hqSource,
    fun _ hy ↦ hUchart (hVU hy), hr, hfrV'⟩

end SteklovLean.RiemannianPairLocalSmoothAssembly

/-- info: 'SteklovLean.RiemannianPairLocalSmoothAssembly.exists_smooth_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalSmoothAssembly.exists_smooth_representative
