module

public import SteklovLean.RiemannianCompatibleLocalC2
public import SteklovLean.RiemannianPairClassicalCancellation
public import SteklovLean.RiemannianPairSmoothLoadSeed
public import SteklovLean.PairInteriorCutoffs
public import SteklovLean.BoundaryWeakScalarClasses
public import SteklovLean.LocalHaarC1Pullback

@[expose] public section

/-!
# Local assembly of compatible correction and classical principal germs

This module chooses a chart from the genuine countable cover, puts a local
`C∞` representative of a compatible weak correction and the principal-load
germ on one smaller coordinate ball, constructs the required plateau cutoff,
and invokes the pointwise geometric cancellation theorem.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairLocalClassicalAssembly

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

/-- Pair-coordinate divergence at a point depends only on the germ of the
underlying scalar there.  The proof differentiates the germ twice: first to
identify the classical gradient, then to identify the differentiated flux. -/
theorem pair_divergence_eq_of_eventuallyEq
    {a : Fin 2 → Fin 2 → (ℝ × ℝ) → ℝ}
    {r s : (ℝ × ℝ) → ℝ} {y : ℝ × ℝ} (hrs : r =ᶠ[𝓝 y] s) :
    (∑ i, fderiv ℝ (flux a (classicalFirst w r) i) y (w i)) =
      ∑ i, fderiv ℝ (flux a (classicalFirst w s) i) y (w i) := by
  have hfirst (j : Fin 2) :
      classicalFirst w r j =ᶠ[𝓝 y] classicalFirst w s j := by
    filter_upwards [hrs.fderiv (𝕜 := ℝ)] with x hx
    exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ ↦ D (w j)) hx
  have hflux (i : Fin 2) :
      flux a (classicalFirst w r) i =ᶠ[𝓝 y]
        flux a (classicalFirst w s) i := by
    filter_upwards [hfirst 0, hfirst 1] with x h0 h1
    simp only [flux, Fin.sum_univ_two, h0, h1]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ ↦ D (w i))
    (hflux i).fderiv_eq

/-- A divergence cancellation for any pair-coordinate germ of a globally
`C²` physical scalar implies vanishing of that scalar's intrinsic Laplacian
at the represented point. -/
theorem laplacianField_eq_zero_of_pair_germ_cancellation
    (c : M) {θ : E → ℝ} {ζ : ℝ × ℝ → ℝ} {F : M → ℝ}
    {s : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) 2 F)
    (hyChart : (L).symm y ∈ ClosableManifold.chartU I c)
    (hθone : θ =ᶠ[𝓝 ((L).symm y)] 1)
    (hζone : ζ =ᶠ[𝓝 y] 1)
    (hs : s =ᶠ[𝓝 y]
      RiemannianPairSmoothScalarExtension.scalar I b c θ F)
    (hdiv :
      let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
      ∑ i, fderiv ℝ (flux a (classicalFirst w s) i) y (w i) = 0) :
    RiemannianSmoothChartFlux.laplacianField I F
      ((extChartAt I c).symm ((L).symm y)) = 0 := by
  dsimp only at hdiv
  let a := RiemannianPairSmoothFluxExtension.coefficient I b c ζ
  have hdivF :
      ∑ i, fderiv ℝ
        (flux a (classicalFirst w
          (RiemannianPairSmoothScalarExtension.scalar I b c θ F)) i)
          y (w i) = 0 := by
    rw [← pair_divergence_eq_of_eventuallyEq (a := a) hs]
    exact hdiv
  exact RiemannianPairClassicalSource.laplacianField_eq_zero_of_pair_divergence_eq_zero
      I b c hF hyChart hθone hζone hdivF

/-- An a.e. smooth pair-coordinate representative is the literal local
representative of any continuous physical version of the same scalar.  The
proof transports Riemannian null sets first through the chart and then
through the genuine linear pair coordinates; continuity upgrades the final
a.e. identity to pointwise equality on the open set. -/
theorem eqOn_smooth_of_continuous_physical
    (c : M) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUchart : U ⊆ L '' ClosableManifold.chartU I c)
    {f r : M → ℝ} (hr : ContinuousOn r (I.interior M))
    (hfr : f =ᵐ[Pointwise.riemannianMeasure I μ b] r)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    (hfv : (fun y ↦ f ((extChartAt I c).symm ((L).symm y)))
      =ᵐ[volume.restrict U] v) :
    Set.EqOn (fun y ↦ r ((extChartAt I c).symm ((L).symm y))) v U := by
  have hchart := BoundaryWeakScalarClasses.ae_chart_of_ae_riemannian
    I μ b c hfr
  have hpairGlobal : ∀ᵐ y ∂volume, y ∈ U →
      f ((extChartAt I c).symm ((L).symm y)) =
        r ((extChartAt I c).symm ((L).symm y)) := by
    apply (LocalHaarC1Pullback.ae_linear_iff μ volume L
      (fun y ↦ y ∈ U →
        f ((extChartAt I c).symm ((L).symm y)) =
          r ((extChartAt I c).symm ((L).symm y)))).2
    filter_upwards [hchart] with z hz hzU
    rw [ContinuousLinearEquiv.symm_apply_apply]
    apply hz
    obtain ⟨z', hz', hLz'⟩ := hUchart hzU
    have hz'z : z' = z := by simpa using congrArg (L).symm hLz'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      ClosableManifold.chartU_subset_target I c (hz'z ▸ hz')
  have hpair :
      (fun y ↦ f ((extChartAt I c).symm ((L).symm y)))
        =ᵐ[volume.restrict U]
      fun y ↦ r ((extChartAt I c).symm ((L).symm y)) :=
    (ae_restrict_iff' hU.measurableSet).2 hpairGlobal
  have htarget : ∀ y ∈ U,
      (L).symm y ∈ (extChartAt I c).target := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hUchart hy
    simpa [← hzy] using ClosableManifold.chartU_subset_target I c hz
  have hinterior : ∀ y ∈ U,
      (extChartAt I c).symm ((L).symm y) ∈ I.interior M := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hUchart hy
    have hzt := ClosableManifold.chartU_subset_target I c hz
    have hsource := (extChartAt I c).map_target hzt
    have hi := (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint
      I c _ hsource).mp (by
        simpa only [(extChartAt I c).right_inv hzt] using hz)
    change I.IsInteriorPoint ((extChartAt I c).symm ((L).symm y))
    simpa only [← hzy, ContinuousLinearEquiv.symm_apply_apply] using hi
  have hpull : ContinuousOn
      (fun y ↦ (extChartAt I c).symm ((L).symm y)) U :=
    (continuousOn_extChartAt_symm c).comp
      (L).symm.continuous.continuousOn htarget
  have hrpull : ContinuousOn
      (fun y ↦ r ((extChartAt I c).symm ((L).symm y))) U :=
    hr.comp hpull hinterior
  exact Measure.eqOn_open_of_ae_eq (hpair.symm.trans hfv) hU
    hrpull hv.continuousOn

/-- Smoothness of a physical scalar in pair coordinates on an open
neighborhood returns to intrinsic manifold smoothness at the corresponding
point.  The chart may be centred elsewhere, provided it contains the point. -/
theorem contMDiffAt_of_pair_contDiffOn
    (r : M → ℝ) (c q : M)
    (hq : q ∈ (extChartAt I c).source)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hyU : L (extChartAt I c q) ∈ U)
    (hr : ContDiffOn ℝ ∞
      (fun y ↦ r ((extChartAt I c).symm ((L).symm y))) U) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ r q := by
  let F : ℝ × ℝ → ℝ :=
    fun y ↦ r ((extChartAt I c).symm ((L).symm y))
  have hF : ContDiffAt ℝ ∞ F (L (extChartAt I c q)) :=
    hr.contDiffAt (hU.mem_nhds hyU)
  have hcomp : ContDiffAt ℝ ∞ (F ∘ L) (extChartAt I c q) :=
    hF.comp (extChartAt I c q) (L).contDiff.contDiffAt
  have hq' : q ∈ (chartAt H c).source := by
    rw [← extChartAt_source I c]
    exact hq
  apply (contMDiffAt_iff_source_of_mem_source (I' := 𝓘(ℝ, ℝ))
    (n := ∞) (H := H) (x := c) (x' := q) hq').2
  have heq : F ∘ L = r ∘ (extChartAt I c).symm := by
    funext z
    simp [F]
  rw [heq] at hcomp
  exact hcomp.contDiffWithinAt.contMDiffWithinAt

/-- The pointwise divergence cancellation depends only on the local germ of
the scalar representative.  This lets the temporary smooth chart
representative returned by elliptic regularity be replaced by the single
global smooth physical representative once they have been identified on the
open chart domain. -/
theorem divergence_eq_zero_congr_on
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a : Fin 2 → Fin 2 → (ℝ × ℝ) → ℝ}
    {p r s : (ℝ × ℝ) → ℝ} (hrs : Set.EqOn r s U)
    (hdiv : ∀ x ∈ U, ∑ i, fderiv ℝ
      (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) = 0) :
    ∀ x ∈ U, ∑ i, fderiv ℝ
      (flux a (classicalFirst w (fun y ↦ s y + p y)) i) x (w i) = 0 := by
  intro x hx
  have hrsN : r =ᶠ[𝓝 x] s := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrs hy
  have hsumN : (fun y ↦ r y + p y) =ᶠ[𝓝 x]
      (fun y ↦ s y + p y) := by
    filter_upwards [hrsN] with y hy
    rw [hy]
  have hfirstN (j : Fin 2) :
      classicalFirst w (fun y ↦ r y + p y) j =ᶠ[𝓝 x]
        classicalFirst w (fun y ↦ s y + p y) j := by
    filter_upwards [hsumN.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ ↦ D (w j)) hy
  have hfluxN (i : Fin 2) :
      flux a (classicalFirst w (fun y ↦ r y + p y)) i =ᶠ[𝓝 x]
        flux a (classicalFirst w (fun y ↦ s y + p y)) i := by
    filter_upwards [hfirstN 0, hfirstN 1] with y h0 h1
    simp only [flux, Fin.sum_univ_two, h0, h1]
  calc
    (∑ i, fderiv ℝ
        (flux a (classicalFirst w (fun y ↦ s y + p y)) i) x (w i)) =
        ∑ i, fderiv ℝ
          (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ ↦ D (w i))
        (hfluxN i).fderiv_eq.symm
    _ = 0 := hdiv x hx

/-- A local classical cancellation proved for an auxiliary smooth chart
representative holds for the single continuous physical representative of
the same weak scalar.  Besides the transferred equation, the conclusion
records the all-orders smoothness of that physical pullback on the same open
domain. -/
theorem smooth_divergence_eq_zero_of_continuous_physical
    (c : M) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUchart : U ⊆ L '' ClosableManifold.chartU I c)
    {f r : M → ℝ} (hr : ContinuousOn r (I.interior M))
    (hfr : f =ᵐ[Pointwise.riemannianMeasure I μ b] r)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v U)
    (hfv : (fun y ↦ f ((extChartAt I c).symm ((L).symm y)))
      =ᵐ[volume.restrict U] v)
    {a : Fin 2 → Fin 2 → (ℝ × ℝ) → ℝ}
    {p : (ℝ × ℝ) → ℝ}
    (hdiv : ∀ x ∈ U, ∑ i, fderiv ℝ
      (flux a (classicalFirst w (fun y ↦ v y + p y)) i) x (w i) = 0) :
    ContDiffOn ℝ ∞
        (fun y ↦ r ((extChartAt I c).symm ((L).symm y))) U ∧
      ∀ x ∈ U, ∑ i, fderiv ℝ
        (flux a (classicalFirst w (fun y ↦
          r ((extChartAt I c).symm ((L).symm y)) + p y)) i) x (w i) = 0 := by
  have heq := eqOn_smooth_of_continuous_physical
    I μ b c hU hUchart hr hfr hv hfv
  refine ⟨hv.congr heq, ?_⟩
  exact divergence_eq_zero_congr_on hU heq.symm hdiv

/-- Local classical cancellation assembled from intrinsic data.  A smooth
load and compatible weak correction are given globally.  At the selected
interior point the load need only agree as a germ with the geometric
Laplacian of the supplied `C²` principal representative. -/
theorem exists_divergence_eq_zero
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
    (principal : M → ℝ) (hprincipal : ContMDiff I 𝓘(ℝ, ℝ) 2 principal)
    (q : M) (hq : I.IsInteriorPoint q)
    (hloadPrincipal : load =ᶠ[𝓝 q]
      RiemannianSmoothChartFlux.laplacianField I principal) :
    ∃ (n : ℕ) (θ : E → ℝ) (ζ : ℝ × ℝ → ℝ)
      (U : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ),
      IsOpen U ∧
      L (extChartAt I (C.centres n) q) ∈ U ∧
      q ∈ (extChartAt I (C.centres n)).source ∧
      U ⊆ L '' ClosableManifold.chartU I (C.centres n) ∧
      (L).symm (L (extChartAt I (C.centres n) q)) ∈
        ClosableManifold.chartU I (C.centres n) ∧
      θ =ᶠ[𝓝 ((L).symm (L (extChartAt I (C.centres n) q)))] 1 ∧
      ζ =ᶠ[𝓝 (L (extChartAt I (C.centres n) q))] 1 ∧
      ContDiffOn ℝ ∞ r U ∧
      (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
          =ᵐ[volume.restrict U] r ∧
      let p := RiemannianPairSmoothScalarExtension.scalar
        I b (C.centres n) θ principal
      let a := RiemannianPairSmoothFluxExtension.coefficient
        I b (C.centres n) ζ
      ∀ x ∈ U, ∑ i, fderiv ℝ
        (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) = 0 := by
  obtain ⟨n, hqSource⟩ := C.cover q
  let x : E := extChartAt I (C.centres n) q
  have hxChart : x ∈ ClosableManifold.chartU I (C.centres n) :=
    (mem_chartU_iff_isInteriorPoint I (C.centres n) q hqSource).mpr hq
  obtain ⟨_rad, K, θ, hK, hKT, hKU, hθ, _hrad, hθc, hθs, hlocal⟩ :=
    RiemannianCompatibleLocalC2.exists_on_chart_pair
      I μ b C rho δ hE n x hxChart hrho hpos u load hload Hweak
  dsimp only at hlocal
  obtain ⟨U₀, hU₀, hyU₀, _r₀, _hr₀, _hfr₀, hU₀chart, hU₀K, hθone⟩ := hlocal
  have hpair :=
    RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair
      I b C n hqSource hloadPrincipal
  rcases mem_nhds_iff.mp hpair with ⟨W, hWeq, hWopen, hyW⟩
  let O : Set E :=
    (ClosableManifold.chartU I (C.centres n) ∩ L ⁻¹' U₀) ∩ L ⁻¹' W
  have hO : IsOpen O :=
    ((ClosableManifold.isOpen_chartU I (C.centres n)).inter
      (hU₀.preimage (L).continuous)).inter (hWopen.preimage (L).continuous)
  have hxO : x ∈ O := by
    exact ⟨⟨hxChart, hyU₀⟩, hyW⟩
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
      (hUO y hy).1.2
  have hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n) := by
    intro y hy
    exact ⟨(L).symm y, (hUO y hy).1.1, (L).apply_symm_apply y⟩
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
    exact ⟨z, hzO.1.1, rfl⟩
  have hζgerm : ∀ y ∈ U, ζ =ᶠ[𝓝 y] fun _ ↦ 1 := by
    intro y hy
    exact hζone y (hUclosed hy)
  have hζoneU : ∀ y ∈ U, ζ y = 1 := by
    intro y hy
    simpa using (hζgerm y hy).self_of_nhds
  have hloadEq : ∀ y ∈ U,
      load ((extChartAt I (C.centres n)).symm ((L).symm y)) =
        RiemannianSmoothChartFlux.laplacianField I principal
          ((extChartAt I (C.centres n)).symm ((L).symm y)) := by
    intro y hy
    apply hWeq
    simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using
      (hUO y hy).2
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
  have hdiv := RiemannianPairClassicalCancellation.divergence_eq_zero
    I μ b C rho δ hE n θ hV hrho hpos hK hKT hθ
      (fun _ hy ↦ hUchart (hVU hy)) (fun y hy ↦ hUK y (hVU hy))
      hKU hθc hθs (fun y hy ↦ hθoneU y (hVU hy))
      ζ hζ hζc hζsChart (fun y hy ↦ hζoneU y (hVU hy))
      (fun y hy ↦ hζgerm y (hVU hy)) principal hprincipal load hload
      (fun y hy ↦ hloadEq y (hVU hy)) u Hweak r (hr.of_le (by simp)) hfrV'
  exact ⟨n, θ, ζ, V, r, hV, hyV, hqSource,
    fun _ hy ↦ hUchart (hVU hy),
    by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxChart,
    hθoneU _ (hVU hyV), hζgerm _ (hVU hyV), hr, hfrV', hdiv⟩

end SteklovLean.RiemannianPairLocalClassicalAssembly

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.pair_divergence_eq_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.pair_divergence_eq_of_eventuallyEq

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.laplacianField_eq_zero_of_pair_germ_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.laplacianField_eq_zero_of_pair_germ_cancellation

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.eqOn_smooth_of_continuous_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.eqOn_smooth_of_continuous_physical

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.contMDiffAt_of_pair_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.contMDiffAt_of_pair_contDiffOn

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.divergence_eq_zero_congr_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.divergence_eq_zero_congr_on

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.smooth_divergence_eq_zero_of_continuous_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.smooth_divergence_eq_zero_of_continuous_physical

/-- info: 'SteklovLean.RiemannianPairLocalClassicalAssembly.exists_divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairLocalClassicalAssembly.exists_divergence_eq_zero
