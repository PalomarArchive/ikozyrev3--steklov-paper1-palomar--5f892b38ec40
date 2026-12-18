module

public import SteklovLean.RiemannianPairCompatibleFluxEquation
public import SteklovLean.RiemannianPairLocalizedFluxBounds
public import SteklovLean.RiemannianCompatibleLocalWeakH3
public import SteklovLean.VariableEllipticLocalizedWeakH4

@[expose] public section

/-!
# Intrinsic compatible weak solutions gain a local fourth derivative

This module instantiates the fully localized Euclidean `H³ → H⁴` bootstrap
with the actual compactified Riemannian metric in pair coordinates.  A third
weak jet is required only on the outer local carrier; all coefficient bounds,
load derivatives, and cutoff sources are constructed from the geometry.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCompatibleLocalWeakH4

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv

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
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- The genuine compactified metric and a smooth physical load turn a local
third weak jet into fourth weak derivatives on the inner pair-coordinate
ball.  No coefficient estimate or differentiated cutoff source is supplied
as an independent analytic hypothesis. -/
theorem exists_fourth_derivatives
    {Ujet : Set (ℝ × ℝ)}
    (x : E) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall x (4*r) ⊆ ClosableManifold.chartU I (C.centres n))
    (hUjetChart : Ujet ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (η ψ ζ : ℝ × ℝ → ℝ) (δc D : ℝ)
    (hδc : 0 < δc) (hD : 0 < D)
    (hη : ContDiff ℝ ∞ η) (_hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ L '' Metric.closedBall x (2*r))
    (hηone : ∀ y ∈ L '' Metric.closedBall x r, η y = 1)
    (hηrange : ∀ y, η y ^ 2 ≤ 1)
    (hdη : ∀ y ∈ L '' Metric.closedBall x (2*r),
      (∑ i : Fin 2, (fderiv ℝ η y (w i))^2) ≤ D)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ L '' Metric.closedBall x (4*r))
    (hψone : ∀ y ∈ L '' Metric.closedBall x (3*r),
      ψ =ᶠ[𝓝 y] fun _ ↦ 1)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ Ujet)
    (hζone : ∀ y ∈ L '' Metric.closedBall x (4*r),
      ζ =ᶠ[𝓝 y] fun _ ↦ 1)
    (hinner : ∀ y ∈ L '' Metric.closedBall x r,
      ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δc →
        y + h • v ∈ L '' Metric.closedBall x (2*r))
    (hshift : ∀ y ∈ L '' Metric.closedBall x (2*r),
      ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δc →
        y + h • v ∈ L '' Metric.closedBall x (3*r))
    {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target)
    (h4K₀ : Metric.closedBall x (4*r) ⊆ K₀)
    (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ⊆ interior K₀)
    (hθone : ∀ z ∈ Metric.closedBall x (4*r), θ =ᶠ[𝓝 z] fun _ ↦ 1)
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
    (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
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
    (J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
    (hthird : ∀ i k q,
      HasWeakLineDerivAtOnLocallyL2 volume
        (RiemannianFullChartPairWeakJet.second
          I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i k
            (u : X I μ b C rho δ hE))
        (J i k q) (w q) Ujet)
    (k l : Fin 2) :
    ∃ δ₄ B₄ : ℝ, 0 < δ₄ ∧ 0 ≤ B₄ ∧
      ∃ Q₄ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (Q₄ i q) 2
          (volume.restrict (L '' Metric.closedBall x r)) ∧
        (∫ y in L '' Metric.closedBall x r, (Q₄ i q y)^2) ≤ B₄ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q₄ i q) (w q)
          (L '' Metric.closedBall x r) := by
  let P₁ := L '' Metric.closedBall x r
  let P₂ := L '' Metric.closedBall x (2*r)
  let P₃ := L '' Metric.closedBall x (3*r)
  let P₄ := L '' Metric.closedBall x (4*r)
  let f : ℝ × ℝ → ℝ := fun y ↦ RiemannianFullChartPairWeakJet.value
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE) y
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
    RiemannianFullChartPairWeakJet.first
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i
      (u : X I μ b C rho δ hE) y
  let H₂ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j y ↦
    RiemannianFullChartPairWeakJet.second
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i j
      (u : X I μ b C rho δ hE) y
  let a := RiemannianPairSmoothFluxExtension.coefficient I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source I b (C.centres n) ζ load
  let Rk : ℝ × ℝ → ℝ := fun y ↦ fderiv ℝ s y (w k)
  let Rl : ℝ × ℝ → ℝ := fun y ↦ fderiv ℝ s y (w l)
  let Skl : ℝ × ℝ → ℝ := fun y ↦
    fderiv ℝ (fun z ↦ fderiv ℝ s z (w k)) y (w l)
  have hP₂ : IsCompact P₂ :=
    (isCompact_closedBall x (2*r)).image (BasisPairJacobian.toPair b).continuous
  have hP₁ : MeasurableSet P₁ :=
    ((isCompact_closedBall x r).image
      (BasisPairJacobian.toPair b).continuous).measurableSet
  have hP₁P₂ : P₁ ⊆ P₂ :=
    image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hP₁P₄ : P₁ ⊆ P₄ :=
    image_mono (Metric.closedBall_subset_closedBall (by linarith))
  have hU4 : P₄ ⊆ L '' ClosableManifold.chartU I (C.centres n) :=
    image_mono houter
  have hU4K : ∀ y ∈ P₄, (BasisPairJacobian.toPair b).symm y ∈ K₀ := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h4K₀ hz
  have hθ4 : ∀ y ∈ P₄,
      θ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1 := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hθone z hz
  have hζ4 : ∀ y ∈ P₄, ζ y = 1 :=
    fun y hy ↦ (hζone y hy).self_of_nhds
  have hf := RiemannianFullChartPairWeakJet.value_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE)
  have hG (i : Fin 2) := RiemannianFullChartPairWeakJet.first_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE) i
  have hH (i j : Fin 2) := RiemannianFullChartPairWeakJet.second_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE) i j
  have hfirst (i : Fin 2) :=
    RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_first
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ hθs
        (u : X I μ b C rho δ hE) i
  have hsecond (i j : Fin 2) :=
    RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_second
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ hθs
        (u : X I μ b C rho δ hE) i j
  have hsmooth : ContDiff ℝ ∞ s :=
    RiemannianPairSmoothFluxExtension.contDiff_source
      I b (C.centres n) hζ (hζs.trans hUjetChart) hload
  have hscompact : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hs : MemLp s 2 volume :=
    hsmooth.continuous.memLp_of_hasCompactSupport hscompact
  have hRkSmooth : ContDiff ℝ ∞ Rk := by
    simpa only [Rk] using EuclideanClosable.contDiff_fderiv_apply hsmooth (w k)
  have hRlSmooth : ContDiff ℝ ∞ Rl := by
    simpa only [Rl] using EuclideanClosable.contDiff_fderiv_apply hsmooth (w l)
  have hSklSmooth : ContDiff ℝ ∞ Skl := by
    simpa only [Skl, Rk] using
      EuclideanClosable.contDiff_fderiv_apply hRkSmooth (w l)
  have hRkCompact : HasCompactSupport Rk := by
    simpa only [Rk] using hscompact.fderiv_apply (𝕜 := ℝ) (w k)
  have hRlCompact : HasCompactSupport Rl := by
    simpa only [Rl] using hscompact.fderiv_apply (𝕜 := ℝ) (w l)
  have hSklCompact : HasCompactSupport Skl := by
    simpa only [Skl, Rk] using hRkCompact.fderiv_apply (𝕜 := ℝ) (w l)
  have hRk : MemLp Rk 2 volume :=
    hRkSmooth.continuous.memLp_of_hasCompactSupport hRkCompact
  have hRl : MemLp Rl 2 volume :=
    hRlSmooth.continuous.memLp_of_hasCompactSupport hRlCompact
  have hSkl : MemLp Skl 2 volume :=
    hSklSmooth.continuous.memLp_of_hasCompactSupport hSklCompact
  have hsweakK : HasWeakLineDerivAt volume s Rk (w k) := by
    simpa only [Rk] using hasWeakLineDerivAt_of_differentiable (w k)
      (hsmooth.differentiable (by simp)) hsmooth.continuous hRkSmooth.continuous
  have hsweakL : HasWeakLineDerivAt volume s Rl (w l) := by
    simpa only [Rl] using hasWeakLineDerivAt_of_differentiable (w l)
      (hsmooth.differentiable (by simp)) hsmooth.continuous hRlSmooth.continuous
  have hRkweakL : HasWeakLineDerivAt volume Rk Skl (w l) := by
    simpa only [Skl] using hasWeakLineDerivAt_of_differentiable (w l)
      (hRkSmooth.differentiable (by simp)) hRkSmooth.continuous hSklSmooth.continuous
  have haCompact : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
      I b (C.centres n) hζc i j
  have haSmooth : ∀ i j, ContDiff ℝ ∞ (a i j) := fun i j ↦
    RiemannianPairSmoothFluxExtension.contDiff_coefficient
      I b (C.centres n) hζ (hζs.trans hUjetChart) i j
  have horig := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      hU4 hU4K hθ4 ζ hζ4 u load Hweak
  obtain ⟨κ, C₀, B, δa, hκ, hC₀, hB, hδa, hbounds⟩ :=
    RiemannianPairLocalizedFluxBounds.on_ball I b (C.centres n)
      x r hr houter ψ ζ hψ hζ (hζs.trans hUjetChart)
        (fun y hy ↦ (hψone y hy).self_of_nhds)
        (fun y hy ↦ (hζone y hy).self_of_nhds)
        δc hδc hshift
  exact VariableEllipticLocalizedWeakH4.exists_fourth_derivatives_of_local_third
    ζ hζ hζc hζs hζone ψ η hψ hψc hψs hη hP₂ hηs
      hP₁ hP₁P₂ hηone (fun y hy ↦ hζone y (hP₁P₄ hy))
      G H₂ J w k l hf hG hH hfirst hsecond hthird
      hs hRk hRl hSkl hsweakK hsweakL hRkweakL a haCompact haSmooth horig
      κ C₀ B D δa hκ hC₀.le hD.le hδa (fun y _ ↦ hηrange y)
      (fun q h hh ↦ (hbounds q h hh).1)
      (fun q h hh ↦ (hbounds q h hh).2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.2.2)
      hdη δc hδc (fun q h _hp hh y hy ↦ hinner y hy (w q) h hh)

/-- At every honest interior chart point, the compatible physical Poisson
solution admits one coherent third jet on an outer ball and every ordered
fourth derivative on a smaller ball.  Both radii, the carrier cutoff, and all
three new bootstrap cutoffs are selected internally. -/
theorem exists_on_chart
    (x : E) (hx : x ∈ ClosableManifold.chartU I (C.centres n))
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
    (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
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
          ∂(Pointwise.riemannianMeasure I μ b)) :
    ∃ (R r : ℝ) (K₀ : Set E) (θ : E → ℝ)
      (J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ)
      (hK₀ : IsCompact K₀)
      (hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target)
      (hK₀U : K₀ ⊆ ClosableManifold.chartU I (C.centres n))
      (hθ : ContDiff ℝ ∞ θ),
      0 < R ∧ 0 < r ∧ HasCompactSupport θ ∧ tsupport θ ⊆ interior K₀ ∧
      Metric.closedBall x (4*R) ⊆ K₀ ∧
      (∀ z ∈ Metric.closedBall x (4*R), θ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      let H₂ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j y ↦
        RiemannianFullChartPairWeakJet.second
          I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i j
            (u : X I μ b C rho δ hE) y
      (∀ i k q,
        MemLp (J i k q) 2
          (volume.restrict (L '' Metric.closedBall x R)) ∧
        HasWeakLineDerivAtOnLocallyL2 volume (H₂ i k) (J i k q) (w q)
          (L '' Metric.closedBall x R)) ∧
      ∀ k l : Fin 2, ∃ δ₄ B₄ : ℝ, 0 < δ₄ ∧ 0 ≤ B₄ ∧
        ∃ Q₄ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
          MemLp (Q₄ i q) 2
            (volume.restrict (L '' Metric.closedBall x r)) ∧
          (∫ y in L '' Metric.closedBall x r, (Q₄ i q y)^2) ≤ B₄ ∧
          HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q₄ i q) (w q)
            (L '' Metric.closedBall x r) := by
  obtain ⟨R, K₀, θ, hK₀, hK₀T, hK₀U, hθ, hR, hθc, hθs, h4RK₀, hθR, hall⟩ :=
    RiemannianCompatibleLocalWeakH3.exists_on_chart
      I μ b C rho δ hE hrho hpos n x hx u load hload Hweak
  choose δ₃ B₃ hδ₃ hB₃ J₀ hJ₀ using hall
  let J : Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ :=
    fun i k q ↦ J₀ k i q
  let U : Set E := ClosableManifold.chartU I (C.centres n) ∩ Metric.ball x R
  have hU : IsOpen U :=
    (ClosableManifold.isOpen_chartU I (C.centres n)).inter Metric.isOpen_ball
  have hxU : x ∈ U := ⟨hx, Metric.mem_ball_self hR⟩
  obtain ⟨r, η, ψ, ζ, δc, D, hr, hδc, hD, _hK4, _hconv, houter,
    hη, hηc, hηs, hηone, hηrange, hdη,
    hψ, hψc, hψs, hψone, hζ, hζc, hζs, hζone, hinner, hshift⟩ :=
      PairInteriorCutoffs.triple b hU hxU
  let Ujet : Set (ℝ × ℝ) := L '' U
  have houterChart : Metric.closedBall x (4*r) ⊆
      ClosableManifold.chartU I (C.centres n) := fun _ hz ↦ (houter hz).1
  have hUjetChart : Ujet ⊆ L '' ClosableManifold.chartU I (C.centres n) :=
    image_mono fun _ hz ↦ hz.1
  have hUjetR : Ujet ⊆ L '' Metric.closedBall x R := by
    apply image_mono
    intro z hz
    exact Metric.ball_subset_closedBall hz.2
  have h4K₀ : Metric.closedBall x (4*r) ⊆ K₀ := by
    intro z hz
    have hzR : z ∈ Metric.closedBall x (4*R) := by
      have hzball : z ∈ Metric.ball x R := (houter hz).2
      exact Metric.mem_closedBall.mpr (by
        have := Metric.mem_ball.mp hzball
        linarith)
    exact h4RK₀ hzR
  have hθone : ∀ z ∈ Metric.closedBall x (4*r),
      θ =ᶠ[𝓝 z] fun _ ↦ 1 := fun z hz ↦ hθR z (by
    have hzball : z ∈ Metric.ball x R := (houter hz).2
    exact Metric.mem_closedBall.mpr (by
      have := Metric.mem_ball.mp hzball
      linarith))
  have hthird (i k q : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume
        (RiemannianFullChartPairWeakJet.second
          I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i k
            (u : X I μ b C rho δ hE))
        (J i k q) (w q) Ujet := by
    exact ((hJ₀ k i q).2.2.restrict hUjetR)
  refine ⟨R, r, K₀, θ, J, hK₀, hK₀T, hK₀U, hθ, hR, hr, hθc, hθs,
    h4RK₀, hθR, ?_, ?_⟩
  · intro i k q
    exact ⟨(hJ₀ k i q).1, (hJ₀ k i q).2.2⟩
  · intro k l
    exact exists_fourth_derivatives I μ b C rho δ hE hrho hpos n
      (Ujet := Ujet) x r hr houterChart hUjetChart
      η ψ ζ δc D hδc hD hη hηc hηs hηone hηrange hdη
      hψ hψc hψs hψone hζ hζc hζs hζone hinner hshift
      hK₀ hK₀T h4K₀ θ hθ hθs hθone u load hload Hweak J hthird k l

end SteklovLean.RiemannianCompatibleLocalWeakH4

/-- info: 'SteklovLean.RiemannianCompatibleLocalWeakH4.exists_fourth_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalWeakH4.exists_fourth_derivatives

/-- info: 'SteklovLean.RiemannianCompatibleLocalWeakH4.exists_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalWeakH4.exists_on_chart
