module

public import SteklovLean.PairInteriorCutoffs
public import SteklovLean.RiemannianPairCompatibleFluxEquation
public import SteklovLean.RiemannianPairLocalizedFluxBounds
public import SteklovLean.VariableEllipticLocalizedWeakH3

@[expose] public section

/-!
# Intrinsic compatible weak solutions gain a local third derivative

This module composes the complete interior bootstrap.  The same compatible
`W²,²` carrier supplies the global pair jet and the physical covector in the
Poisson equation.  Three nested cutoffs separate the energy region, equation
localization, and smooth global extension.  Intrinsic metric geometry supplies
all coefficient bounds, while smoothness of the physical load supplies its
weak directional derivative.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCompatibleLocalWeakH3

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

/-- A physical weak Poisson solution carried by the compatible intrinsic
`W²,²` space has all ordered third weak derivatives on the inner chart ball. -/
theorem exists_third_derivatives
    (x : E) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall x (4*r) ⊆ ClosableManifold.chartU I (C.centres n))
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
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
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
    (k : Fin 2) :
    let H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j y ↦
      RiemannianFullChartPairWeakJet.second
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i j
        (u : X I μ b C rho δ hE) y
    ∃ δ₃ B₃ : ℝ, 0 < δ₃ ∧ 0 ≤ B₃ ∧
      ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
        MemLp (J i q) 2 (volume.restrict (L '' Metric.closedBall x r)) ∧
        (∫ y in L '' Metric.closedBall x r, (J i q y)^2) ≤ B₃ ∧
        HasWeakLineDerivAtOnLocallyL2 volume (H i k) (J i q) (w q)
          (L '' Metric.closedBall x r) := by
  dsimp only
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
  let H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j y ↦
    RiemannianFullChartPairWeakJet.second
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i j
      (u : X I μ b C rho δ hE) y
  let a := RiemannianPairSmoothFluxExtension.coefficient I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source I b (C.centres n) ζ load
  let S := fun y ↦ fderiv ℝ s y (w k)
  have hP₂ : IsCompact P₂ :=
    (isCompact_closedBall x (2*r)).image (BasisPairJacobian.toPair b).continuous
  have hP₁ : MeasurableSet P₁ :=
    ((isCompact_closedBall x r).image
      (BasisPairJacobian.toPair b).continuous).measurableSet
  have hP₁P₂ : P₁ ⊆ P₂ :=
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
      I b (C.centres n) hζ hζs hload
  have hscompact : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hs : MemLp s 2 volume :=
    hsmooth.continuous.memLp_of_hasCompactSupport hscompact
  have hS : MemLp S 2 volume :=
    (EuclideanClosable.contDiff_fderiv_apply hsmooth (w k)).continuous.memLp_of_hasCompactSupport
      (hscompact.fderiv_apply (𝕜 := ℝ) (w k))
  have hsweak : HasWeakLineDerivAt volume s S (w k) :=
    hasWeakLineDerivAt_of_differentiable (w k)
      (hsmooth.differentiable (by simp)) hsmooth.continuous
      (EuclideanClosable.contDiff_fderiv_apply hsmooth (w k)).continuous
  have haCompact : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
      I b (C.centres n) hζc i j
  have haSmooth : ∀ i j, ContDiff ℝ ∞ (a i j) := fun i j ↦
    RiemannianPairSmoothFluxExtension.contDiff_coefficient
      I b (C.centres n) hζ hζs i j
  have horig := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      hU4 hU4K hθ4 ζ hζ4 u load Hweak
  obtain ⟨κ, C₀, B, δa, hκ, hC₀, hB, hδa, hbounds⟩ :=
    RiemannianPairLocalizedFluxBounds.on_ball I b (C.centres n)
      x r hr houter ψ ζ hψ hζ hζs
        (fun y hy ↦ (hψone y hy).self_of_nhds)
        (fun y hy ↦ (hζone y hy).self_of_nhds)
        δc hδc hshift
  exact VariableEllipticLocalizedWeakH3.exists_third_derivatives
    ψ η hψ hψc hψs hη hP₂ hηs hP₁ hP₁P₂ hηone
      G H w k hf hG hH hfirst hsecond hs hS hsweak a haCompact haSmooth horig
      κ C₀ B D δa hκ hC₀.le hD.le hδa (fun y _ ↦ hηrange y)
      (fun q h hh ↦ (hbounds q h hh).1)
      (fun q h hh ↦ (hbounds q h hh).2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.2.1)
      (fun q h hh ↦ (hbounds q h hh).2.2.2.2)
      hdη δc hδc (fun q h hp hh y hy ↦ hinner y hy (w q) h hh)

/-- Every point of the honest interior chart admits a ball on which the
compatible physical Poisson solution has all eight ordered third weak
derivatives.  All cutoffs and the carrier compact are constructed internally. -/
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
    ∃ (r : ℝ) (K₀ : Set E) (θ : E → ℝ)
      (hK₀ : IsCompact K₀)
      (hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target)
      (hK₀U : K₀ ⊆ ClosableManifold.chartU I (C.centres n))
      (hθ : ContDiff ℝ ∞ θ),
      0 < r ∧ HasCompactSupport θ ∧ tsupport θ ⊆ interior K₀ ∧
      Metric.closedBall x (4*r) ⊆ K₀ ∧
      (∀ z ∈ Metric.closedBall x (4*r), θ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      let H : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j y ↦
        RiemannianFullChartPairWeakJet.second
          I μ b C rho δ hE hrho hpos n hK₀ hK₀T
            θ hθ i j (u : X I μ b C rho δ hE) y
      ∀ k : Fin 2, ∃ δ₃ B₃ : ℝ, 0 < δ₃ ∧ 0 ≤ B₃ ∧
        ∃ J : Fin 2 → Fin 2 → ℝ × ℝ → ℝ, ∀ i q,
          MemLp (J i q) 2 (volume.restrict (L '' Metric.closedBall x r)) ∧
          (∫ y in L '' Metric.closedBall x r, (J i q y)^2) ≤ B₃ ∧
          HasWeakLineDerivAtOnLocallyL2 volume (H i k) (J i q) (w q)
            (L '' Metric.closedBall x r) := by
  obtain ⟨r, η, ψ, ζ, δc, D, hr, hδc, hD, hK4, _, houter,
    hη, hηc, hηs, hηone, hηrange, hdη,
    hψ, hψc, hψs, hψone, hζ, hζc, hζs, hζone, hinner, hshift⟩ :=
      PairInteriorCutoffs.triple b (ClosableManifold.isOpen_chartU I (C.centres n)) hx
  obtain ⟨K₀, hK₀, _, h4int, hK₀U⟩ :=
    exists_compact_closed_between hK4 (ClosableManifold.isOpen_chartU I (C.centres n)) houter
  obtain ⟨θ, hθ, hθc, hθs, hθone, _⟩ :=
    NestedInteriorCutoffs.bounded hK4 isOpen_interior h4int
  have hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target :=
    hK₀U.trans (ClosableManifold.chartU_subset_target I (C.centres n))
  have h4K₀ : Metric.closedBall x (4*r) ⊆ K₀ := h4int.trans interior_subset
  refine ⟨r, K₀, θ, hK₀, hK₀T, hK₀U, hθ, hr, hθc, hθs, h4K₀, hθone, ?_⟩
  dsimp only
  intro k
  exact exists_third_derivatives I μ b C rho δ hE hrho hpos n
    x r hr houter η ψ ζ δc D hδc hD hη hηc hηs hηone hηrange hdη
      hψ hψc hψs hψone hζ hζc hζs hζone hinner hshift
      hK₀ hK₀T h4K₀ θ hθ hθs hθone u load hload Hweak k

end SteklovLean.RiemannianCompatibleLocalWeakH3

/-- info: 'SteklovLean.RiemannianCompatibleLocalWeakH3.exists_third_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalWeakH3.exists_third_derivatives

/-- info: 'SteklovLean.RiemannianCompatibleLocalWeakH3.exists_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalWeakH3.exists_on_chart
