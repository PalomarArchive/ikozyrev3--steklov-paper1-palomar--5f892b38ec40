module

public import SteklovLean.RiemannianPairGeometricCancellation
public import SteklovLean.VariableEllipticClassicalPointwise

@[expose] public section

/-!
# Pointwise form of pair-coordinate geometric cancellation

This module joins the exact weak cancellation equation to a local `C²`
representative of the compatible correction.  The weak value slot is first
identified with the literal physical correction on the cutoff plateau; weak
derivative uniqueness then yields the classical variable-coefficient PDE for
the correction plus the localized principal scalar.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairClassicalCancellation

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22 WeakDeriv
open VariableEllipticSourceCancellation VariableEllipticWeakDivergence
open VariableEllipticClassicalPointwise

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
  (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
  (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- A germ equality at a physical point pulls back through any specified
manifold chart and the pair-coordinate linear equivalence. -/
theorem eventuallyEq_pullback_chartPair_at
    {f g : M → ℝ} {q c : M}
    (hq : q ∈ (extChartAt I c).source)
    (hfg : f =ᶠ[𝓝 q] g) :
    (fun y : ℝ × ℝ ↦ f ((extChartAt I c).symm ((L).symm y)))
      =ᶠ[𝓝 (L (extChartAt I c q))]
    (fun y : ℝ × ℝ ↦ g ((extChartAt I c).symm ((L).symm y))) := by
  let x := extChartAt I c q
  have hxTarget : x ∈ (extChartAt I c).target :=
    (extChartAt I c).map_source hq
  have hpair : Tendsto (L).symm (𝓝 (L x)) (𝓝 x) := by
    convert (L).symm.continuous.tendsto (L x) using 1
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hchart : Tendsto (extChartAt I c).symm (𝓝 x) (𝓝 q) := by
    have h := (continuousAt_extChartAt_symm'' hxTarget).tendsto
    simpa only [x, (extChartAt I c).left_inv hq] using h
  exact hfg.comp_tendsto (hchart.comp hpair)

/-- A germ equality at a physical chart point pulls back to the corresponding
pair-coordinate germ.  This is the neighbourhood-level bridge used when a
geometric source identity is known intrinsically at the physical point. -/
theorem eventuallyEq_pullback_chartPair
    {f g : M → ℝ} {q : M}
    (hq : q ∈ (extChartAt I (C.centres n)).source)
    (hfg : f =ᶠ[𝓝 q] g) :
    (fun y : ℝ × ℝ ↦
      f ((extChartAt I (C.centres n)).symm ((L).symm y)))
      =ᶠ[𝓝 (L (extChartAt I (C.centres n) q))]
    (fun y : ℝ × ℝ ↦
      g ((extChartAt I (C.centres n)).symm ((L).symm y))) := by
  exact eventuallyEq_pullback_chartPair_at I b hq hfg

/-- The homogeneous pair-coordinate cancellation equation becomes the
pointwise classical divergence equation for a local `C²` representative of
the physical correction plus the localized principal scalar. -/
theorem divergence_eq_zero_of_equationOn_sum
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (u : Raw I μ b C rho δ hE)
    (r : (ℝ × ℝ) → ℝ) (hr : ContDiffOn ℝ 2 r U)
    (hfr : (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
      =ᵐ[volume.restrict U] r)
    (heq :
      let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
        RiemannianFullChartPairWeakJet.first
          I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
            (u : X I μ b C rho δ hE) y
      let p := RiemannianPairSmoothScalarExtension.scalar
        I b (C.centres n) θ f
      let a := RiemannianPairSmoothFluxExtension.coefficient
        I b (C.centres n) ζ
      EquationOn (μ := volume) w a (G + classicalFirst w p) 0 U) :
    let p := RiemannianPairSmoothScalarExtension.scalar
      I b (C.centres n) θ f
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    ∀ x ∈ U, ∑ i, fderiv ℝ
      (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) = 0 := by
  dsimp only at heq ⊢
  let value : ℝ × ℝ → ℝ :=
    RiemannianFullChartPairWeakJet.value
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ
        (u : X I μ b C rho δ hE)
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
    RiemannianFullChartPairWeakJet.first
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
        (u : X I μ b C rho δ hE) y
  let fPhysical : ℝ × ℝ → ℝ := fun y ↦
    (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm ((L).symm y))
  let p := RiemannianPairSmoothScalarExtension.scalar
    I b (C.centres n) θ f
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  have hvalue : ∀ᵐ y ∂volume, y ∈ U → value y = fPhysical y :=
    RiemannianFullChartPairWeakJet.value_ae_eq_on_plateau
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ hUK hθone u
  have Hslot (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume value (G i) (w i) U := by
    have H2 := (RiemannianFullChartPairWeakJet.weak_univ
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs
        (u : X I μ b C rho δ hE) i i).restrict (subset_univ U)
    exact ⟨H2.1.1, fun Q hQ hQU ↦ ⟨(H2.2 Q hQ hQU).1,
      (H2.2 Q hQ hQU).2.1⟩⟩
  have Hphysical (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume fPhysical (G i) (w i) U :=
    (Hslot i).congr_ae_on hvalue (.of_forall fun _ _ ↦ rfl)
  have hθchart : tsupport θ ⊆ ClosableManifold.chartU I (C.centres n) :=
    hθs.trans (interior_subset.trans hKU)
  have hp : ContDiff ℝ 2 p :=
    RiemannianPairSmoothScalarExtension.contDiff_two_scalar
      I b (C.centres n) hθ hθchart hf
  have ha (i j : Fin 2) : ContDiffOn ℝ 1 (a i j) U :=
    ((RiemannianPairSmoothFluxExtension.contDiff_coefficient
      I b (C.centres n) hζ hζs i j).of_le (by norm_num)).contDiffOn
  exact divergence_eq_zero_of_weak_correction_add_classical
    w a hU ha hr hp.contDiffOn Hphysical heq hfr

/-- Fully assembled local classical cancellation.  The correction's sourced
weak equation and the localized principal source are cancelled first; the
result is then upgraded to the pointwise equation for the supplied `C²`
representative of the physical correction. -/
theorem divergence_eq_zero
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hθ : ContDiff ℝ ∞ θ)
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
    (hζgerm : ∀ y ∈ U, ζ =ᶠ[𝓝 y] 1)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (load : M → ℝ)
    (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
    (hloadEq : ∀ y ∈ U,
      load ((extChartAt I (C.centres n)).symm ((L).symm y)) =
        RiemannianSmoothChartFlux.laplacianField I f
          ((extChartAt I (C.centres n)).symm ((L).symm y)))
    (u : Raw I μ b C rho δ hE)
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p *
        DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p *
          DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b))
    (r : (ℝ × ℝ) → ℝ) (hr : ContDiffOn ℝ 2 r U)
    (hfr : (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
      =ᵐ[volume.restrict U] r) :
    let p := RiemannianPairSmoothScalarExtension.scalar
      I b (C.centres n) θ f
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    ∀ x ∈ U, ∑ i, fderiv ℝ
      (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) = 0 := by
  have hθchart : tsupport θ ⊆
      ClosableManifold.chartU I (C.centres n) :=
    hθs.trans (interior_subset.trans hKU)
  have hsourceLp : MemLp (RiemannianPairSmoothFluxExtension.source
      I b (C.centres n) ζ load) 2 volume :=
    RiemannianPairSmoothFluxExtension.memLp_source
      I b (C.centres n) hζ hζc hζs hload
  have heq := RiemannianPairGeometricCancellation.equationOn_sum
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hU hUchart hUK hθc hθchart hθone
      ζ hζ hζc hζs hζone hζgerm f hf load hsourceLp hloadEq u Hweak
  exact divergence_eq_zero_of_equationOn_sum
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hU hUK hKU hθs hθone ζ hζ hζs f hf u r hr hfr heq

end SteklovLean.RiemannianPairClassicalCancellation

/-- info: 'SteklovLean.RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair_at

/-- info: 'SteklovLean.RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalCancellation.eventuallyEq_pullback_chartPair

/-- info: 'SteklovLean.RiemannianPairClassicalCancellation.divergence_eq_zero_of_equationOn_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalCancellation.divergence_eq_zero_of_equationOn_sum

/-- info: 'SteklovLean.RiemannianPairClassicalCancellation.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairClassicalCancellation.divergence_eq_zero
