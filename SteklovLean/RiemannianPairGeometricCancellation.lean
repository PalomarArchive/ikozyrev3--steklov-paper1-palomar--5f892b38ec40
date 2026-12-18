module

public import SteklovLean.RiemannianPairClassicalSource
public import SteklovLean.RiemannianPairCompatibleEquationOn

@[expose] public section

/-!
# Exact cancellation of a smooth principal scalar and its weak correction

The classical principal scalar contributes minus its geometric Laplacian
source.  A compatible weak Poisson correction contributes the same source
with the opposite sign.  Their literal pair-coordinate gradient sum therefore
satisfies a homogeneous equation for every compact C1 test.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairGeometricCancellation

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22
open VariableEllipticSourceCancellation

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
  (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- Exact homogeneous weak equation for the literal sum of a smooth physical
scalar and a compatible correction solving its intrinsic Poisson equation. -/
theorem equationOn_sum
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ ClosableManifold.chartU I (C.centres n))
    (hθone : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
    (hζgerm : ∀ y ∈ U, ζ =ᶠ[𝓝 y] 1)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (load : M → ℝ)
    (hsourceLp : MemLp (RiemannianPairSmoothFluxExtension.source
      I b (C.centres n) ζ load)
        2 volume)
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
          ∂(Pointwise.riemannianMeasure I μ b)) :
    let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
      RiemannianFullChartPairWeakJet.first
        I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
          (u : X I μ b C rho δ hE) y
    let p := RiemannianPairSmoothScalarExtension.scalar
      I b (C.centres n) θ f
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    EquationOn (μ := volume) w a (G + classicalFirst w p) 0 U := by
  dsimp only
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
    RiemannianFullChartPairWeakJet.first
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
        (u : X I μ b C rho δ hE) y
  let p := RiemannianPairSmoothScalarExtension.scalar
    I b (C.centres n) θ f
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let sourceCorr := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  let sourceGeom := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ (RiemannianSmoothChartFlux.laplacianField I f)
  have hcorr : EquationOn (μ := volume) w a G sourceCorr U :=
    RiemannianPairCompatibleEquationOn.equationOn
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ hU hUchart hUK hθone
        ζ hζ hζc hζs hζone u
        load hsourceLp Hweak
  have hcorrGeom : EquationOn (μ := volume) w a G sourceGeom U :=
    hcorr.congr_source_on fun y hy ↦ by
      simp only [sourceCorr, sourceGeom,
        RiemannianPairSmoothFluxExtension.source]
      rw [hloadEq y hy]
  have hprincipal : EquationOn (μ := volume) w a (classicalFirst w p)
      (-sourceGeom) U :=
    RiemannianPairClassicalSource.equationOn_neg_geometric_source
      I b (C.centres n) hθ hθc hθs hζ hζc hζs hf hUchart
        hθone hζgerm
  exact equation_add_cancel w a G (classicalFirst w p) sourceGeom U
    hcorrGeom hprincipal

end SteklovLean.RiemannianPairGeometricCancellation

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPairGeometricCancellation.equationOn_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairGeometricCancellation.equationOn_sum

end AxiomCheck
