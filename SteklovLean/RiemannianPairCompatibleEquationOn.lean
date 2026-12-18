module

public import SteklovLean.RiemannianPairCompatibleFluxEquation
public import SteklovLean.VariableEllipticSourceCancellation

@[expose] public section

/-!
# The compatible Poisson equation for compact C1 tests

The geometric pair-coordinate equation was originally exposed for compact C2
tests.  Its flux and smooth geometric source are both in L2, so density gives
the exact `EquationOn` package consumed by source cancellation.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairCompatibleEquationOn

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22
open VariableEllipticWeakDivergence VariableEllipticSourceCancellation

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

/-- The literal transported compatible gradient satisfies the geometric
Poisson equation against every compact C1 test supported in the plateau. -/
theorem equationOn
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθone : ∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
    (hrLp : MemLp (RiemannianPairSmoothFluxExtension.source
      I b (C.centres n) ζ load) 2 volume)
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
    let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
      RiemannianFullChartPairWeakJet.first
        I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
          (u : X I μ b C rho δ hE) y
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    let r := RiemannianPairSmoothFluxExtension.source
      I b (C.centres n) ζ load
    EquationOn (μ := volume) w a G r U := by
  dsimp only
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
    RiemannianFullChartPairWeakJet.first
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
        (u : X I μ b C rho δ hE) y
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let r := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hG (j : Fin 2) : MemLp (G j) 2 volume :=
    RiemannianFullChartPairWeakJet.first_memLp
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ
        (u : X I μ b C rho δ hE) j
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (a i j) :=
    RiemannianPairSmoothFluxExtension.contDiff_coefficient
      I b (C.centres n) hζ hζs i j
  have hac (i j : Fin 2) : HasCompactSupport (a i j) :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
      I b (C.centres n) hζc i j
  have hflux (i : Fin 2) : MemLp (flux a G i) 2 volume :=
    flux_memLp a G hac ha hG i
  apply equationOn_of_contDiff_two w a G r U hU hflux hrLp
  intro φ hφ hφc hφU
  exact (RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθone ζ hζone u load Hweak φ hφ hφc hφU).2.2

end SteklovLean.RiemannianPairCompatibleEquationOn

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPairCompatibleEquationOn.equationOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairCompatibleEquationOn.equationOn

end AxiomCheck
