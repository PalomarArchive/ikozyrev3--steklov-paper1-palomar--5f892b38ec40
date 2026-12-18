module

public import SteklovLean.RiemannianPairCompatibleFluxEquation
public import SteklovLean.SmoothDirectionalLoadJet
public import SteklovLean.RiemannianFluxUniformConstants
public import SteklovLean.VariableEllipticWeakJetAllOrders
public import SteklovLean.HalfSpacePairNormalGainTransport

@[expose] public section

/-!
# The retained all-order smooth-load seed for a Riemannian chart

The transported compatible pair jet is a genuine global weak `H²` state.
On a chart plateau its physical equation has the smooth compact source used by
the arbitrary-order recursion.  This module packages those two facts together
without localizing the equation coefficient and therefore without introducing
a cutoff commutator at the root.
-/

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairSmoothLoadSeed

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22
open VariableEllipticWeakDivergence VariableEllipticWeakJetState
open VariableEllipticWeakJetLevelAssembly
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceFiniteReflectionSobolev
open AffineHaarWeakTransport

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

/-- The three transported pair slots form the global weak `H²` state used
by the recursive variable-coefficient API. -/
def state (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    GlobalWeakH2State volume w where
  value := RiemannianFullChartPairWeakJet.value
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      (u : X I μ b C rho δ hE)
  gradient := fun i ↦ RiemannianFullChartPairWeakJet.first
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
      (u : X I μ b C rho δ hE)
  hessian := fun i j ↦ RiemannianFullChartPairWeakJet.second
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ i j
      (u : X I μ b C rho δ hE)
  value_memLp := RiemannianFullChartPairWeakJet.value_memLp
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      (u : X I μ b C rho δ hE)
  gradient_memLp := fun i ↦
    RiemannianFullChartPairWeakJet.first_memLp
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ
        (u : X I μ b C rho δ hE) i
  hessian_memLp := fun i j ↦
    RiemannianFullChartPairWeakJet.second_memLp
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ
        (u : X I μ b C rho δ hE) i j
  first := fun i ↦ RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_first
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs
      (u : X I μ b C rho δ hE) i
  second := fun i j ↦ RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_second
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs
      (u : X I μ b C rho δ hE) i j

/-- Every representative in the concrete pair state vanishes almost
everywhere outside the linear image of the compact chart buffer. -/
theorem state_zero_ae_outside
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    ∀ᵐ y ∂volume, y ∉ L '' K →
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value y = 0 ∧
      (∀ i, (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).gradient i y = 0) ∧
      ∀ i j, (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).hessian i j y = 0 := by
  have H :=
    RiemannianFullChartAffineWeakJet.transportedJet_zero_ae_outside
      I μ b C rho hE hrho hpos n hK hKT θ hθ
        volume L 0 (delta := δ) (u : X I μ b C rho δ hE)
  simpa [state, RiemannianFullChartPairWeakJet.value,
    RiemannianFullChartPairWeakJet.first,
    RiemannianFullChartPairWeakJet.second,
    RiemannianFullChartPairWeakJet.pairJet,
    AffineHaarWeakTransport.affine] using H

/-- The literal compact representative of the scalar slot. -/
def compactValue
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) : (ℝ × ℝ) → ℝ :=
  (L '' K).indicator
    (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value

/-- The original `L²` representative equals the compact representative
almost everywhere. -/
theorem value_ae_compactValue
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value
      =ᵐ[volume] compactValue I μ b C rho δ hE hrho hpos n
        hK hKT θ hθ hθs u := by
  filter_upwards [state_zero_ae_outside I μ b C rho δ hE hrho hpos n
      hK hKT θ hθ hθs u] with y hy
  by_cases hmem : y ∈ L '' K
  · simp [compactValue, hmem]
  · simp [compactValue, hmem, (hy hmem).1]

/-- The same concrete weak `H²` state with only its scalar slot replaced by
the literal compact representative. -/
def compactState
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    GlobalWeakH2State volume w :=
  GlobalWeakH2State.replaceValue volume w
    (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
    (compactValue I μ b C rho δ hE hrho hpos n
      hK hKT θ hθ hθs u)
    (value_ae_compactValue I μ b C rho δ hE hrho hpos n
      hK hKT θ hθ hθs u)

/-- The replacement makes compact support literal rather than merely an
almost-everywhere carrier statement. -/
theorem compactState_value_hasCompactSupport
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    HasCompactSupport
      (compactState I μ b C rho δ hE hrho hpos n
        hK hKT θ hθ hθs u).value := by
  apply HasCompactSupport.intro
    (hK.image (BasisPairJacobian.toPair b).continuous)
  intro y hy
  change (L '' K).indicator
    (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value y = 0
  exact indicator_of_notMem hy _

/-- The physical chart equation, its canonical smooth source jet and the
transported weak `H²` state as one retained recursion seed. -/
def seed
    {U : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    LocalEquationFirstJet.WithLoadData w a
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u) U := by
  dsimp only
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hs : ContDiff ℝ ∞ s :=
    RiemannianPairSmoothFluxExtension.contDiff_source
      I b (C.centres n) hζ hζs hload
  have hsc : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hequation := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθone ζ hζone u load Hweak
  exact SmoothDirectionalLoadJet.localEquationWithLoadData
    w a (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
      s hs hsc (by
        intro φ hφ hφc hφU
        simpa [a, s, state] using hequation φ hφ hφc hφU)

/-- The concrete physical chart equation admits a noncircular second-ready
root.  The third derivatives used in the readiness proof are outputs of the
preparatory elliptic step, not hypotheses on the compatible solution. -/
theorem secondReady_nonempty
    {U : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (patch : PatchData w (VariableEllipticCutoffSource.coefficient χ
      (RiemannianPairSmoothFluxExtension.coefficient
        I b (C.centres n) ζ)))
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ patch.V)
    {V : Set (ℝ × ℝ)} (hVU : V ⊆ U) (hVpatch : V ⊆ patch.V)
    (ζr : ℝ × ℝ → ℝ) (hζr : ContDiff ℝ ∞ ζr)
    (hζrc : HasCompactSupport ζr) (hζrV : tsupport ζr ⊆ V) :
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    ∃ _ : FiniteGradientJetData 1 w
        (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u) V,
      Nonempty (SecondReadyCycleData w
        (VariableEllipticCutoffSource.coefficient ζr a)
        (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)) := by
  dsimp only
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hs : ContDiff ℝ ∞ s :=
    RiemannianPairSmoothFluxExtension.contDiff_source
      I b (C.centres n) hζ hζs hload
  have hsc : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hequation := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθone ζ hζone u load Hweak
  refine SmoothDirectionalLoadJet.secondReady_nonempty
    w a (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
      s hs hsc ?_ χ hχ hχc hχU ?_ ?_ patch
        ψ hψ hψc hψV hVU hVpatch ζr hζr hζrc hζrV
  · intro φ hφ hφc hφU
    simpa [a, s, state] using hequation φ hφ hφc hφU
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
        I b (C.centres n) hζc i j
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.contDiff_coefficient
        I b (C.centres n) hζ hζs i j

/-- The concrete Riemannian chart equation supplies genuine finite gradient
jets of every odd depth on any compact target inside its elliptic plateau.
All nested cutoffs and patches are constructed internally. -/
theorem oddGradientData_nonempty
    {U target : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U) :
    Nonempty (∀ order : ℕ, FiniteGradientJetData (2 * order + 1) w
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
      target) := by
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hs : ContDiff ℝ ∞ s :=
    RiemannianPairSmoothFluxExtension.contDiff_source
      I b (C.centres n) hζ hζs hload
  have hsc : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hequation := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθone ζ hζone u load Hweak
  obtain ⟨κ, hκ, helliptic⟩ :=
    RiemannianFluxUniformConstants.ellipticity
      I b (C.centres n) hK hKT
  refine SmoothDirectionalLoadJet.oddGradientData_nonempty
    w a (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
      s hs hsc ?_ ?_ ?_ target_compact U_open target_subset_U
      κ hκ ?_
  · intro φ hφ hφc hφU
    simpa [a, s, state] using hequation φ hφ hφc hφU
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
        I b (C.centres n) hζc i j
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.contDiff_coefficient
        I b (C.centres n) hζ hζs i j
  · intro y hy ξ
    simpa [a, RiemannianPairSmoothFluxExtension.coefficient,
      hζone y hy, Fin.sum_univ_two] using
        helliptic ((L).symm y) (hUK y hy) ξ

/-- Retain the stronger output of the concrete Riemannian bootstrap: at every
odd finite depth this returns the actual nested equation domain, localized
coefficient and root load-readiness package. -/
theorem oddNestedLoadReadyStage_nonempty
    {U target : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U) :
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    Nonempty (∀ order : ℕ,
      SmoothDirectionalLoadJet.NestedLoadReadyStage (2 * order + 1) w a
        (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
        target U) := by
  dsimp only
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let s := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hs : ContDiff ℝ ∞ s :=
    RiemannianPairSmoothFluxExtension.contDiff_source
      I b (C.centres n) hζ hζs hload
  have hsc : HasCompactSupport s :=
    RiemannianPairSmoothFluxExtension.hasCompactSupport_source
      I b (C.centres n) hζc load
  have hequation := RiemannianPairCompatibleFluxEquation.equation
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθone ζ hζone u load Hweak
  obtain ⟨κ, hκ, helliptic⟩ :=
    RiemannianFluxUniformConstants.ellipticity
      I b (C.centres n) hK hKT
  refine SmoothDirectionalLoadJet.oddNestedLoadReadyStage_nonempty
    w a (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
      s hs hsc ?_ ?_ ?_ target_compact U_open target_subset_U
      κ hκ ?_
  · intro φ hφ hφc hφU
    simpa [a, s, state] using hequation φ hφ hφc hφU
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient
        I b (C.centres n) hζc i j
  · exact fun i j ↦
      RiemannianPairSmoothFluxExtension.contDiff_coefficient
        I b (C.centres n) hζ hζs i j
  · intro y hy ξ
    simpa [a, RiemannianPairSmoothFluxExtension.coefficient,
      hζone y hy, Fin.sum_univ_two] using
        helliptic ((L).symm y) (hUK y hy) ξ

/-- Change the common root of an already constructed nested-stage family to
the literal compact representative, without rebuilding any analytic stage. -/
def compactNestedStages
    {target U : Set (ℝ × ℝ)}
    (hθs : tsupport θ ⊆ interior K)
    (u : Raw I μ b C rho δ hE)
    (a : Fin 2 → Fin 2 → (ℝ × ℝ) → ℝ)
    (stages : ∀ order : ℕ,
      SmoothDirectionalLoadJet.NestedLoadReadyStage (2 * order + 1) w a
        (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
        target U) :
    ∀ order : ℕ,
      SmoothDirectionalLoadJet.NestedLoadReadyStage (2 * order + 1) w a
        (compactState I μ b C rho δ hE hrho hpos n
          hK hKT θ hθ hθs u) target U :=
  fun order ↦ by
    simpa [compactState] using
      (stages order).replaceValue
        (compactValue I μ b C rho δ hE hrho hpos n
          hK hKT θ hθ hθs u)
        (value_ae_compactValue I μ b C rho δ hE hrho hpos n
          hK hKT θ hθ hθs u)

/-- Closed-half-space smoothness endpoint for a compactly localized
compatible Riemannian chart equation. The nested readiness family, compact
scalar representative, coupled roots and all finite diagonal runs are
constructed inside the proof. In a physical boundary application the
cutoff-identification assumptions still have to be checked; the compact
interior carrier built here does not by itself supply a cutoff plateau at
the boundary seam. -/
theorem contDiffOn_infty_compactValue_of_compatible_equation
    {U target : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (hUupper : pairToArrow '' U ⊆ openUpperHalfPlane)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiTarget : tsupport chi ∩ openUpperHalfPlane ⊆
      pairToArrow '' target)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        (transportedState (compactState I μ b C rho δ hE hrho hpos n
          hK hKT θ hθ hθs u)).value
            ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
              (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  obtain ⟨stages⟩ := oddNestedLoadReadyStage_nonempty
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθs hθone ζ hζ hζc hζs hζone
      u load hload Hweak target_compact U_open target_subset_U
  let compactStages := compactNestedStages
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u a stages
  obtain ⟨κ, hκ, helliptic⟩ :=
    RiemannianFluxUniformConstants.ellipticity
      I b (C.centres n) hK hKT
  apply HalfSpacePairNormalGainTransport.CoupledDiagonalState.contDiffOn_infty_of_odd_nested_stages
      (compactState I μ b C rho δ hE hrho hpos n
        hK hKT θ hθ hθs u)
      (compactState_value_hasCompactSupport I μ b C rho δ hE hrho hpos n
        hK hKT θ hθ hθs u)
      a compactStages target_compact hUupper
      (fun i j ↦ RiemannianPairSmoothFluxExtension.contDiff_coefficient
        I b (C.centres n) hζ hζs i j)
      hκ
  · intro y hy ξ
    simpa [a, RiemannianPairSmoothFluxExtension.coefficient,
      hζone y hy, Fin.sum_univ_two] using
        helliptic ((L).symm y) (hUK y hy) ξ
  · exact hchi
  · exact hchic
  · exact hchiTarget
  · exact hO
  · exact hpsi
  · exact hpsic
  · exact hpsione
  · exact hr
  · exact hfr

/-- The value component of the concrete compatible Riemannian pair jet has a
smooth representative on every open set admitting a compactly supported
plateau inside the elliptic chart target.  The representative and its
almost-everywhere identification are both stated in the original pair
coordinates. -/
theorem exists_contDiff_infty_ae_value
    {U target O : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (L).symm y ∈ K)
    (hθs : tsupport θ ⊆ interior K)
    (hθone : ∀ y ∈ U, θ =ᶠ[nhds ((L).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hζone : ∀ y ∈ U, ζ y = 1)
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
    (target_compact : IsCompact target)
    (U_open : IsOpen U) (target_subset_U : target ⊆ U)
    (O_open : IsOpen O)
    (ψ : ℝ × ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψtarget : tsupport ψ ⊆ target)
    (hψone : ∀ y ∈ O, ψ y = 1) :
    ∃ r : (ℝ × ℝ) → ℝ, ContDiffOn ℝ ∞ r O ∧
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value
        =ᵐ[volume.restrict O] r ∧
      (fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)))
          =ᵐ[volume.restrict O] r := by
  obtain ⟨gradientData⟩ := oddGradientData_nonempty
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ
      hUchart hUK hθs hθone ζ hζ hζc hζs hζone u load hload Hweak
        target_compact U_open target_subset_U
  obtain ⟨r, hrSmooth, hrState⟩ :=
    VariableEllipticWeakJetAllOrders.exists_contDiff_infty_ae_of_finiteGradientData_plane
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u)
        gradientData O_open ψ hψ hψc hψtarget hψone
  have hOtarget : O ⊆ target := by
    intro y hy
    apply hψtarget
    apply subset_closure
    simp [Function.mem_support, hψone y hy]
  have hOU : O ⊆ U := hOtarget.trans target_subset_U
  have hvalue := RiemannianFullChartPairWeakJet.value_ae_eq_on_plateau
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ hUK hθone u
  have hvalueO :
      (state I μ b C rho δ hE hrho hpos n hK hKT θ hθ hθs u).value
        =ᵐ[volume.restrict O]
      fun y ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm y)) := by
    filter_upwards [ae_restrict_of_ae hvalue,
      ae_restrict_mem O_open.measurableSet] with y hy hyO
    simpa [state] using hy (hOU hyO)
  exact ⟨r, hrSmooth, hrState, hvalueO.symm.trans hrState⟩

end SteklovLean.RiemannianPairSmoothLoadSeed

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.state

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.seed

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.secondReady_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.secondReady_nonempty

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.oddGradientData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.oddGradientData_nonempty

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.oddNestedLoadReadyStage_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.oddNestedLoadReadyStage_nonempty

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.compactState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.compactState

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.compactNestedStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.compactNestedStages

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.contDiffOn_infty_compactValue_of_compatible_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.contDiffOn_infty_compactValue_of_compatible_equation

/-- info: 'SteklovLean.RiemannianPairSmoothLoadSeed.exists_contDiff_infty_ae_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothLoadSeed.exists_contDiff_infty_ae_value

end AxiomCheck
