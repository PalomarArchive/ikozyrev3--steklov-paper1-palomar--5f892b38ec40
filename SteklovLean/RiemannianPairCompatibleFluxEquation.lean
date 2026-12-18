module

public import SteklovLean.RiemannianFullChartPairWeakJet
public import SteklovLean.RiemannianPairModelFluxEquation
public import SteklovLean.RiemannianPairSmoothFluxExtension
public import SteklovLean.VariableEllipticWeakDivergence

@[expose] public section

/-!
# The physical weak equation for the transported compatible jet

This is the representative-sensitive bridge between the geometric Poisson
equation and the global pair-coordinate weak jet.  On the common cutoff
plateau the jet's first slots are the actual physical covector readings almost
everywhere, so the compact smooth coefficient extension gives exactly the
physical Riemannian flux in every test integral.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPairCompatibleFluxEquation

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas
open VariableEllipticWeakDivergence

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
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (θ : E → ℝ) (hθ : ContDiff ℝ ∞ θ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ

/-- The geometric Poisson equation remains valid after replacing its physical
gradient readings by the transported compatible weak jet and its coefficients
and source by their smooth compact extensions. -/
theorem equation
    {U : Set (ℝ × ℝ)}
    (hUchart : U ⊆ L '' ClosableManifold.chartU I (C.centres n))
    (hUK : ∀ y ∈ U, (BasisPairJacobian.toPair b).symm y ∈ K)
    (hθone : ∀ y ∈ U,
      θ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (ζ : ℝ × ℝ → ℝ) (hζone : ∀ y ∈ U, ζ y = 1)
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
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
    let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦ RiemannianFullChartPairWeakJet.first
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
        (u : X I μ b C rho δ hE) y
    let a := RiemannianPairSmoothFluxExtension.coefficient
      I b (C.centres n) ζ
    let r := RiemannianPairSmoothFluxExtension.source
      I b (C.centres n) ζ load
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun y ↦ ∑ i, flux a G i y * fderiv ℝ φ y (w i)) volume ∧
      Integrable (fun y ↦ r y * φ y) volume ∧
      (∫ y, ∑ i, flux a G i y * fderiv ℝ φ y (w i)) =
        ∫ y, r y * φ y := by
  dsimp only
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦ RiemannianFullChartPairWeakJet.first
    I μ b C rho δ hE hrho hpos n hK hKT θ hθ i
      (u : X I μ b C rho δ hE) y
  let a := RiemannianPairSmoothFluxExtension.coefficient
    I b (C.centres n) ζ
  let r := RiemannianPairSmoothFluxExtension.source
    I b (C.centres n) ζ load
  have hUchart' : ∀ y ∈ U, (BasisPairJacobian.toPair b).symm y ∈
      ClosableManifold.chartU I (C.centres n) := by
    intro y hy
    obtain ⟨z, hz, he⟩ := hUchart hy
    simpa only [← he, ContinuousLinearEquiv.symm_apply_apply] using hz
  have hfirst (i : Fin 2) : ∀ᵐ y ∂volume, y ∈ U →
      G i y = InvariantFieldChartLimits.gradientFieldChartReading
        I b (C.centres n) (InvariantWeakW22T.raw I μ b u.1).gradient i
          ((BasisPairJacobian.toPair b).symm y) :=
    RiemannianFullChartPairWeakJet.first_ae_eq_physical_on_plateau
      I μ b C rho δ hE hrho hpos n hK hKT θ hθ hUK hUchart' hθone u i
  intro φ hφ hφc hφU
  have hp := RiemannianPairModelFluxEquation.equation I μ b (C.centres n)
    load (InvariantWeakW22T.raw I μ b u.1).gradient Hweak
      φ hφ hφc (hφU.trans hUchart)
  have hleft : (fun y ↦ ∑ i, flux a G i y * fderiv ℝ φ y (w i)) =ᵐ[volume]
      (fun y ↦ ∑ i, RiemannianWeakFluxL2.flux I b (C.centres n)
        (InvariantWeakW22T.raw I μ b u.1).gradient i
          ((BasisPairJacobian.toPair b).symm y) *
          fderiv ℝ φ y (w i)) := by
    filter_upwards [hfirst 0, hfirst 1] with y h0 h1
    by_cases hy : y ∈ tsupport φ
    · have hyU := hφU hy
      have hrow (i : Fin 2) : flux a G i y =
          RiemannianWeakFluxL2.flux I b (C.centres n)
            (InvariantWeakW22T.raw I μ b u.1).gradient i
              ((BasisPairJacobian.toPair b).symm y) := by
        simp only [flux, Fin.sum_univ_two, a,
          RiemannianPairSmoothFluxExtension.coefficient,
          RiemannianWeakFluxL2.flux, hζone y hyU, one_mul, G,
          h0 hyU, h1 hyU]
      apply Finset.sum_congr rfl
      intro i _
      rw [hrow i]
    · have hd (i : Fin 2) : fderiv ℝ φ y (w i) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
          (f := fun z ↦ fderiv ℝ φ z (w i))
        exact fun hz ↦ hy ((tsupport_fderiv_apply_subset ℝ (w i)) hz)
      simp only [hd, mul_zero, Finset.sum_const_zero]
  have hright : (fun y ↦ r y * φ y) =ᵐ[volume]
      (fun y ↦ RiemannianChartArea.area I b (C.centres n)
        ((extChartAt I (C.centres n)).symm
          ((BasisPairJacobian.toPair b).symm y)) *
          load ((extChartAt I (C.centres n)).symm
            ((BasisPairJacobian.toPair b).symm y)) * φ y) := by
    exact Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ tsupport φ
      · have hyU := hφU hy
        simp only [r, RiemannianPairSmoothFluxExtension.source,
          hζone y hyU, one_mul]
      · have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [hz, mul_zero]
  refine ⟨hp.1.congr hleft.symm, hp.2.1.congr hright.symm, ?_⟩
  exact (integral_congr_ae hleft).trans (hp.2.2.trans (integral_congr_ae hright).symm)

end SteklovLean.RiemannianPairCompatibleFluxEquation

/-- info: 'SteklovLean.RiemannianPairCompatibleFluxEquation.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairCompatibleFluxEquation.equation
