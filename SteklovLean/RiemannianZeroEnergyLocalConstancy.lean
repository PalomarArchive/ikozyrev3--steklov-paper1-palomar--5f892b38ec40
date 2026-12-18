module

public import SteklovLean.LocalZeroDifferential
public import SteklovLean.ZeroDifferentialLocalConstancy
public import SteklovLean.CompactStrongMaximumBoundary
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Local constancy from zero Riemannian energy

For a `C¹` scalar on a smooth manifold, vanishing of the integral of the
nonnegative squared gradient norm makes the differential vanish almost
everywhere.  Positivity of the measure on open sets upgrades this to
pointwise vanishing on the manifold interior, where the standard chart
argument gives local constancy.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianZeroEnergyLocalConstancy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure M) [μ.IsOpenPosMeasure]

/-- Zero total squared-gradient energy forces the manifold differential to
vanish at every interior point. -/
theorem mvfderiv_eq_zero_on_interior
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M))
    (hint : Integrable (fun p ↦ ‖ContGrad.grad I f p‖ ^ 2) μ)
    (henergy : (∫ p, ‖ContGrad.grad I f p‖ ^ 2 ∂μ) = 0) :
    ∀ p ∈ I.interior M, mvfderiv I f p = 0 := by
  have haeSq : (fun p ↦ ‖ContGrad.grad I f p‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun p ↦ sq_nonneg ‖ContGrad.grad I f p‖) hint).mp henergy
  have haeGrad : ∀ᵐ p ∂μ, ContGrad.grad I f p = 0 := by
    filter_upwards [haeSq] with p hp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have haeDiff : ∀ᵐ p ∂μ, mvfderiv I f p = 0 := by
    filter_upwards [haeGrad] with p hp
    ext w
    simp [ContGrad.mvfderiv_eq_inner_grad I f p w, hp]
  exact LocalZeroDifferential.eq_zero_on I μ
    (I.isOpen_interior (n := ∞) (by simp)) hf
    (haeDiff.mono fun _ hp _ ↦ hp)

/-- At every ordinary interior point, zero total energy gives the exact local
constancy conclusion used by the compact boundary-propagation theorem. -/
theorem eventuallyEq_const_of_energy_eq_zero
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (I.interior M))
    (hint : Integrable (fun p ↦ ‖ContGrad.grad I f p‖ ^ 2) μ)
    (henergy : (∫ p, ‖ContGrad.grad I f p‖ ^ 2 ∂μ) = 0)
    {p : M} (hp : p ∈ I.interior M) :
    f =ᶠ[𝓝 p] Function.const M (f p) := by
  have hz := mvfderiv_eq_zero_on_interior I μ hf hint henergy
  obtain ⟨U, hU, hpU, -, hconst⟩ :=
    ZeroDifferentialLocalConstancy.exists_neighborhood I
      (I.isOpen_interior (n := ∞) (by simp)) hf hz hp hp
  filter_upwards [hU.mem_nhds hpU] with q hq
  exact hconst q hq

/-- On a compact manifold whose components meet the boundary, zero total
energy and zero boundary values force a smooth scalar to vanish.  This is the
energy alternative to invoking a general strong maximum principle. -/
theorem eq_zero_of_boundary_of_energy_eq_zero
    [CompactSpace M] [Nonempty M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hcomponents : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ I.boundary M)
    (hboundary : EqOn f 0 (I.boundary M))
    (hint : Integrable (fun p ↦ ‖ContGrad.grad I f p‖ ^ 2) μ)
    (henergy : (∫ p, ‖ContGrad.grad I f p‖ ^ 2 ∂μ) = 0) :
    f = 0 := by
  have hlocal (q : M) (hq : q ∉ I.boundary M) :
      f =ᶠ[𝓝 q] Function.const M (f q) := by
    have hqInterior : q ∈ I.interior M := by
      have : q ∈ (I.boundary M)ᶜ := hq
      rwa [I.compl_boundary] at this
    exact eventuallyEq_const_of_energy_eq_zero I μ hf.contMDiffOn
      hint henergy hqInterior
  exact CompactStrongMaximumBoundary.eq_zero_of_boundary hf.continuous
    hcomponents hboundary
    (fun q hq _ ↦ hlocal q hq)
    (fun q hq _ ↦ hlocal q hq)

end SteklovLean.RiemannianZeroEnergyLocalConstancy

section AxiomCheck

open SteklovLean.RiemannianZeroEnergyLocalConstancy

/-- info: 'SteklovLean.RiemannianZeroEnergyLocalConstancy.mvfderiv_eq_zero_on_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mvfderiv_eq_zero_on_interior

/-- info: 'SteklovLean.RiemannianZeroEnergyLocalConstancy.eventuallyEq_const_of_energy_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventuallyEq_const_of_energy_eq_zero

/-- info: 'SteklovLean.RiemannianZeroEnergyLocalConstancy.eq_zero_of_boundary_of_energy_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_boundary_of_energy_eq_zero

end AxiomCheck
