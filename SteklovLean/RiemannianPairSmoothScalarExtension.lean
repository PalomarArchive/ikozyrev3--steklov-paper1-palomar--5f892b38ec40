module

public import SteklovLean.BasisPairJacobian
public import SteklovLean.ChartBridge

@[expose] public section

/-!
# Compact smooth scalar extensions in pair coordinates

A chart scalar is localized while the inverse chart is still evaluated only
on its honest target.  After transport through the selected basis, this gives
the compactly supported classical scalar whose jet is added to the weak
Poisson correction.
-/

noncomputable section

open Bundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPairSmoothScalarExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- A physical smooth scalar, localized in one chart and transported to the
literal coordinate plane `ℝ × ℝ`. -/
def scalar (θ : E → ℝ) (u : M → ℝ) (y : ℝ × ℝ) : ℝ :=
  θ ((BasisPairJacobian.toPair b).symm y) * u ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y))

/-- Localization inside the genuine inverse-chart target makes the pair
reading globally smooth. -/
theorem contDiff_scalar {θ : E → ℝ} {u : M → ℝ}
    (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ⊆ ClosableManifold.chartU I c)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    ContDiff ℝ ∞ (scalar I b c θ u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let z : E := (BasisPairJacobian.toPair b).symm y
  by_cases hz : z ∈ tsupport θ
  · have hzU : z ∈ ClosableManifold.chartU I c := hθs hz
    have htargetN : (extChartAt I c).target ∈ 𝓝 z :=
      mem_of_superset (ClosableManifold.isOpen_chartU I c |>.mem_nhds hzU)
        (ClosableManifold.chartU_subset_target I c)
    have hinv : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I c).symm z :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
        htargetN
    have hucomp : ContDiffAt ℝ ∞ (u ∘ (extChartAt I c).symm) z :=
      contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt.comp z hinv)
    have hL : ContDiffAt ℝ ∞ ((BasisPairJacobian.toPair b).symm : (ℝ × ℝ) → E) y :=
      (BasisPairJacobian.toPair b).symm.contDiff.contDiffAt
    exact (hθ.contDiffAt.comp y hL).mul (hucomp.comp y hL)
  · have hzero : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have hzeroPair : (θ ∘ (BasisPairJacobian.toPair b).symm) =ᶠ[𝓝 y] 0 :=
      hzero.comp_tendsto (BasisPairJacobian.toPair b).symm.continuous.continuousAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzeroPair] with q hq
    change θ ((BasisPairJacobian.toPair b).symm q) = 0 at hq
    simp only [scalar, hq, zero_mul]

/-- The finite-order version needed for a classical second-order
source calculation.  Only `C²` regularity of the physical scalar is used. -/
theorem contDiff_two_scalar {θ : E → ℝ} {u : M → ℝ}
    (hθ : ContDiff ℝ ∞ θ)
    (hθs : tsupport θ ⊆ ClosableManifold.chartU I c)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) :
    ContDiff ℝ 2 (scalar I b c θ u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let z : E := (BasisPairJacobian.toPair b).symm y
  by_cases hz : z ∈ tsupport θ
  · have hzU : z ∈ ClosableManifold.chartU I c := hθs hz
    have htargetN : (extChartAt I c).target ∈ 𝓝 z :=
      mem_of_superset (ClosableManifold.isOpen_chartU I c |>.mem_nhds hzU)
        (ClosableManifold.chartU_subset_target I c)
    have hinv : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I c).symm z :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt
        htargetN).of_le (by norm_num)
    have hucomp : ContDiffAt ℝ 2 (u ∘ (extChartAt I c).symm) z :=
      contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt.comp z hinv)
    have hLtop : ContDiffAt ℝ ∞
        ((BasisPairJacobian.toPair b).symm : (ℝ × ℝ) → E) y :=
      (BasisPairJacobian.toPair b).symm.contDiff.contDiffAt
    have hL : ContDiffAt ℝ 2
        ((BasisPairJacobian.toPair b).symm : (ℝ × ℝ) → E) y :=
      hLtop.of_le (by norm_num)
    exact (hθ.contDiffAt.of_le (by norm_num) |>.comp y hL).mul
      (hucomp.comp y hL)
  · have hzero : θ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have hzeroPair : (θ ∘ (BasisPairJacobian.toPair b).symm) =ᶠ[𝓝 y] 0 :=
      hzero.comp_tendsto (BasisPairJacobian.toPair b).symm.continuous.continuousAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzeroPair] with q hq
    change θ ((BasisPairJacobian.toPair b).symm q) = 0 at hq
    simp only [scalar, hq, zero_mul]

/-- Compact support is inherited from the localizing chart cutoff. -/
theorem hasCompactSupport_scalar {θ : E → ℝ} (hθc : HasCompactSupport θ)
    (u : M → ℝ) : HasCompactSupport (scalar I b c θ u) := by
  have hc : HasCompactSupport (θ ∘ (BasisPairJacobian.toPair b).symm) :=
    hθc.comp_homeomorph (BasisPairJacobian.toPair b).symm.toHomeomorph
  exact hc.mul_right

/-- On a cutoff plateau the localized pair scalar is literally the physical
chart reading, as a germ. -/
theorem scalar_eventuallyEq {θ : E → ℝ} {u : M → ℝ} {y : ℝ × ℝ}
    (hθone : θ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] 1) :
    scalar I b c θ u =ᶠ[𝓝 y]
      ((u ∘ (extChartAt I c).symm) ∘ (BasisPairJacobian.toPair b).symm) := by
  have hone : (θ ∘ (BasisPairJacobian.toPair b).symm) =ᶠ[𝓝 y] 1 :=
    hθone.comp_tendsto (BasisPairJacobian.toPair b).symm.continuous.continuousAt
  filter_upwards [hone] with q hq
  change θ ((BasisPairJacobian.toPair b).symm q) = 1 at hq
  simp only [scalar, hq, one_mul, comp_apply]

end SteklovLean.RiemannianPairSmoothScalarExtension

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPairSmoothScalarExtension.contDiff_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothScalarExtension.contDiff_scalar

/-- info: 'SteklovLean.RiemannianPairSmoothScalarExtension.contDiff_two_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothScalarExtension.contDiff_two_scalar

end AxiomCheck
