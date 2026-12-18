module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace SteklovLean.NormalSecondChain

variable {U V W Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Explicit second derivative of a composition, with the derivative of the inner map separated
from the Hessian of the outer map. -/
theorem fderiv_comp_second_apply {φ : V → W} {T : U → V}
    (hφ : ContDiff ℝ 2 φ) (hT : ContDiff ℝ 2 T) (y v w : U) :
    fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ T) z v) y w =
      fderiv ℝ φ (T y) (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w) +
        fderiv ℝ (fderiv ℝ φ) (T y) (fderiv ℝ T y w) (fderiv ℝ T y v) := by
  have hTd : DifferentiableAt ℝ T y :=
    (hT.differentiable (by norm_num)) y
  have hcomp : ∀ z, fderiv ℝ (φ ∘ T) z =
      (fderiv ℝ φ (T z)).comp (fderiv ℝ T z) := by
    intro z
    exact fderiv_comp (f := T) (x := z) (g := φ)
      ((hφ.differentiable (by norm_num)) (T z))
      ((hT.differentiable (by norm_num)) z)
  have hφone : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)
  have hTone : ContDiff ℝ 1 (fderiv ℝ T) :=
    hT.fderiv_right (by norm_num)
  have hc : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ (T z)) y :=
    ((hφone.differentiable (by norm_num)) (T y)).comp y hTd
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ T z v) y :=
    ((hTone.clm_apply contDiff_const).differentiable (by norm_num)) y
  have houter : fderiv ℝ (fun z ↦ fderiv ℝ φ (T z)) y =
      (fderiv ℝ (fderiv ℝ φ) (T y)).comp (fderiv ℝ T y) := by
    exact fderiv_comp (f := T) (x := y) (g := fderiv ℝ φ)
      ((hφone.differentiable (by norm_num)) (T y)) hTd
  rw [show (fun z ↦ fderiv ℝ (φ ∘ T) z v) =
      (fun z ↦ (fderiv ℝ φ (T z)) (fderiv ℝ T z v)) by
        funext z
        rw [hcomp z]
        rfl]
  rw [fderiv_clm_apply hc hu, houter]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-- After a continuous linear map annihilating the first derivative of the outer map, the
second derivative of a composition retains only the outer Hessian term. -/
theorem map_fderiv_comp_second_apply {φ : V → W} {T : U → V}
    (hφ : ContDiff ℝ 2 φ) (hT : ContDiff ℝ 2 T) (N : W →L[ℝ] Z)
    (y v w : U) (hN : N.comp (fderiv ℝ φ (T y)) = 0) :
    N (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ T) z v) y w) =
      N (fderiv ℝ (fderiv ℝ φ) (T y)
        (fderiv ℝ T y w) (fderiv ℝ T y v)) := by
  rw [fderiv_comp_second_apply hφ hT]
  rw [map_add, show N (fderiv ℝ φ (T y)
      (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w)) = 0 by
    exact congrArg (fun L : V →L[ℝ] Z ↦
      L (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w)) hN]
  exact zero_add _

/-- A second-order factorization identity can be differentiated after normal projection without
retaining the acceleration of the parameter map.  This is the exact chart-level mechanism used
for the second fundamental form of a reparametrized immersion. -/
theorem map_outer_second_eq_composite_second_of_eq
    {φ : V → W} {T : U → V} {ψ : U → W}
    (hφ : ContDiff ℝ 2 φ) (hT : ContDiff ℝ 2 T)
    (hEq : φ ∘ T = ψ) (N : W →L[ℝ] Z)
    (y v w : U) (hN : N.comp (fderiv ℝ φ (T y)) = 0) :
    N (fderiv ℝ (fderiv ℝ φ) (T y)
        (fderiv ℝ T y w) (fderiv ℝ T y v)) =
      N (fderiv ℝ (fun z ↦ fderiv ℝ ψ z v) y w) := by
  rw [← hEq]
  exact (map_fderiv_comp_second_apply hφ hT N y v w hN).symm

/-- The slice convention used by the chain rule agrees with Mathlib's order-two iterated
Fréchet derivative, with the differentiating direction first. -/
theorem fderiv_slice_eq_iteratedFDeriv_two {ψ : U → W}
    (hψ : ContDiff ℝ 2 ψ) (x v w : U) :
    fderiv ℝ (fun z ↦ fderiv ℝ ψ z v) x w =
      iteratedFDeriv ℝ 2 ψ x ![w, v] := by
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [fderiv_clm_apply hD (differentiableAt_const (c := v))]
  have hc : fderiv ℝ (fun _ : U => v) x = 0 := by
    exact (hasFDerivAt_const (x := x) (c := v)).fderiv
  rw [hc, iteratedFDeriv_succ_apply_right]
  simp only [iteratedFDeriv_one_apply, zero_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply,
    map_zero, zero_add]
  change ((fderiv ℝ (fderiv ℝ ψ) x) w) v =
    ((fderiv ℝ (fderiv ℝ ψ) x) w) v
  rfl

/-- Pointwise version of the second-order chain rule.  `ContDiffAt` is enough: the first-order
chain identity is established on an actual neighbourhood before differentiating it. -/
theorem fderiv_comp_second_apply_at {φ : V → W} {T : U → V}
    (hφ : ContDiffAt ℝ 2 φ (T y)) (hT : ContDiffAt ℝ 2 T y) (v w : U) :
    fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ T) z v) y w =
      fderiv ℝ φ (T y) (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w) +
        fderiv ℝ (fderiv ℝ φ) (T y) (fderiv ℝ T y w) (fderiv ℝ T y v) := by
  have hTd : DifferentiableAt ℝ T y := hT.differentiableAt (by norm_num)
  have hφev : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 φ (T z) :=
    hT.continuousAt (hφ.eventually (by norm_num))
  have hTev : ∀ᶠ z in nhds y, ContDiffAt ℝ 2 T z :=
    hT.eventually (by norm_num)
  have hcomp : (fun z ↦ fderiv ℝ (φ ∘ T) z v) =ᶠ[nhds y]
      (fun z ↦ (fderiv ℝ φ (T z)) (fderiv ℝ T z v)) := by
    filter_upwards [hφev, hTev] with z hφz hTz
    rw [fderiv_comp (f := T) (x := z) (g := φ)
      (hφz.differentiableAt (by norm_num))
      (hTz.differentiableAt (by norm_num))]
    rfl
  have hφone : ContDiffAt ℝ 1 (fderiv ℝ φ) (T y) :=
    hφ.fderiv_right (m := 1) (by norm_num)
  have hTone : ContDiffAt ℝ 1 (fderiv ℝ T) y :=
    hT.fderiv_right (m := 1) (by norm_num)
  have hc : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ (T z)) y :=
    (hφone.differentiableAt (by norm_num)).comp y hTd
  have hu : DifferentiableAt ℝ (fun z ↦ fderiv ℝ T z v) y :=
    (hTone.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have houter : fderiv ℝ (fun z ↦ fderiv ℝ φ (T z)) y =
      (fderiv ℝ (fderiv ℝ φ) (T y)).comp (fderiv ℝ T y) := by
    exact fderiv_comp (f := T) (x := y) (g := fderiv ℝ φ)
      (hφone.differentiableAt (by norm_num)) hTd
  rw [hcomp.fderiv_eq]
  rw [fderiv_clm_apply hc hu, houter]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

/-- Local factorization form of the projected second-chain theorem.  Equality of germs, rather
than a global equation between extended charts, is the natural manifold input. -/
theorem map_outer_second_eq_composite_second_of_eventuallyEq
    {φ : V → W} {T : U → V} {ψ : U → W}
    (hφ : ContDiffAt ℝ 2 φ (T y)) (hT : ContDiffAt ℝ 2 T y)
    (hEq : φ ∘ T =ᶠ[nhds y] ψ) (N : W →L[ℝ] Z)
    (v w : U) (hN : N.comp (fderiv ℝ φ (T y)) = 0) :
    N (fderiv ℝ (fderiv ℝ φ) (T y)
        (fderiv ℝ T y w) (fderiv ℝ T y v)) =
      N (fderiv ℝ (fun z ↦ fderiv ℝ ψ z v) y w) := by
  have hslices :
      (fun z ↦ fderiv ℝ (φ ∘ T) z v) =ᶠ[nhds y]
        (fun z ↦ fderiv ℝ ψ z v) := by
    filter_upwards [hEq.fderiv (𝕜 := ℝ)] with z hD
    exact congrArg (fun L : U →L[ℝ] W ↦ L v) hD
  rw [← hslices.fderiv_eq]
  rw [fderiv_comp_second_apply_at hφ hT]
  rw [map_add, show N (fderiv ℝ φ (T y)
      (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w)) = 0 by
    exact congrArg (fun L : V →L[ℝ] Z ↦
      L (fderiv ℝ (fun z ↦ fderiv ℝ T z v) y w)) hN]
  exact (zero_add _).symm

end SteklovLean.NormalSecondChain

section AxiomCheck

/-- info: 'SteklovLean.NormalSecondChain.map_outer_second_eq_composite_second_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalSecondChain.map_outer_second_eq_composite_second_of_eq

/-- info: 'SteklovLean.NormalSecondChain.fderiv_slice_eq_iteratedFDeriv_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalSecondChain.fderiv_slice_eq_iteratedFDeriv_two

/-- info: 'SteklovLean.NormalSecondChain.fderiv_comp_second_apply_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalSecondChain.fderiv_comp_second_apply_at

/-- info: 'SteklovLean.NormalSecondChain.map_outer_second_eq_composite_second_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.NormalSecondChain.map_outer_second_eq_composite_second_of_eventuallyEq

end AxiomCheck
