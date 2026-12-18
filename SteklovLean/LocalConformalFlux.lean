module

public import SteklovLean.ConformalFluxAlgebra
public import SteklovLean.LocalWeakChainRule

@[expose] public section

/-! # The actual transported flux equals the scalar weak derivative pair

The inverse differential identity follows from the local inverse map itself.
The normalized matrix identity then identifies the original transported vector
density with the already defined inverseFirst readings, on the true target.
-/

noncomputable section
open Set Filter Module
open scoped Topology BigOperators Matrix
namespace SteklovLean.LocalConformalFlux
open LocalHaarJacobian LocalWeakDivergenceTransport LocalWeakChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)
  (e : OpenPartialHomeomorph E (ℝ × ℝ))

/-- The target vector density is the pair of actual inverse covector readings,
with the original basis comparison and Jacobian normalization. -/
theorem transportFlux_eq_inverseFirst
    (he : DifferentiableOn ℝ e e.source) (hi : DifferentiableOn ℝ e.symm e.target)
    (V : E → E) (q : Fin 2 → E → ℝ) {y : ℝ × ℝ} (hy : y ∈ e.target)
    (J A : Matrix (Fin 2) (Fin 2) ℝ)
    (hcols : ∀ i, fderiv ℝ e (e.symm y) (b i) = (J 0 i, J 1 i))
    (hj : 0 < jacobian (BasisPairJacobian.toPair b) e (e.symm y))
    (hn : (jacobian (BasisPairJacobian.toPair b) e (e.symm y))⁻¹ •
      (J * A * J.transpose) = 1)
    (hV : V (e.symm y) = ∑ i, (∑ j, A i j * q j (e.symm y)) • b i) :
    transportFlux (BasisPairJacobian.toPair b) e V y =
      (inverseFirst b e q (1, 0) y, inverseFirst b e q (0, 1) y) := by
  have hx := e.map_target hy
  have hcomp := ((hi (e (e.symm y)) (e.map_source hx)).differentiableAt
    (e.open_target.mem_nhds (e.map_source hx))).hasFDerivAt.comp (e.symm y)
      ((he (e.symm y) hx).differentiableAt (e.open_source.mem_nhds hx)).hasFDerivAt
  rw [e.right_inv hy] at hcomp
  have hloc : (id : E → E) =ᶠ[𝓝 (e.symm y)] e.symm ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with x hx'
    exact (e.left_inv hx').symm
  have hleft := (hcomp.congr_of_eventuallyEq hloc).fderiv
  rw [fderiv_id] at hleft
  have hKD (x : E) : fderiv ℝ e.symm y (fderiv ℝ e (e.symm y) x) = x :=
    (congrArg (fun D : E →L[ℝ] E ↦ D x) hleft).symm
  simp only [transportFlux, abs_of_pos hj, hV, inverseFirst]
  exact ConformalFluxAlgebra.flux_eq_inverse_covector b
    (fderiv ℝ e (e.symm y)) (fderiv ℝ e.symm y) J A _ hKD hcols hn
    (fun i ↦ q i (e.symm y))

end SteklovLean.LocalConformalFlux

/-- info: 'SteklovLean.LocalConformalFlux.transportFlux_eq_inverseFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalConformalFlux.transportFlux_eq_inverseFirst
