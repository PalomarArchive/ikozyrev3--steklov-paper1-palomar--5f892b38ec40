module

public import SteklovLean.ConformalBoundaryParameterImmersion
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Smooth inverses of the recovered original boundary parameter

The nonzero physical tangent, rather than an assumed invertible coordinate
change, supplies the inverse function theorem input.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Bundle Manifold Set Filter
open scoped Topology ContDiff
namespace SteklovLean.ConformalBoundaryParameterInverse
open ConformalBoundaryReparameterization ConformalBoundaryParameterImmersion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

/-- The actual chart parameter along a smooth regular physical boundary curve
has a genuine smooth local inverse, on open source and target neighborhoods. -/
theorem exists_parameter_inverse (z : E) (c : M) (hz : z ∈ frontier (range I))
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    (hv : ∀ t, mfderiv 𝓘(ℝ,ℝ) I (fun u => (γ u).val) t 1 ≠ 0)
    {s : ℝ} (hs : (γ s).val ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    ∃ A : OpenPartialHomeomorph ℝ ℝ,
      s ∈ A.source ∧
      (∀ t ∈ A.source, (γ t).val ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      (∀ t, A t = parameter e z c (γ t).val) ∧
      ContDiffOn ℝ ∞ A A.source ∧ ContDiffOn ℝ ∞ A.symm A.target := by
  let τ : ℝ → ℝ := fun t => parameter e z c (γ t).val
  let U : Set ℝ := (fun t => (γ t).val) ⁻¹' (chartAt (EuclideanHalfSpace 2) c).source
  have hU : IsOpen U := (chartAt (EuclideanHalfSpace 2) c).open_source.preimage hγ.continuous
  have hc (t : ℝ) (ht : t ∈ U) : ContDiffAt ℝ ∞ τ t := by
    have hcoord := ConformalSmoothCurveCollar.parameter_contMDiffAt e z c (γ t).val ht
    have hh := hcoord.comp t (hγ t)
    exact hh.contDiffAt
  have hn (t : ℝ) (ht : t ∈ U) : deriv τ t ≠ 0 :=
    deriv_parameter_ne_zero e z c hz γ hγ ht (hv t)
  have hd := ((hc s hs).differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (hn s hs)
  let A₀ := (hc s hs).toOpenPartialHomeomorph τ hd (by simp)
  let A := A₀.restrOpen U hU
  have he : (A : ℝ → ℝ) = τ := rfl
  refine ⟨A, ⟨(hc s hs).mem_toOpenPartialHomeomorph_source hd (by simp), hs⟩,
    (fun t ht => ht.2), (fun t => congrFun he t), ?_, ?_⟩
  · rw [he]
    exact fun t ht => (hc t ht.2).contDiffWithinAt
  · intro y hy
    have hx := (A.map_target hy).2
    have hsm := hc (A.symm y) hx
    have hd' := (hsm.differentiableAt (by simp)).hasDerivAt
    have hn' := hn (A.symm y) hx
    rw [← he] at hsm hd' hn'
    exact (A.contDiffAt_symm_deriv hn' hy hd' hsm).contDiffWithinAt
end SteklovLean.ConformalBoundaryParameterInverse

/-- info: 'SteklovLean.ConformalBoundaryParameterInverse.exists_parameter_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryParameterInverse.exists_parameter_inverse
