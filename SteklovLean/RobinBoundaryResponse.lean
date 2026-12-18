module

public import SteklovLean.RobinEnergyBoundaryLoad
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinBoundaryResponse
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Riesz solution map for physical boundary L2 loads is the adjoint of
the actual Robin completion trace. It uses the existing energy space. -/
def solution : Lp ℝ 2 ν →L[ℝ] RobinEnergyCompletion.Space I μ ν :=
  (RobinEnergyCompletion.boundary I μ ν).adjoint

/-- The boundary value of the finite-energy weak Robin solution.
This auxiliary operator is not the coordinate-normalized Steklov operator. -/
def response : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (RobinEnergyCompletion.boundary I μ ν).comp (solution I μ ν)

/-- Exact Riesz pairing on the SAME energy completion. -/
theorem inner_solution (ρ : Lp ℝ 2 ν) (w : RobinEnergyCompletion.Space I μ ν) :
    inner ℝ (solution I μ ν ρ) w = inner ℝ ρ (RobinEnergyCompletion.boundary I μ ν w) :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The bounded solution operator has precisely the previously constructed
physical load integral, for every a.e. representative of the L2 load. -/
theorem load_eq (ρ : M → ℝ) (hρ : MemLp ρ 2 ν) (w : RobinEnergyCompletion.Space I μ ν) :
    inner ℝ (solution I μ ν (hρ.toLp ρ)) w =
      ∫ x, ρ x * (RobinEnergyCompletion.boundary I μ ν w : M → ℝ) x ∂ν := by
  rw [inner_solution]
  exact EnergyL2Pairing.load_eq_integral ν (RobinEnergyCompletion.boundary I μ ν) ρ hρ w

/-- A Riesz vector characterized by its physical integral is exactly this
bounded operator's value, not a different selected solution. -/
theorem solution_unique (ρ : M → ℝ) (hρ : MemLp ρ 2 ν)
    (w : RobinEnergyCompletion.Space I μ ν)
    (hw : ∀ v, inner ℝ w v = ∫ x, ρ x * (RobinEnergyCompletion.boundary I μ ν v : M → ℝ) x ∂ν) :
    w = solution I μ ν (hρ.toLp ρ) := by
  apply ext_inner_right ℝ
  exact fun v ↦ (hw v).trans (load_eq I μ ν ρ hρ v).symm

/-- A Robin vector whose pairing with every dense smooth test is represented
by an `L²` load is the canonical solution of that load.  Consequently its
boundary is exactly the response.  This is the test-core form used after a
geometric Green identity has produced the load. -/
theorem response_eq_boundary_of_test_pairing
    (ρ : Lp ℝ 2 ν) (w : RobinEnergyCompletion.Space I μ ν)
    (hw : ∀ v : RobinEnergySeminorm.Test I μ ν,
      inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) =
        inner ℝ ρ (RobinEnergyCompletion.boundary I μ ν
          (v : RobinEnergyCompletion.Space I μ ν))) :
    response I μ ν ρ = RobinEnergyCompletion.boundary I μ ν w := by
  have heq : w = solution I μ ν ρ := by
    apply (RobinEnergyCompletion.dense_tests I μ ν).eq_of_inner_left ℝ
    intro v
    exact (hw v).trans (inner_solution I μ ν ρ v).symm
  rw [response, ContinuousLinearMap.comp_apply, ← heq]

/-- In particular, a physical conormal `n` turns a harmonic vector `w` into
the Robin load `n + trace(w)`.  Once the Green pairing is known on smooth
tests, the Robin response returns precisely the prescribed trace. -/
theorem response_add_conormal_eq_boundary
    (n : Lp ℝ 2 ν) (w : RobinEnergyCompletion.Space I μ ν)
    (hw : ∀ v : RobinEnergySeminorm.Test I μ ν,
      inner ℝ w (v : RobinEnergyCompletion.Space I μ ν) =
        inner ℝ n (RobinEnergyCompletion.boundary I μ ν
          (v : RobinEnergyCompletion.Space I μ ν)) +
        inner ℝ (RobinEnergyCompletion.boundary I μ ν w)
          (RobinEnergyCompletion.boundary I μ ν
            (v : RobinEnergyCompletion.Space I μ ν))) :
    response I μ ν (n + RobinEnergyCompletion.boundary I μ ν w) =
      RobinEnergyCompletion.boundary I μ ν w := by
  apply response_eq_boundary_of_test_pairing I μ ν _ w
  intro v
  rw [inner_add_left]
  exact hw v

/-- The norm of the actual load-to-energy map is at most one. -/
theorem norm_solution_le : ‖solution I μ ν‖ ≤ 1 := by
  rw [solution, ContinuousLinearMap.adjoint.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  simpa only [one_mul] using RobinEnergyCompletion.norm_boundary_le I μ ν w

/-- Boundary pairings of the response are the energy pairings of the solutions. -/
theorem inner_response (ρ σ : Lp ℝ 2 ν) :
    inner ℝ (response I μ ν ρ) σ = inner ℝ (solution I μ ν ρ) (solution I μ ν σ) :=
  (ContinuousLinearMap.adjoint_inner_right (RobinEnergyCompletion.boundary I μ ν)
    (solution I μ ν ρ) σ).symm

/-- The positive response has the exact physical solution energy as its diagonal. -/
theorem energy (ρ : Lp ℝ 2 ν) :
    inner ℝ (response I μ ν ρ) ρ = ‖solution I μ ν ρ‖^2 := by
  rw [inner_response, real_inner_self_eq_norm_sq]

theorem nonnegative (ρ : Lp ℝ 2 ν) : 0 ≤ inner ℝ (response I μ ν ρ) ρ := by
  rw [energy]
  positivity

/-- The Robin response is strong enough to make the reconstructed
Dirichlet-to-Neumann form nonnegative.  This is the elementary factorization
argument `K = B B*`: the first term is `‖B*ρ‖²`, whereas the second is
`‖B B*ρ‖² ≤ ‖B*ρ‖²` because the completion trace `B` is a contraction. -/
theorem sub_response_inner_response_nonnegative (ρ : Lp ℝ 2 ν) :
    0 ≤ inner ℝ (ρ - response I μ ν ρ) (response I μ ν ρ) := by
  have hnorm : ‖response I μ ν ρ‖ ≤ ‖solution I μ ν ρ‖ := by
    exact RobinEnergyCompletion.norm_boundary_le I μ ν (solution I μ ν ρ)
  rw [inner_sub_left,
    show inner ℝ ρ (response I μ ν ρ) = ‖solution I μ ν ρ‖ ^ 2 by
      rw [real_inner_comm]
      exact energy I μ ν ρ,
    real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (response I μ ν ρ), norm_nonneg (solution I μ ν ρ)]

/-- Self-adjointness here belongs to the bounded Robin boundary response,
not to the still separately normalized unbounded operator of the article. -/
theorem isSelfAdjoint_response : IsSelfAdjoint (response I μ ν) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [response, solution, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem norm_response_le : ‖response I μ ν‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ρ
  change ‖RobinEnergyCompletion.boundary I μ ν (solution I μ ν ρ)‖ ≤ 1 * ‖ρ‖
  exact (RobinEnergyCompletion.norm_boundary_le I μ ν _).trans
    (((solution I μ ν).le_opNorm ρ).trans
      (mul_le_mul_of_nonneg_right (norm_solution_le I μ ν) (norm_nonneg _)))

/-- Compactness follows from the actual compact trace on this same source. -/
theorem isCompact_response (h : IsCompactOperator (RobinEnergyCompletion.boundary I μ ν)) :
    IsCompactOperator (response I μ ν) := h.comp_clm (solution I μ ν)

end SteklovLean.RobinBoundaryResponse

/-- info: 'SteklovLean.RobinBoundaryResponse.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.solution

/-- info: 'SteklovLean.RobinBoundaryResponse.response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.response

/-- info: 'SteklovLean.RobinBoundaryResponse.inner_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.inner_solution

/-- info: 'SteklovLean.RobinBoundaryResponse.load_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.load_eq

/-- info: 'SteklovLean.RobinBoundaryResponse.solution_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.solution_unique

/-- info: 'SteklovLean.RobinBoundaryResponse.response_eq_boundary_of_test_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.response_eq_boundary_of_test_pairing

/-- info: 'SteklovLean.RobinBoundaryResponse.response_add_conormal_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.response_add_conormal_eq_boundary

/-- info: 'SteklovLean.RobinBoundaryResponse.norm_solution_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.norm_solution_le

/-- info: 'SteklovLean.RobinBoundaryResponse.inner_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.inner_response

/-- info: 'SteklovLean.RobinBoundaryResponse.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.energy

/-- info: 'SteklovLean.RobinBoundaryResponse.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.nonnegative

/-- info: 'SteklovLean.RobinBoundaryResponse.sub_response_inner_response_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.sub_response_inner_response_nonnegative

/-- info: 'SteklovLean.RobinBoundaryResponse.isSelfAdjoint_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.isSelfAdjoint_response

/-- info: 'SteklovLean.RobinBoundaryResponse.norm_response_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.norm_response_le

/-- info: 'SteklovLean.RobinBoundaryResponse.isCompact_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinBoundaryResponse.isCompact_response
