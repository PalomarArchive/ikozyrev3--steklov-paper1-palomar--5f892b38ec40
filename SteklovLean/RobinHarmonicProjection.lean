module

public import SteklovLean.DirichletToRobinEnergy
public import SteklovLean.RobinBoundaryResponse

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinHarmonicProjection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

variable (hν : ∀ᵐ p ∂ν, p ∈ (I).boundary M)
include hν
open DirichletToRobinEnergy

/-- The original zero-boundary correction, read by the adjoint of its actual inclusion. -/
def correction : RobinEnergyCompletion.Space I μ ν →L[ℝ] DirichletEnergyCompletion.Space I μ :=
  (inclusion I μ ν hν).adjoint

/-- Removing that correction preserves the physical boundary value. -/
def harmonic : RobinEnergyCompletion.Space I μ ν →L[ℝ] RobinEnergyCompletion.Space I μ ν :=
  ContinuousLinearMap.id ℝ _ - (inclusion I μ ν hν).comp (correction I μ ν hν)

theorem harmonic_apply (w : RobinEnergyCompletion.Space I μ ν) :
    harmonic I μ ν hν w = w - inclusion I μ ν hν (correction I μ ν hν w) := rfl

theorem correction_inclusion (z : DirichletEnergyCompletion.Space I μ) :
    correction I μ ν hν (inclusion I μ ν hν z) = z := adjoint_inclusion I μ ν hν z

theorem correction_harmonic (w : RobinEnergyCompletion.Space I μ ν) :
    correction I μ ν hν (harmonic I μ ν hν w) = 0 := by
  rw [harmonic_apply, map_sub, correction_inclusion, sub_self]

theorem boundary_harmonic (w : RobinEnergyCompletion.Space I μ ν) :
    RobinEnergyCompletion.boundary I μ ν (harmonic I μ ν hν w) =
      RobinEnergyCompletion.boundary I μ ν w := by
  rw [harmonic_apply, map_sub, boundary_inclusion, sub_zero]

/-- Orthogonality is against the very same completed zero-boundary tests. -/
theorem inner_harmonic_inclusion (w : RobinEnergyCompletion.Space I μ ν)
    (z : DirichletEnergyCompletion.Space I μ) :
    inner ℝ (harmonic I μ ν hν w) (inclusion I μ ν hν z) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ (correction I μ ν hν (harmonic I μ ν hν w)) z = 0
  rw [correction_harmonic, inner_zero_left]

/-- Exact energy splitting in the physical Robin norm. -/
theorem energy_decomposition (w : RobinEnergyCompletion.Space I μ ν) :
    ‖w‖^2 = ‖harmonic I μ ν hν w‖^2 + ‖correction I μ ν hν w‖^2 := by
  have he : harmonic I μ ν hν w + inclusion I μ ν hν (correction I μ ν hν w) = w := by
    rw [harmonic_apply, sub_add_cancel]
  have h := norm_add_sq_real (harmonic I μ ν hν w)
    (inclusion I μ ν hν (correction I μ ν hν w))
  rw [he, inner_harmonic_inclusion, norm_inclusion I μ ν hν] at h
  simpa only [mul_zero, add_zero] using h

theorem norm_harmonic_le (w : RobinEnergyCompletion.Space I μ ν) :
    ‖harmonic I μ ν hν w‖ ≤ ‖w‖ := by
  have h := energy_decomposition I μ ν hν w
  nlinarith [sq_nonneg ‖correction I μ ν hν w‖, norm_nonneg w,
    norm_nonneg (harmonic I μ ν hν w)]

theorem harmonic_idempotent (w : RobinEnergyCompletion.Space I μ ν) :
    harmonic I μ ν hν (harmonic I μ ν hν w) = harmonic I μ ν hν w := by
  rw [harmonic_apply, correction_harmonic, map_zero, sub_zero]

/-- Minimal energy is asserted on the coset by the INCLUDED old Dirichlet
space. Equality of that image with the full Robin trace kernel is not assumed. -/
theorem minimal (w : RobinEnergyCompletion.Space I μ ν)
    (z : DirichletEnergyCompletion.Space I μ) :
    ‖harmonic I μ ν hν w‖ ≤ ‖w + inclusion I μ ν hν z‖ := by
  have hz : harmonic I μ ν hν (inclusion I μ ν hν z) = 0 := by
    rw [harmonic_apply, correction_inclusion, sub_self]
  have h := norm_harmonic_le I μ ν hν (w + inclusion I μ ν hν z)
  rwa [map_add, hz, add_zero] at h

/-- The previously constructed Robin solution is orthogonal to every old
Dirichlet energy vector, since its load depends only on the physical trace. -/
theorem correction_solution (ρ : Lp ℝ 2 ν) :
    correction I μ ν hν (RobinBoundaryResponse.solution I μ ν ρ) = 0 := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_zero_left]
  change inner ℝ ((inclusion I μ ν hν).adjoint (RobinBoundaryResponse.solution I μ ν ρ)) z = 0
  rw [ContinuousLinearMap.adjoint_inner_left, RobinBoundaryResponse.inner_solution,
    boundary_inclusion, inner_zero_right]

theorem harmonic_solution (ρ : Lp ℝ 2 ν) :
    harmonic I μ ν hν (RobinBoundaryResponse.solution I μ ν ρ) =
      RobinBoundaryResponse.solution I μ ν ρ := by
  rw [harmonic_apply, correction_solution, map_zero, sub_zero]

end SteklovLean.RobinHarmonicProjection

/-- info: 'SteklovLean.RobinHarmonicProjection.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.correction

/-- info: 'SteklovLean.RobinHarmonicProjection.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.harmonic

/-- info: 'SteklovLean.RobinHarmonicProjection.harmonic_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.harmonic_apply

/-- info: 'SteklovLean.RobinHarmonicProjection.correction_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.correction_inclusion

/-- info: 'SteklovLean.RobinHarmonicProjection.correction_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.correction_harmonic

/-- info: 'SteklovLean.RobinHarmonicProjection.boundary_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.boundary_harmonic

/-- info: 'SteklovLean.RobinHarmonicProjection.inner_harmonic_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.inner_harmonic_inclusion

/-- info: 'SteklovLean.RobinHarmonicProjection.energy_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.energy_decomposition

/-- info: 'SteklovLean.RobinHarmonicProjection.norm_harmonic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.norm_harmonic_le

/-- info: 'SteklovLean.RobinHarmonicProjection.harmonic_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.harmonic_idempotent

/-- info: 'SteklovLean.RobinHarmonicProjection.minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.minimal

/-- info: 'SteklovLean.RobinHarmonicProjection.correction_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.correction_solution

/-- info: 'SteklovLean.RobinHarmonicProjection.harmonic_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinHarmonicProjection.harmonic_solution
