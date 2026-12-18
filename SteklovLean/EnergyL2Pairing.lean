module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
open MeasureTheory
namespace SteklovLean.EnergyL2Pairing
variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pairing with an actual L2 load after a continuous local reading. -/
def load (μ : Measure X) (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) : V →L[ℝ] ℝ :=
  (innerSL ℝ (hρ.toLp ρ)).comp T

theorem load_eq_integral (μ : Measure X) (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) (v : V) :
    load μ T ρ hρ v = ∫ x, ρ x * (T v : X → ℝ) x ∂μ := by
  change inner ℝ (hρ.toLp ρ) (T v) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hρ.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

/-- The load is the integral against any scalar representative of the reading. -/
theorem load_eq_representative (μ : Measure X) (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) (v : V) (f : X → ℝ)
    (hf : f =ᵐ[μ] (T v : X → ℝ)) :
    load μ T ρ hρ v = ∫ x, ρ x * f x ∂μ := by
  rw [load_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

variable [CompleteSpace V]

/-- The canonical continuous linear energy solution operator for actual `L²` loads.
It is the adjoint of the local scalar reading: `u = T*ρ` is characterized by
`⟪u,v⟫ = ⟪ρ,Tv⟫`. -/
def solution (T : V →L[ℝ] Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] V :=
  T.adjoint

/-- The canonical energy solution is bounded by the norm of the fixed local
reading operator times the physical `L²` norm of the load. -/
theorem norm_solution_le (T : V →L[ℝ] Lp ℝ 2 μ) (ρ : Lp ℝ 2 μ) :
    ‖solution T ρ‖ ≤ ‖T‖ * ‖ρ‖ := by
  calc
    ‖solution T ρ‖ ≤ ‖solution T‖ * ‖ρ‖ := (solution T).le_opNorm ρ
    _ = ‖T‖ * ‖ρ‖ := by
      rw [solution, ContinuousLinearMap.adjoint.norm_map]

@[simp] theorem inner_solution (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : Lp ℝ 2 μ) (v : V) :
    inner ℝ (solution T ρ) v = inner ℝ ρ (T v) :=
  T.adjoint_inner_left v ρ

/-- Pointwise representative form of the defining Poisson pairing. -/
theorem inner_solution_toLp (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) (v : V) :
    inner ℝ (solution T (hρ.toLp ρ)) v =
      ∫ x, ρ x * (T v : X → ℝ) x ∂μ := by
  rw [inner_solution, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hρ.coeFn_toLp] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]
  ring

/-- The adjoint solution is the unique energy vector with the prescribed `L²` pairing. -/
theorem solution_toLp_unique (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) (u : V)
    (hu : ∀ v : V, inner ℝ u v = ∫ x, ρ x * (T v : X → ℝ) x ∂μ) :
    u = solution T (hρ.toLp ρ) := by
  apply (InnerProductSpace.toDual ℝ V).injective
  ext v
  exact (hu v).trans (inner_solution_toLp T ρ hρ v).symm

/-- Riesz gives a unique energy vector with the actual local load pairing.
This Hilbert-space conclusion does not assert a differential equation. -/
theorem exists_unique (μ : Measure X) (T : V →L[ℝ] Lp ℝ 2 μ)
    (ρ : X → ℝ) (hρ : MemLp ρ 2 μ) :
    ∃! u : V, ∀ v : V, inner ℝ u v = ∫ x, ρ x * (T v : X → ℝ) x ∂μ := by
  refine ⟨solution T (hρ.toLp ρ), inner_solution_toLp T ρ hρ, ?_⟩
  intro u hu
  exact solution_toLp_unique T ρ hρ u hu

end SteklovLean.EnergyL2Pairing

/-- info: 'SteklovLean.EnergyL2Pairing.load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.load

/-- info: 'SteklovLean.EnergyL2Pairing.load_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.load_eq_integral

/-- info: 'SteklovLean.EnergyL2Pairing.load_eq_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.load_eq_representative

/-- info: 'SteklovLean.EnergyL2Pairing.exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.exists_unique

/-- info: 'SteklovLean.EnergyL2Pairing.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.solution

/-- info: 'SteklovLean.EnergyL2Pairing.norm_solution_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.norm_solution_le

/-- info: 'SteklovLean.EnergyL2Pairing.solution_toLp_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyL2Pairing.solution_toLp_unique
