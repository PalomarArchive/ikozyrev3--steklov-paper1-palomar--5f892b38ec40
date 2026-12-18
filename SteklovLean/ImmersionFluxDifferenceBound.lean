module

public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.ChartBridge
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.ImmersionFluxDifferenceBound
open ImmersionCoordinates ImmersionChartFlux ImmersionChartConormal
open ImmersionFluxDerivatives ImmersionChartFluxCalculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- The actual first coordinate derivative of each original flux coefficient
is bounded on a compact interior chart piece. -/
theorem derivative_bound {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖fderiv ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) x‖ ≤ C := by
  have hc := contDiffOn_fluxCoeff F b c i j
  have hd := hc.continuousOn_fderiv_of_isOpen (ChartBridge.isOpen_chartU' I c) (by norm_num)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hd.mono hKU)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- The coefficients in the actual weak equation are uniformly Lipschitz
on each convex compact interior chart piece. -/
theorem on_convex_compact {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fluxCoeff F b c i j ((extChartAt I c).symm y) -
        fluxCoeff F b c i j ((extChartAt I c).symm x)‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC, hd⟩ := derivative_bound F b c hK hKU i j
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  apply Convex.norm_image_sub_le_of_norm_fderiv_le _ hd hconv hx hy
  intro z hz
  exact ((contDiffOn_fluxCoeff F b c i j).contDiffAt
    ((ChartBridge.isOpen_chartU' I c).mem_nhds (hKU hz))).differentiableAt (by norm_num)

/-- Difference quotients of the original coefficients are bounded independently
of the nonzero step whenever both endpoints lie in the same convex compact. -/
theorem difference_quotient {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x v : E) (h : ℝ), h ≠ 0 → x ∈ K → x + h • v ∈ K →
      ‖(fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v)) -
        fluxCoeff F b c i j ((extChartAt I c).symm x)) / h‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := on_convex_compact F b c hK hconv hKU i j
  refine ⟨C, hC, ?_⟩
  intro x v h hh hx hy
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hh)).mpr
  simpa only [add_sub_cancel_left, norm_smul, mul_assoc, mul_comm, mul_left_comm] using hb x hx (x + h • v) hy

end SteklovLean.ImmersionFluxDifferenceBound

/-- info: 'SteklovLean.ImmersionFluxDifferenceBound.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDifferenceBound.derivative_bound

/-- info: 'SteklovLean.ImmersionFluxDifferenceBound.on_convex_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDifferenceBound.on_convex_compact

/-- info: 'SteklovLean.ImmersionFluxDifferenceBound.difference_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxDifferenceBound.difference_quotient
