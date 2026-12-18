module

public import SteklovLean.ImmersionChartFluxCalculus
public import SteklovLean.ChartBridge
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryFluxDifferenceBound
open ImmersionCoordinates ImmersionChartFlux ImmersionChartConormal
open ImmersionFluxDerivatives ImmersionChartFluxCalculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- Actual coefficients are C1 on the full target, including its boundary. -/
theorem regular (i j : Fin 2) :
    ContDiffOn ℝ 1 ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm) (extChartAt I c).target := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  intro y hy
  have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hy
  exact ((contMDiffAt_fluxCoeff F b c _ hp i j).comp_contMDiffWithinAt y
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) c y hy)).contDiffWithinAt

/-- Bound the actual full-target within derivative on a compact touching boundary. -/
theorem derivative_bound {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖fderivWithin ℝ ((fluxCoeff F b c i j) ∘ (extChartAt I c).symm)
        (extChartAt I c).target x‖ ≤ C := by
  have hd := (regular F b c i j).continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target c) le_rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hd.mono hKT)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- Mean value control uses the full-target derivative restricted to the convex compact. -/
theorem on_convex_compact {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fluxCoeff F b c i j ((extChartAt I c).symm y) -
        fluxCoeff F b c i j ((extChartAt I c).symm x)‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C, hC, hd⟩ := derivative_bound F b c hK hKT i j
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz ↦ ((regular F b c i j).differentiableOn one_ne_zero z (hKT hz)).hasFDerivWithinAt.mono hKT)
    hd hx hy

/-- Difference quotients of the original coefficients are bounded independently
of the nonzero step whenever both endpoints lie in the same convex compact. -/
theorem difference_quotient {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target) (i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x v : E) (h : ℝ), h ≠ 0 → x ∈ K → x + h • v ∈ K →
      ‖(fluxCoeff F b c i j ((extChartAt I c).symm (x + h • v)) -
        fluxCoeff F b c i j ((extChartAt I c).symm x)) / h‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := on_convex_compact F b c hK hconv hKT i j
  refine ⟨C, hC, ?_⟩
  intro x v h hh hx hy
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hh)).mpr
  simpa only [add_sub_cancel_left, norm_smul, mul_assoc, mul_comm, mul_left_comm] using hb x hx (x + h • v) hy

end SteklovLean.BoundaryFluxDifferenceBound

/-- info: 'SteklovLean.BoundaryFluxDifferenceBound.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxDifferenceBound.regular

/-- info: 'SteklovLean.BoundaryFluxDifferenceBound.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxDifferenceBound.derivative_bound

/-- info: 'SteklovLean.BoundaryFluxDifferenceBound.on_convex_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxDifferenceBound.on_convex_compact

/-- info: 'SteklovLean.BoundaryFluxDifferenceBound.difference_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryFluxDifferenceBound.difference_quotient
