module

public import SteklovLean.ConnectionCompatibleWeakW22
public import SteklovLean.RiemannianFluxRegularity

@[expose] public section

/-!
# Coordinate Levi--Civita coefficients of an intrinsic metric

This file defines the Christoffel field directly from the chart Gram matrix of
the installed intrinsic Riemannian metric.  It uses the ordinary coordinate
Koszul formula and therefore has no immersion parameter.

The first layer records the formula and its lower-index symmetry.  Regularity,
the coordinate Hessian identity, and comparison with the older
immersion-induced coefficients are subsequent obligations.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianMetricChristoffel

open RiemannianChartArea RiemannianChartFlux

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Coordinate derivative `∂_direction g_{ij}` of the chart Gram matrix.
The within derivative is taken on the genuine extended-chart target, so the
definition also applies at a physical boundary point. -/
def metricDerivative (centre p : M) (direction i j : Fin 2) : ℝ :=
  fderivWithin ℝ
      (fun z ↦ chartGram I b centre ((extChartAt I centre).symm z) i j)
      (extChartAt I centre).target (extChartAt I centre p) (b direction)

/-- Every chart Gram entry is C¹ on the genuine extended-chart target. -/
theorem regular_gram [IsContMDiffRiemannianBundle I 1 E
    (fun p : M ↦ TangentSpace I p)] (centre : M) (i j : Fin 2) :
    ContDiffOn ℝ 1
      (fun z ↦ chartGram I b centre ((extChartAt I centre).symm z) i j)
      (extChartAt I centre).target := by
  intro z hz
  have hp : (extChartAt I centre).symm z ∈ (chartAt H centre).source := by
    simpa only [extChartAt_source] using (extChartAt I centre).map_target hz
  exact ((RiemannianFluxRegularity.contMDiffAt_gram I b centre _ hp i j).comp_contMDiffWithinAt z
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) centre z hz)).contDiffWithinAt

/-- The displayed metric derivative varies continuously on the complete
one-sided chart target, including its physical boundary. -/
theorem continuousOn_metricDerivative_chart
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) (direction i j : Fin 2) :
    ContinuousOn
      (fun z ↦ metricDerivative I b centre ((extChartAt I centre).symm z)
        direction i j)
      (extChartAt I centre).target := by
  let f := fun z ↦ chartGram I b centre ((extChartAt I centre).symm z) i j
  have hd : ContinuousOn
      (fderivWithin ℝ f (extChartAt I centre).target)
      (extChartAt I centre).target :=
    (regular_gram I b centre i j).continuousOn_fderivWithin
      (uniqueDiffOn_extChartAt_target centre) le_rfl
  have h := hd.clm_apply
    (continuousOn_const : ContinuousOn
      (fun _ : E ↦ b direction) (extChartAt I centre).target)
  apply h.congr
  intro z hz
  simp only [metricDerivative, f, (extChartAt I centre).right_inv hz]

/-- On every compact chart window, every first metric derivative has one
finite bound. -/
theorem exists_metricDerivative_bound
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I centre).target) (direction i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      ‖metricDerivative I b centre ((extChartAt I centre).symm z)
        direction i j‖ ≤ C := by
  have hc := (continuousOn_metricDerivative_chart I b centre direction i j).mono hKT
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

/-- Every entry of the inverse Gram matrix is continuous on the complete
extended-chart target. -/
theorem continuousOn_inverseGramEntry
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) (k l : Fin 2) :
    ContinuousOn
      (fun z ↦ (chartGram I b centre ((extChartAt I centre).symm z))⁻¹ k l)
      (extChartAt I centre).target := by
  let G := fun z ↦ chartGram I b centre ((extChartAt I centre).symm z)
  have hg (i j : Fin 2) : ContinuousOn (fun z ↦ G z i j)
      (extChartAt I centre).target := (regular_gram I b centre i j).continuousOn
  have hdet : ContinuousOn (fun z ↦ (G z).det) (extChartAt I centre).target := by
    convert ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0)) using 1 <;>
      ext z <;> simp only [Matrix.det_fin_two, Pi.mul_apply, Pi.sub_apply]
  have hne : ∀ z ∈ (extChartAt I centre).target, (G z).det ≠ 0 := by
    intro z hz
    apply ne_of_gt
    exact det_chartGram_pos I b ((extChartAt I centre).map_target hz)
  rw [show (fun z ↦ (G z)⁻¹ k l) =
      fun z ↦ ((G z).det)⁻¹ * (G z).adjugate k l by
    funext z
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]]
  apply (hdet.inv₀ hne).mul
  fin_cases k <;> fin_cases l <;> simp only [Matrix.adjugate_fin_two]
  · exact hg 1 1
  · exact (hg 0 1).neg
  · exact (hg 1 0).neg
  · exact hg 0 0

theorem metricDerivative_symm (centre p : M) (direction i j : Fin 2) :
    metricDerivative I b centre p direction i j =
      metricDerivative I b centre p direction j i := by
  unfold metricDerivative
  congr 3
  funext z
  exact ((RiemannianChartFlux.gram_symm I b centre
    ((extChartAt I centre).symm z)).apply i j).symm

/-- The `k`th coordinate of `Γ(e_i,e_j)` from the Koszul formula. -/
def component (centre p : M) (k i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ l,
    (chartGram I b centre p)⁻¹ k l *
      (metricDerivative I b centre p i j l +
        metricDerivative I b centre p j i l -
        metricDerivative I b centre p l i j)

/-- Each Christoffel component is continuous in extended-chart coordinates,
including at a physical boundary point. -/
theorem continuousOn_component_chart
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) (k i j : Fin 2) :
    ContinuousOn
      (fun z ↦ component I b centre ((extChartAt I centre).symm z) k i j)
      (extChartAt I centre).target := by
  apply continuousOn_const.mul
  apply continuousOn_finsetSum Finset.univ
  intro l _
  apply (continuousOn_inverseGramEntry I b centre k l).mul
  exact ((continuousOn_metricDerivative_chart I b centre i j l).add
    (continuousOn_metricDerivative_chart I b centre j i l)).sub
      (continuousOn_metricDerivative_chart I b centre l i j)

/-- Every coordinate Christoffel component is bounded on a compact chart
window. -/
theorem exists_component_bound
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I centre).target) (k i j : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      ‖component I b centre ((extChartAt I centre).symm z) k i j‖ ≤ C := by
  have hc := (continuousOn_component_chart I b centre k i j).mono hKT
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

theorem component_symm (centre p : M) (k i j : Fin 2) :
    component I b centre p k i j = component I b centre p k j i := by
  unfold component
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [metricDerivative_symm I b centre p l i j]
  ring

/-- The model-coordinate vector `Γ(e_i,e_j)`. -/
def onBasis (centre p : M) (i j : Fin 2) : E :=
  ∑ k, component I b centre p k i j • b k

/-- The Christoffel vector on two coordinate basis vectors is continuous in
extended-chart coordinates. -/
theorem continuousOn_onBasis_chart
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) (i j : Fin 2) :
    ContinuousOn
      (fun z ↦ onBasis I b centre ((extChartAt I centre).symm z) i j)
      (extChartAt I centre).target := by
  apply continuousOn_finsetSum Finset.univ
  intro k _
  exact (continuousOn_component_chart I b centre k i j).smul continuousOn_const

theorem onBasis_symm (centre p : M) (i j : Fin 2) :
    onBasis I b centre p i j = onBasis I b centre p j i := by
  unfold onBasis
  apply Finset.sum_congr rfl
  intro k _
  rw [component_symm I b centre p k i j]

/-- Bilinear extension of the coordinate Christoffel symbols to arbitrary
model vectors.  This has exactly the coefficient shape required by
`ConnectionCompatibleWeakW22`. -/
def coefficients : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M) :=
  fun centre p v w ↦
    ∑ i, ∑ j, (b.coord i v * b.coord j w) • onBasis I b centre p i j

/-- For fixed model vectors, the intrinsic connection correction is
continuous on the whole extended-chart target. -/
theorem continuousOn_coefficients_chart
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) (v w : E) :
    ContinuousOn
      (fun z ↦ coefficients I b centre ((extChartAt I centre).symm z) v w)
      (extChartAt I centre).target := by
  apply continuousOn_finsetSum Finset.univ
  intro i _
  apply continuousOn_finsetSum Finset.univ
  intro j _
  exact continuousOn_const.smul (continuousOn_onBasis_chart I b centre i j)

/-- The intrinsic connection correction of two fixed model vectors is
uniformly bounded on each compact chart window. -/
theorem exists_coefficients_bound
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (centre : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I centre).target) (v w : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      ‖coefficients I b centre ((extChartAt I centre).symm z) v w‖ ≤ C := by
  have hc := (continuousOn_coefficients_chart I b centre v w).mono hKT
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

theorem coefficients_apply_basis (centre p : M) (i j : Fin 2) :
    coefficients I b centre p (b i) (b j) = onBasis I b centre p i j := by
  classical
  simp [coefficients, Finsupp.single_apply]

theorem coefficients_symm (centre p : M) (v w : E) :
    coefficients I b centre p v w = coefficients I b centre p w v := by
  unfold coefficients
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [onBasis_symm I b centre p i j]
  ring_nf

end SteklovLean.RiemannianMetricChristoffel

section AxiomCheck

/-- info: 'SteklovLean.RiemannianMetricChristoffel.component_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMetricChristoffel.component_symm

/-- info: 'SteklovLean.RiemannianMetricChristoffel.coefficients_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianMetricChristoffel.coefficients_symm

end AxiomCheck
