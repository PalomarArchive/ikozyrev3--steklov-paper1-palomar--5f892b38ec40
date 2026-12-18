module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionGaussFormula
public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.ChartConnection

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Tensoriality of the normal Gauss term

This file proves the first genuine tensoriality statement for the field-based normal term from
`HigherCodimensionImmersionGaussFormula`: under explicit differentiability hypotheses, its value at `p` depends
only on the value of the vector field at `p`.

The proof is not an assumed connection identity.  In a fixed extended chart it factors the actual
ambient pushforward as `A(y) (V(y))`, applies the derivative rule for a continuous-linear-map-valued
factor to a field difference vanishing at the centre, and uses that the normal projection kills
the range of `dFₚ`.  An eventual equality on the genuine chart target then transfers the result
back to Mathlib's `mvfderiv`.

The differentiability of the actual coordinate family of immersion differentials is derived here
from the C² regularity of `F`.  Mathlib exposes both its operator-norm realization and its standard
bounded-convergence realization on the same continuous-linear-map carrier.  We cross that
non-definitionally-equal instance seam by an explicit continuous linear identity map, whose
continuity follows from the jointly continuous evaluation pairing.  No derivative equality,
normality, or extension independence is assumed.
-/

noncomputable section
open Manifold Bundle Set
open scoped ContDiff Manifold Bundle

namespace SteklovLean.HigherCodimensionImmersionGaussTensoriality

variable {n : ℕ}
open SteklovLean.HigherCodimensionImmersionCoordinates
open SteklovLean.HigherCodimensionImmersionInducedMetric
open SteklovLean.HigherCodimensionImmersionGaussFormula
open SteklovLean.HigherCodimensionImmersionPullbackMetric
open SteklovLean.HigherCodimensionImmersionNormalProjection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

/-- The immersion differential in the fixed tangent coordinates at `p`, pulled back along the
inverse extended chart. -/
def ambientDifferentialChart (F : C2Immersion n (M := M) I) (p : M) (y : E) :
    E →L[ℝ] (AmbientN n) :=
  ambientDifferentialInCoordinates F p ((extChartAt I p).symm y)

/-- The operator-norm realization of the continuous-linear-map carrier.  The type synonym keeps
this topology distinct from Mathlib's standard bounded-convergence realization below. -/
def OpNormCLM (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] (AmbientN n)

instance : NormedAddCommGroup (OpNormCLM n E) :=
  ContinuousLinearMap.toNormedAddCommGroup

instance : NormedSpace ℝ (OpNormCLM n E) :=
  ContinuousLinearMap.toNormedSpace

/-- The algebraic identity from the operator-norm realization to Mathlib's standard
bounded-convergence realization of the same continuous-linear-map carrier. -/
def opNormToBoundedLinear : OpNormCLM n E →ₗ[ℝ] (E →L[ℝ] (AmbientN n)) where
  toFun L := L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
/-- Operator-norm convergence implies bounded convergence.  Rather than identifying the two
topologies by definitional equality, this proof uses the jointly continuous evaluation pairing.
The Euclidean target is assembled coordinatewise to avoid its analogous non-definitional
`PiLp`/metric-topology seam. -/
theorem opNormToBoundedLinear_continuous :
    Continuous (opNormToBoundedLinear (n := n) (E := E)) := by
  apply ContinuousLinearMap.continuous_of_continuous_uncurry
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
  apply continuous_pi
  intro i
  have hEval :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := (AmbientN n))).continuous
  exact (ambientCoordinate i).continuous.comp hEval

/-- The continuous linear identity from the operator-norm realization to the standard
bounded-convergence realization. -/
def opNormToBoundedCLM : OpNormCLM n E →L[ℝ] (E →L[ℝ] (AmbientN n)) :=
  ContinuousLinearMap.mk (opNormToBoundedLinear (n := n) (E := E))
    (opNormToBoundedLinear_continuous (n := n) (E := E))

omit [FiniteDimensional ℝ E] in
@[simp]
theorem opNormToBoundedCLM_apply (L : OpNormCLM n E) :
    opNormToBoundedCLM (n := n) L = L :=
  rfl

set_option linter.style.haveILetI false in
omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- C² regularity of the genuine immersion makes its fixed-chart differential family
differentiable.  The proof first uses Mathlib's operator-norm `mfderiv` regularity and then
transports the derivative through `opNormToBoundedCLM`; no differentiability premise is added. -/
theorem ambientDifferentialChart_differentiableWithinAt
    (F : C2Immersion n (M := M) I) (p : M) :
    DifferentiableWithinAt ℝ (ambientDifferentialChart F p)
      (range I) (extChartAt I p p) := by
  have hOp : DifferentiableWithinAt ℝ
      (fun y ↦ (ambientDifferentialChart F p y : OpNormCLM n E))
      (range I) (extChartAt I p p) := by
    let normL : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let normS : NormedSpace ℝ (E →L[ℝ] (AmbientN n)) :=
      ContinuousLinearMap.toNormedSpace
    letI : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) := normL
    letI : NormedSpace ℝ (E →L[ℝ] (AmbientN n)) := normS
    have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (AmbientN n)) 1
        (ambientDifferentialInCoordinates F p) p :=
      F.contMDiff_two.contMDiffAt.mfderiv_const (by norm_num)
    have hRaw := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt
      (hD.mdifferentiableAt (by norm_num))
    simpa [ambientDifferentialChart, writtenInExtChartAt, Function.comp_def,
      chartAt_self_eq, OpNormCLM] using hRaw
  rcases hOp with ⟨d, hd⟩
  let d' := (opNormToBoundedCLM (n := n) (E := E)).comp d
  have hd' : d' = d := by
    ext x y
    rfl
  refine ⟨d', ?_⟩
  rw [hd']
  simpa only using hd

/-- The coordinate representative of a tangent vector field in the fixed trivialization at `p`,
pulled back along the inverse extended chart. -/
def vectorFieldChart (p : M) (Y : ∀ q : M, TangentSpace I q) (y : E) : E :=
  SteklovLean.ChartConnection.trivializationCoords I p Y ((extChartAt I p).symm y)

omit [FiniteDimensional ℝ E] in
/-- Product rule at a point where the vector factor vanishes. -/
theorem fderivWithin_clm_apply_eq_comp_of_value_eq_zero
    {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {s : Set E} {x : E} {a : E → G →L[ℝ] K} {v : E → G}
    (ha : DifferentiableWithinAt ℝ a s x) (hv : DifferentiableWithinAt ℝ v s x)
    (hs : UniqueDiffWithinAt ℝ s x) (hv0 : v x = 0) :
    fderivWithin ℝ (fun y ↦ a y (v y)) s x =
      (a x).comp (fderivWithin ℝ v s x) := by
  rw [fderivWithin_clm_apply hs ha hv, hv0]
  simp

omit [FiniteDimensional ℝ E] in
/-- If `n` kills the linear factor at the base point, it kills the derivative of the product
there whenever the vector factor vanishes. -/
theorem comp_fderivWithin_clm_apply_eq_zero_of_value_eq_zero
    {G K L : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {s : Set E} {x : E} {a : E → G →L[ℝ] K} {v : E → G} {n : K →L[ℝ] L}
    (ha : DifferentiableWithinAt ℝ a s x) (hv : DifferentiableWithinAt ℝ v s x)
    (hs : UniqueDiffWithinAt ℝ s x) (hv0 : v x = 0) (hkill : n.comp (a x) = 0) :
    n.comp (fderivWithin ℝ (fun y ↦ a y (v y)) s x) = 0 := by
  rw [fderivWithin_clm_apply_eq_comp_of_value_eq_zero ha hv hs hv0]
  rw [← ContinuousLinearMap.comp_assoc, hkill]
  simp

omit [FiniteDimensional ℝ E] in
/-- The coordinate product is exactly the actual ambient pushforward on the chart target. -/
theorem ambientDifferentialChart_apply_vectorFieldChart
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q) {y : E} (hy : y ∈ (extChartAt I p).target) :
    ambientDifferentialChart F p y (vectorFieldChart p Y y) =
      ambientPushforward F Y ((extChartAt I p).symm y) := by
  have hq : (extChartAt I p).symm y ∈ (chartAt H p).source := by
    rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target hy
  unfold ambientDifferentialChart ambientDifferentialInCoordinates inTangentCoordinates
    vectorFieldChart
  unfold SteklovLean.ChartConnection.trivializationCoords
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I (M := M)) p) hq]
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  simp only [id_eq]
  rw [Trivialization.symmL_continuousLinearMapAt _ hq]
  simp [ambientPushforward, ambientDifferential, mvfderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The coordinate product and the actual ambient pushforward agree in the manifold filter at the
chart centre. -/
theorem ambientDifferentialChart_apply_eventuallyEq_ambientPushforward
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q) :
    (fun y ↦ ambientDifferentialChart F p y (vectorFieldChart p Y y))
      =ᶠ[nhdsWithin (extChartAt I p p) (range I)]
      (fun y ↦ ambientPushforward F Y ((extChartAt I p).symm y)) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) p] with y hy
  exact ambientDifferentialChart_apply_vectorFieldChart F p Y hy

omit [FiniteDimensional ℝ E] in
theorem fderivWithin_apply_eq_ambientPushforward_chart
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q) :
    fderivWithin ℝ
        (fun y ↦ ambientDifferentialChart F p y (vectorFieldChart p Y y))
        (range I) (extChartAt I p p) =
      fderivWithin ℝ (fun y ↦ ambientPushforward F Y ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) :=
  (ambientDifferentialChart_apply_eventuallyEq_ambientPushforward F p Y).fderivWithin_eq_of_mem
    (mem_range_self _)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold I 1 M] in
theorem ambientPushforwardDifferential_eq_chartDerivative
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hPush : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p) :
    ambientPushforwardDifferential F Y p =
      fderivWithin ℝ (fun y ↦ ambientPushforward F Y ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) := by
  have hmf : mfderiv I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p =
      fderivWithin ℝ
        (writtenInExtChartAt I 𝓘(ℝ, (AmbientN n)) p (ambientPushforward F Y))
        (range I) (extChartAt I p p) := by
    unfold mfderiv
    exact ite_eq_left hPush
  unfold ambientPushforwardDifferential mvfderiv
  rw [hmf]
  apply ContinuousLinearMap.ext
  intro v
  change (fderivWithin ℝ
      (writtenInExtChartAt I 𝓘(ℝ, (AmbientN n)) p (ambientPushforward F Y))
      (range I) (extChartAt I p p)) v = _
  rfl

omit [FiniteDimensional ℝ E] in
theorem vectorFieldChart_differentiableWithinAt
    (p : M) (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p) :
    DifferentiableWithinAt ℝ (vectorFieldChart p Y) (range I) (extChartAt I p p) := by
  exact SteklovLean.ChartConnection.coord_differentiableWithinAt I p p Y hY (by simp)

omit [FiniteDimensional ℝ E] in
theorem vectorFieldChart_center_eq_zero
    (p : M) (Y : ∀ q : M, TangentSpace I q) (hY0 : Y p = 0) :
    vectorFieldChart p Y (extChartAt I p p) = 0 := by
  unfold vectorFieldChart SteklovLean.ChartConnection.trivializationCoords
  rw [show (extChartAt I p).symm (extChartAt I p p) = p by simp]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I (M := M)) p) (by simp)]
  rw [hY0]
  simp

theorem model_target_trivializationAt_linearMap (x : (AmbientN n)) :
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (AmbientN n) (TangentSpace 𝓘(ℝ, (AmbientN n))) x) x =
      (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp)]
  simp
  rfl

set_option maxHeartbeats 800000 in
omit [IsManifold I 2 M] in
theorem normalComponent_comp_ambientDifferentialChart_center
    (F : C2Immersion n (M := M) I) (p : M) :
    (normalComponent F p).comp
      (ambientDifferentialChart F p (extChartAt I p p)) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  unfold ambientDifferentialChart ambientDifferentialInCoordinates inTangentCoordinates
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  simp only [id_eq]
  rw [show (extChartAt I p).symm (extChartAt I p p) = p by simp]
  rw [model_target_trivializationAt_linearMap]
  exact normalComponent_ambientDifferential F p _

set_option maxHeartbeats 800000 in
theorem normalComponent_comp_chartDerivative_eq_zero_of_differentiable
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hA : DifferentiableWithinAt ℝ (ambientDifferentialChart F p)
      (range I) (extChartAt I p p))
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hY0 : Y p = 0) :
    (normalComponent F p).comp
        (fderivWithin ℝ
          (fun y ↦ ambientDifferentialChart F p y (vectorFieldChart p Y y))
          (range I) (extChartAt I p p)) = 0 := by
  exact comp_fderivWithin_clm_apply_eq_zero_of_value_eq_zero
    hA (vectorFieldChart_differentiableWithinAt p Y hY)
    I.uniqueDiffWithinAt_image (vectorFieldChart_center_eq_zero p Y hY0)
    (normalComponent_comp_ambientDifferentialChart_center F p)

set_option maxHeartbeats 800000 in
/-- The normal projection kills the chart derivative of `dF(Y)` when `Y p = 0`.  The needed
differentiability of the immersion-differential family is supplied by the C² immersion itself. -/
theorem normalComponent_comp_chartDerivative_eq_zero
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hY0 : Y p = 0) :
    (normalComponent F p).comp
        (fderivWithin ℝ
          (fun y ↦ ambientDifferentialChart F p y (vectorFieldChart p Y y))
          (range I) (extChartAt I p p)) = 0 := by
  exact normalComponent_comp_chartDerivative_eq_zero_of_differentiable F p Y
    (ambientDifferentialChart_differentiableWithinAt F p) hY hY0

theorem secondFundamentalForm_eq_zero_of_value_eq_zero
    (F : C2Immersion n (M := M) I) (p : M)
    (Y : ∀ q : M, TangentSpace I q)
    (hY : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (hPush : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p)
    (hY0 : Y p = 0) :
    secondFundamentalForm F Y p = 0 := by
  unfold secondFundamentalForm
  rw [ambientPushforwardDifferential_eq_chartDerivative F p Y hPush]
  rw [← fderivWithin_apply_eq_ambientPushforward_chart F p Y]
  exact normalComponent_comp_chartDerivative_eq_zero F p Y hY hY0

theorem secondFundamentalForm_eq_of_value_eq
    (F : C2Immersion n (M := M) I) (p : M)
    (Y Z : ∀ q : M, TangentSpace I q)
    (hDiff : MDifferentiableAt I I.tangent
      (fun q ↦ (⟨q, Y q - Z q⟩ : TangentBundle I M)) p)
    (hPushY : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Y) p)
    (hPushZ : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F Z) p)
    (hYZ : Y p = Z p) :
    secondFundamentalForm F Y p = secondFundamentalForm F Z p := by
  let W : ∀ q : M, TangentSpace I q := fun q ↦ Y q - Z q
  have hPushEq : ambientPushforward F W =
      ambientPushforward F Y - ambientPushforward F Z := by
    funext q
    simp [W, ambientPushforward, map_sub]
  have hPushW : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) (ambientPushforward F W) p := by
    rw [hPushEq]
    exact hPushY.sub hPushZ
  have hW0 : W p = 0 := by
    simp [W, hYZ]
  have hIIW := secondFundamentalForm_eq_zero_of_value_eq_zero
    F p W hDiff hPushW hW0
  have hDPush : ambientPushforwardDifferential F W p =
      ambientPushforwardDifferential F Y p - ambientPushforwardDifferential F Z p := by
    unfold ambientPushforwardDifferential
    rw [hPushEq, mvfderiv_sub hPushY hPushZ]
  unfold secondFundamentalForm at hIIW ⊢
  rw [hDPush] at hIIW
  apply ContinuousLinearMap.ext
  intro X
  have hX := congrArg (fun L ↦ L X) hIIW
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    map_sub, zero_apply] at hX
  exact sub_eq_zero.mp hX

end SteklovLean.HigherCodimensionImmersionGaussTensoriality

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.opNormToBoundedLinear_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.opNormToBoundedLinear_continuous

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.ambientDifferentialChart_differentiableWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.ambientDifferentialChart_differentiableWithinAt

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.fderivWithin_clm_apply_eq_comp_of_value_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.fderivWithin_clm_apply_eq_comp_of_value_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.ambientDifferentialChart_apply_vectorFieldChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.ambientDifferentialChart_apply_vectorFieldChart

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.secondFundamentalForm_eq_zero_of_value_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.secondFundamentalForm_eq_zero_of_value_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionGaussTensoriality.secondFundamentalForm_eq_of_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionGaussTensoriality.secondFundamentalForm_eq_of_value_eq

end AxiomCheck
