module

public import SteklovLean.RegularEndIdentificationModelTransport
public import SteklovLean.RegularEndMinimalHeightTrace

@[expose] public section

/-!
# The regular-end minimal graph equation from the standard surface model

Article regular ends are represented in the graph-adapted model, while the
standard exterior-FBMS hypothesis supplies minimality in the original
half-space model.  The identity diffeomorphism between these equivalent
models transports the constructed `C²` end identification back to the
original model.  Hence the minimal graph equation follows from the original
minimality assumption, without assuming minimality a second time after the
model change.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Filter Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.RegularEndStandardMinimalHeightTrace

open ImmersionCoordinates
open ImmersionEuclideanFrame
open ImmersionFrameMinimality
open ImmersionMinimalCoordinates
open HuberOssermanGraphCarrier
open RegularEndCompactCore
open RegularEndCoordinateHessianCompatibility
open RegularEndCoordinateHessianNorm
open RegularEndFirstDerivativeCompatibility
open RegularEndFramedConstruction
open RegularEndGraph
open RegularEndIdentificationModelTransport
open RegularEndMinimalHeightTrace
open RegularEndSmoothParametrization

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two `C²` immersion packages with the same underlying map are equal; the
immersion fields are propositions. -/
theorem c2Immersion_ext
    {F G : C2Immersion (M := M) I} (h : F.toFun = G.toFun) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      cases h
      rfl

/-- Changing the source model commutes with an affine Euclidean change of
ambient frame. -/
theorem postcompose_transContinuousLinearEquiv
    (F : C2Immersion (M := M) I) (e : E ≃L[ℝ] GraphBase)
    (A : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    postcompose (F.transContinuousLinearEquiv e) A =
      (postcompose F A).transContinuousLinearEquiv e := by
  apply c2Immersion_ext
  rfl

/-- The original height trace equation derived from minimality in the
untransported model. -/
theorem original_height_trace_eq_zero
    (F : C2Immersion (M := M) I) (e : E ≃L[ℝ] GraphBase)
    (D : ExteriorRegularGraphEnd (F.transContinuousLinearEquiv e))
    (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    (x : positiveExteriorBase D.R) :
    (∑ j : Fin 2, iteratedFDeriv ℝ 2 D.f x.1
      ![graphIntrinsicFrame (fderiv ℝ D.f x.1) j,
        graphIntrinsicFrame (fderiv ℝ D.f x.1) j]) = 0 := by
  let S := (D.R + ‖(x : GraphBase)‖) / 2
  have hRS : D.R < S := by dsimp [S]; linarith [x.2.1]
  have hSx : S < ‖(x : GraphBase)‖ := by dsimp [S]; linarith [x.2.1]
  let Q := framedDatum D hRS
  have hQR : Q.R = S := framedDatum_radius D hRS
  let y : positiveExteriorBase Q.R := ⟨x.1, by
    change Q.R < ‖x.1‖ ∧ 1 < ‖x.1‖
    rw [hQR]
    exact ⟨hSx, x.2.2⟩⟩
  let Fframe := postcompose F D.frame
  have hcomm : postcompose (F.transContinuousLinearEquiv e) D.frame =
      Fframe.transContinuousLinearEquiv e :=
    postcompose_transContinuousLinearEquiv F e D.frame
  let Gtransported :
      C2SmoothImmersedRegularGraphEndIdentification Q.hR Q.f Q.hf
        (Fframe.transContinuousLinearEquiv e) :=
    hcomm ▸ Q.identification
  let Gstandard :
      C2SmoothImmersedRegularGraphEndIdentification Q.hR Q.f Q.hf Fframe :=
    c2ToOriginal e Gtransported
  have hmframe : IsMinimalImmersion Fframe hE :=
    isMinimalImmersion_postcompose F D.frame hE hminimal
  have htrace := RegularEndMinimalHeightTrace.height_trace_eq_zero
    Gstandard hE hmframe y
  have heq : Q.f =ᶠ[𝓝 (x : GraphBase)] D.f := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hSx] with z hz
    exact framedDatum_height D hRS z hz.le
  change (∑ j : Fin 2, iteratedFDeriv ℝ 2 Q.f x.1
    ![graphIntrinsicFrame (fderiv ℝ Q.f x.1) j,
      graphIntrinsicFrame (fderiv ℝ Q.f x.1) j]) = 0 at htrace
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds, heq.fderiv_eq] at htrace
  exact htrace

private theorem cofactor_zero_of_graph_trace
    (f' : GraphBase →L[ℝ] ℝ)
    (A : GraphBase →L[ℝ] GraphBase →L[ℝ] ℝ)
    (hA : ∀ v w, A v w = A w v)
    (htrace : (∑ j : Fin 2,
      A (graphIntrinsicFrame f' j) (graphIntrinsicFrame f' j)) = 0) :
    graphPullbackMetric f' (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) -
      2 * graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) +
      graphPullbackMetric f' (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) *
        A (polarCoordinateOrthonormalBasis 1)
          (polarCoordinateOrthonormalBasis 1) = 0 := by
  let u := graphIntrinsicFrame f'
  let N₀ := ‖graphFirstTangent f'‖
  let N₁ := ‖graphSecondRaw f'‖
  let c := inner ℝ (graphFirstUnit f')
    (graphDifferential f' (polarCoordinateOrthonormalBasis 1))
  have h0 : polarCoordinateOrthonormalBasis 0 = N₀ • u 0 := by
    apply graphDifferential_injective f'
    rw [map_smul, ambient_graphIntrinsicFrame_zero, graphFirstUnit, smul_smul]
    rw [mul_inv_cancel₀
      (norm_ne_zero_iff.mpr (graphFirstTangent_ne_zero f')), one_smul]
    rfl
  have h1 : polarCoordinateOrthonormalBasis 1 = c • u 0 + N₁ • u 1 := by
    apply graphDifferential_injective f'
    rw [map_add, map_smul, map_smul, ambient_graphIntrinsicFrame_zero,
      ambient_graphIntrinsicFrame_one, graphSecondUnit, smul_smul,
      mul_inv_cancel₀
        (norm_ne_zero_iff.mpr (graphSecondRaw_ne_zero f')), one_smul,
      graphSecondRaw]
    dsimp only [c]
    abel
  let g := RegularEndGraph.graphPullbackInnerCLM f'
  have hg (j k : Fin 2) : g (u j) (u k) = if j = k then 1 else 0 :=
    graphPullbackMetric_graphIntrinsicFrame f' j k
  change g (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) -
      2 * g (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) *
        A (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 1) +
      g (polarCoordinateOrthonormalBasis 0)
          (polarCoordinateOrthonormalBasis 0) *
        A (polarCoordinateOrthonormalBasis 1)
          (polarCoordinateOrthonormalBasis 1) = 0
  have hg00 : g (u 0) (u 0) = 1 :=
    (hg 0 0).trans (ite_eq_left rfl)
  have hg11 : g (u 1) (u 1) = 1 :=
    (hg 1 1).trans (ite_eq_left rfl)
  have hg01 : g (u 0) (u 1) = 0 :=
    (hg 0 1).trans (ite_eq_right (by decide))
  have hg10 : g (u 1) (u 0) = 0 :=
    (hg 1 0).trans (ite_eq_right (by decide))
  rw [h0, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hg00, hg11, hg01, hg10, mul_one, mul_zero, add_zero, zero_add]
  rw [hA (u 1) (u 0)]
  simp only [Fin.sum_univ_two] at htrace
  linear_combination (N₀ ^ 2 * N₁ ^ 2) * htrace

/-- The explicit minimal graph PDE for a graph end follows directly from
minimality in the standard source model. -/
theorem original_height_equation
    (F : C2Immersion (M := M) I) (e : E ≃L[ℝ] GraphBase)
    (D : ExteriorRegularGraphEnd (F.transContinuousLinearEquiv e))
    (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    (x : positiveExteriorBase D.R) :
    let p := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 0)
    let q := fderiv ℝ D.f x.1 (polarCoordinateOrthonormalBasis 1)
    let B := fderiv ℝ (fderiv ℝ D.f) x.1
    (1 + q ^ 2) * B (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 0) -
      2 * p * q * B (polarCoordinateOrthonormalBasis 0)
        (polarCoordinateOrthonormalBasis 1) +
      (1 + p ^ 2) * B (polarCoordinateOrthonormalBasis 1)
        (polarCoordinateOrthonormalBasis 1) = 0 := by
  have hf : ContDiffAt ℝ 2 D.f x.1 :=
    D.hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  have ht := original_height_trace_eq_zero F e D hE hminimal x
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at ht
  have h := cofactor_zero_of_graph_trace
    (fderiv ℝ D.f x.1) (fderiv ℝ (fderiv ℝ D.f) x.1)
    (hf.isSymmSndFDerivAt (by norm_num)) ht
  simp only [graphPullbackMetric_apply] at h
  rw [polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_one,
    polarCoordinateOrthonormalBasis.inner_eq_zero
      (by decide : (0 : Fin 2) ≠ 1)] at h
  dsimp only
  convert h using 1
  ring

/-- Minimality in the untransported model supplies the reusable whole-end
minimal graph equation. -/
theorem minimalGraphEquation
    (F : C2Immersion (M := M) I) (e : E ≃L[ℝ] GraphBase)
    (D : ExteriorRegularGraphEnd (F.transContinuousLinearEquiv e))
    (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE) :
    RegularEndMinimalHeightTrace.MinimalGraphEquation D :=
  fun x ↦ original_height_equation F e D hE hminimal x

end SteklovLean.RegularEndStandardMinimalHeightTrace

section AxiomCheck

open SteklovLean.RegularEndStandardMinimalHeightTrace

/-- info: 'SteklovLean.RegularEndStandardMinimalHeightTrace.original_height_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_height_equation

/-- info: 'SteklovLean.RegularEndStandardMinimalHeightTrace.minimalGraphEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minimalGraphEquation

end AxiomCheck
