module

public import SteklovLean.ConformalRectangleMetricExtension
public import SteklovLean.RiemannianSmoothFluxRegularity
public import SteklovLean.RiemannianChartConormal

@[expose] public section

/-! Source-metric instantiation of rectangle continuation. The reflected
normal coordinate has the old surface at u <= 0, so the mixed Gram entry
changes sign. The actual rectangle must lie in the genuine chart target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSourceMetricExtension
open ProductHalfPlaneC1Splice ConformalRectangleMetricExtension
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

def reflectedPoint (z : E) (p : Plane) : E := z - p.1 • b 0 + p.2 • b 1

def entry (z : E) (i j : Fin 2) (p : Plane) : ℝ :=
  chartGram I b c ((extChartAt I c).symm (reflectedPoint b z p)) i j

theorem reflectedPoint_smooth (z : E) : ContDiff ℝ ∞ (reflectedPoint b z) :=
  (contDiff_const.sub (contDiff_fst.smul contDiff_const)).add
    (contDiff_snd.smul contDiff_const)

theorem entry_smooth (z : E) {S : Set Plane}
    (hmap : MapsTo (reflectedPoint b z) S (extChartAt I c).target) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (entry I b c z i j) S := by
  have hg : ContDiffOn ℝ ∞
      (fun y => chartGram I b c ((extChartAt I c).symm y) i j)
      (extChartAt I c).target := by
    intro y hy
    have hp : (extChartAt I c).symm y ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hy
    exact ((RiemannianSmoothFluxRegularity.contMDiffAt_gram_top I b c _ hp i j).comp_contMDiffWithinAt y
        (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c y hy)).contDiffWithinAt
  exact hg.comp (reflectedPoint_smooth b z).contDiffOn hmap

def reflectedVector (v : Plane) : E := -v.1 • b 0 + v.2 • b 1

def reflectedLinear : Plane →L[ℝ] E :=
  -((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (b 0)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b 1)

theorem reflectedLinear_apply (v : Plane) :
    reflectedLinear b v = reflectedVector b v := by
  simp [reflectedLinear, reflectedVector]

theorem reflectedPoint_hasFDerivAt (z : E) (p : Plane) :
    HasFDerivAt (reflectedPoint b z) (reflectedLinear b) p := by
  unfold reflectedPoint reflectedLinear
  have h := ((hasFDerivAt_const z p).fun_sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul_const (b 0))).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).smul_const (b 1))
  simpa only [zero_sub, Pi.add_apply, Pi.sub_apply] using h

/-- Exact pullback of the full source bilinear form by normal reflection. -/
theorem reflected_metric_reading (z : E) (p v w : Plane) :
    chartMetric I c ((extChartAt I c).symm (reflectedPoint b z p))
      (reflectedVector b v) (reflectedVector b w) =
      entry I b c z 0 0 p * v.1*w.1 -
        entry I b c z 0 1 p * (v.1*w.2 + v.2*w.1) +
        entry I b c z 1 1 p * v.2*w.2 := by
  let q := (extChartAt I c).symm (reflectedPoint b z p)
  have hv (v : Plane) : chartFrameFib I c q (reflectedVector b v) =
      -v.1 • chartFrameFib I c q (b 0) + v.2 • chartFrameFib I c q (b 1) := by
    simp [reflectedVector, chartFrameFib, map_add, map_smul]
  change inner ℝ (chartFrameFib I c q (reflectedVector b v))
    (chartFrameFib I c q (reflectedVector b w)) = _
  rw [hv v, hv w]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [← chartGram_apply I b c q 0 0, ← chartGram_apply I b c q 0 1,
    ← chartGram_apply I b c q 1 0, ← chartGram_apply I b c q 1 1,
    RiemannianChartConormal.gram_entry_symm I b c q 1 0]
  change _ = chartGram I b c q 0 0 * v.1*w.1 -
    chartGram I b c q 0 1 * (v.1*w.2+v.2*w.1) + chartGram I b c q 1 1*v.2*w.2
  ring

/-- Continuation of the ORIGINAL chart metric, with the sign of its
mixed entry dictated by the reflected normal coordinate. -/
theorem exists_source_metric_extension (z : E) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hmap : MapsTo (reflectedPoint b z)
      (Icc (-2*ε) 0 ×ˢ Icc (-2*δ) (2*δ)) (extChartAt I c).target) :
    ∃ (A B C : Plane → ℝ) (U : Set Plane), IsOpen U ∧ (0, 0) ∈ U ∧
      ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ C U ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-δ) δ) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-δ) δ) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-δ) δ) ∧
      ∀ p ∈ U, ∀ v : Plane, v ≠ (0, 0) →
        0 < A p*v.1^2 + 2*B p*v.1*v.2 + C p*v.2^2 := by
  have hzero : ((0, 0) : Plane) ∈ Icc (-2*ε) 0 ×ˢ Icc (-2*δ) (2*δ) := by
    constructor <;> constructor <;> dsimp <;> linarith
  have hz : z ∈ (extChartAt I c).target := by
    simpa [reflectedPoint] using hmap hzero
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz
  have hA := RiemannianChartConormal.gram_diag_pos I b c _ hp 0
  have hdet := det_chartGram_pos I b
    ((extChartAt I c).map_target hz)
  rw [RiemannianChartConormal.det_gram I b c] at hdet
  have hmap' : MapsTo (reflectedPoint b z)
      (Icc (-2*ε) 0 ×ˢ Icc (0-2*δ) (0+2*δ)) (extChartAt I c).target := by
    simpa using hmap
  have h := exists_rectangle_metric_extension (θ := 0) hε hδ
    (entry_smooth I b c z hmap' 0 0) (entry_smooth I b c z hmap' 0 1).neg
    (entry_smooth I b c z hmap' 1 1)
    (by simpa [entry, reflectedPoint] using hA)
    (by simpa [entry, reflectedPoint] using hdet)
  simpa using h
end SteklovLean.ConformalSourceMetricExtension

/-- info: 'SteklovLean.ConformalSourceMetricExtension.entry_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceMetricExtension.entry_smooth

/-- info: 'SteklovLean.ConformalSourceMetricExtension.reflected_metric_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceMetricExtension.reflected_metric_reading

/-- info: 'SteklovLean.ConformalSourceMetricExtension.exists_source_metric_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceMetricExtension.exists_source_metric_extension

/-- info: 'SteklovLean.ConformalSourceMetricExtension.reflectedPoint_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceMetricExtension.reflectedPoint_hasFDerivAt
