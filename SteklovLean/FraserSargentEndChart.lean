module

public import SteklovLean.FraserSargentMinimality
public import SteklovLean.IntrinsicRegularEndDefinition

@[expose] public section

/-! # The actual Fraser–Sargent tail as a punctured disk -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Filter
open scoped Manifold ContDiff
namespace SteklovLean.FraserSargentEndChart
open FraserSargentProperEmbedding HuberOssermanBridge FraserSargentHalfCylinderCharts

abbrev tail (T t₀ : ℝ) : Set (HalfCylinder T) := {q | t₀ < (q.1 : ℝ)}

theorem tail_isOpen (T t₀ : ℝ) : IsOpen (tail T t₀) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)

/-- Restricting the actual half-cylinder to a strict tail gives the same
longitudinal and angular coordinates on an open cylinder. -/
def tailHomeomorph (T t₀ : ℝ) (h : T ≤ t₀) :
    tail T t₀ ≃ₜ Set.Ioi t₀ × AddCircle (2*Real.pi) where
  toFun q := (⟨q.1.1, q.2⟩, q.1.2)
  invFun q := ⟨(⟨q.1, h.trans q.1.2.le⟩, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    exact (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      continuous_snd).subtype_mk _

abbrev disk (t₀ : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < Real.exp (-t₀)}

theorem disk_isOpen (t₀ : ℝ) : IsOpen (disk t₀) :=
  isOpen_ne_fun continuous_id continuous_const |>.inter
    (isOpen_lt continuous_norm continuous_const)

def tailInclusion (T t₀ : ℝ) (h : T ≤ t₀) :
    OpenPartialHomeomorph (tail T t₀) (HalfCylinder T) :=
  (⟨tail T t₀, tail_isOpen T t₀⟩ : TopologicalSpace.Opens (HalfCylinder T)).openPartialHomeomorphSubtypeCoe
    ⟨⟨(⟨t₀+1, by change T ≤ t₀+1; linarith⟩, 0), by change t₀ < t₀+1; linarith⟩⟩

def diskInclusion (t₀ : ℝ) : OpenPartialHomeomorph (disk t₀) ℂ :=
  (⟨disk t₀, disk_isOpen t₀⟩ : TopologicalSpace.Opens ℂ).openPartialHomeomorphSubtypeCoe
    ⟨⟨cylinderPunctureCoordCircle (t₀+1) 0,
      cylinderPunctureCoordCircle_ne_zero _ _, by
        rw [norm_cylinderPunctureCoordCircle]
        exact Real.exp_lt_exp.mpr (by linarith)⟩⟩

@[simp] theorem tailInclusion_source (T t₀ : ℝ) (h : T ≤ t₀) :
    (tailInclusion T t₀ h).source = univ := rfl

@[simp] theorem tailInclusion_target (T t₀ : ℝ) (h : T ≤ t₀) :
    (tailInclusion T t₀ h).target = tail T t₀ := by
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

@[simp] theorem diskInclusion_source (t₀ : ℝ) :
    (diskInclusion t₀).source = univ := rfl

@[simp] theorem diskInclusion_target (t₀ : ℝ) :
    (diskInclusion t₀).target = disk t₀ := by
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

/-- A genuine open partial homeomorphism with source on the actual surface. -/
def chart (T t₀ : ℝ) (h : T ≤ t₀) : OpenPartialHomeomorph (HalfCylinder T) ℂ :=
  (tailInclusion T t₀ h).symm.trans
    (((tailHomeomorph T t₀ h).trans (cylinderPunctureCoordTailHomeomorph t₀)).toOpenPartialHomeomorph.trans
      (diskInclusion t₀))

theorem chart_source (T t₀ : ℝ) (h : T ≤ t₀) :
    (chart T t₀ h).source = tail T t₀ := by
  rw [chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  simp only [OpenPartialHomeomorph.symm_source, tailInclusion_target,
    Homeomorph.toOpenPartialHomeomorph_source, diskInclusion_source,
    preimage_univ, inter_univ]

theorem chart_target (T t₀ : ℝ) (h : T ≤ t₀) :
    (chart T t₀ h).target = Metric.ball (0 : ℂ) (Real.exp (-t₀)) \ {0} := by
  rw [chart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
  simp only [Homeomorph.toOpenPartialHomeomorph_target,
    OpenPartialHomeomorph.symm_target, tailInclusion_source, diskInclusion_target,
    preimage_univ, inter_univ]
  ext z
  simp [disk, and_comm]

theorem chart_apply (T t₀ : ℝ) (h : T ≤ t₀) (q : HalfCylinder T)
    (hq : q ∈ tail T t₀) :
    chart T t₀ h q = cylinderPunctureCoordCircle (q.1 : ℝ) q.2 := by
  let e := tailInclusion T t₀ h
  have hqe : q ∈ e.target := by simpa [e] using hq
  have he : e.symm q = (⟨q, hq⟩ : tail T t₀) := by
    apply e.injOn (e.map_target hqe) (by simp [e, tailInclusion])
    exact e.right_inv hqe
  change cylinderPunctureCoordCircle ((e.symm q).1.1 : ℝ) (e.symm q).1.2 = _
  rw [he]

/-- The norm of the actual chart recovers the longitudinal coordinate. -/
theorem norm_chart (T t₀ : ℝ) (h : T ≤ t₀) (q : HalfCylinder T)
    (hq : q ∈ tail T t₀) :
    ‖chart T t₀ h q‖ = Real.exp (-(q.1 : ℝ)) := by
  rw [chart_apply T t₀ h q hq, norm_cylinderPunctureCoordCircle]

/-- No finite point of the whole original half-cylinder can be the missing
centre: a time-bounded neighbourhood has a strictly positive chart radius. -/
theorem chart_atInfinity (T t₀ : ℝ) (h : T ≤ t₀) :
    IntrinsicRegularEndDefinition.PunctureLiesAtInfinity (chart T t₀ h) (Real.exp (-t₀)) := by
  intro q
  let B := max t₀ (q.1 : ℝ) + 1
  have ht : t₀ < B := by dsimp [B]; linarith [le_max_left t₀ (q.1 : ℝ)]
  have hq : (q.1 : ℝ) < B := by dsimp [B]; linarith [le_max_right t₀ (q.1 : ℝ)]
  refine ⟨Real.exp (-B), Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg ht),
    {r : HalfCylinder T | (r.1 : ℝ) < B},
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const, hq, ?_⟩
  intro r hr hrs
  rw [norm_chart T t₀ h r (by simpa only [chart_source] using hrs)]
  exact (Real.exp_le_exp.mpr (neg_le_neg hr.le))

/-- The actual ambient immersion is the literal puncture parametrization
composed with this genuine chart on its full source. -/
theorem exteriorPosition_eq_puncturePosition (k l : ℕ) (s T t₀ : ℝ)
    (h : T ≤ t₀) (q : HalfCylinder T) (hq : q ∈ tail T t₀) :
    exteriorPosition k l s T q =
      FraserSargentPunctureParametrization.puncturePosition k l s (chart T t₀ h q) := by
  rw [chart_apply T t₀ h q hq]
  rfl

/-- The single-valued puncture coordinate on the whole actual source. -/
def punctureCoordinate (T : ℝ) (q : HalfCylinder T) : ℂ :=
  cylinderPunctureCoordCircle (q.1 : ℝ) q.2

theorem punctureCoordinate_continuous (T : ℝ) : Continuous (punctureCoordinate T) :=
  continuous_cylinderPunctureCoordCircleUncurried.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The puncture coordinate is smooth for the constructed standard atlas;
no globally smooth chosen real angle is assumed. -/
theorem punctureCoordinate_contMDiff (T : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (punctureCoordinate T) := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨(punctureCoordinate_continuous T).continuousAt, ?_⟩
  have hreading : ∀ y ∈ Set.range (𝓡∂ 2),
      (extChartAt 𝓘(ℝ, ℂ) (punctureCoordinate T q) ∘ punctureCoordinate T ∘
        (extChartAt (𝓡∂ 2) q).symm) y = cylinderPunctureCoord (T+y 0) (y 1) := by
    intro y hy
    have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy
    change cylinderPunctureCoordCircle
      (T+((𝓡∂ 2).symm y).1 0)
      (((𝓡∂ 2).symm y).1 1 : AddCircle (2*Real.pi)) = _
    rw [cylinderPunctureCoordCircle_coe, hinv]
  have hc : ContDiff ℝ ∞ (fun y : Model2 => cylinderPunctureCoord (T+y 0) (y 1)) := by
    have h0 : ContDiff ℝ ∞ (fun y : Model2 => y 0) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun y : Model2 => y 1) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiff
    unfold cylinderPunctureCoord
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add h0)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h1))).neg
  have hp : extChartAt (𝓡∂ 2) q q ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact hc.contDiffAt.contDiffWithinAt.congr hreading (hreading _ hp)

/-- Smoothness of the genuine tail chart itself on its full source. -/
theorem chart_smooth (T t₀ : ℝ) (h : T ≤ t₀) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (chart T t₀ h) (chart T t₀ h).source := by
  apply (punctureCoordinate_contMDiff T).contMDiffOn.congr
  intro q hq
  exact chart_apply T t₀ h q (by simpa only [chart_source] using hq)

end SteklovLean.FraserSargentEndChart

/-- info: 'SteklovLean.FraserSargentEndChart.tailHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.tailHomeomorph

/-- info: 'SteklovLean.FraserSargentEndChart.chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.chart_source

/-- info: 'SteklovLean.FraserSargentEndChart.chart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.chart_target

/-- info: 'SteklovLean.FraserSargentEndChart.chart_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.chart_apply

/-- info: 'SteklovLean.FraserSargentEndChart.norm_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.norm_chart

/-- info: 'SteklovLean.FraserSargentEndChart.chart_atInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.chart_atInfinity

/-- info: 'SteklovLean.FraserSargentEndChart.exteriorPosition_eq_puncturePosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.exteriorPosition_eq_puncturePosition

/-- info: 'SteklovLean.FraserSargentEndChart.punctureCoordinate_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.punctureCoordinate_contMDiff

/-- info: 'SteklovLean.FraserSargentEndChart.chart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChart.chart_smooth
