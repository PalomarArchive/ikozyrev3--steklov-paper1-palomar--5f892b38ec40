module

public import SteklovLean.FraserSargentEndChart

@[expose] public section

/-! # Smooth inverse for the actual puncture chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace SteklovLean.FraserSargentEndChartInverse
open FraserSargentEndChart FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentLocalThickening FraserSargentPunctureParametrization

/-- The literal position reads the actual extended source coordinates on
the whole chosen angular chart source. -/
theorem exteriorPosition_eq_reading_extChart (k l : ℕ) (s T : ℝ)
    (q r : HalfCylinder T) (hr : r ∈ (chartAt (EuclideanHalfSpace 2) q).source) :
    exteriorPosition k l s T r = reading k l s T (extChartAt (𝓡∂ 2) q r) := by
  let d := boundaryChart T (exists_boundaryChart T q).choose
  have h := exteriorPosition_boundaryChart_symm k l s T
    (exists_boundaryChart T q).choose (d r)
  rw [d.left_inv hr] at h
  exact h

/-- Inverse smoothness is obtained from the already constructed smooth
ambient thickening inverse, not from a global argument branch. -/
theorem chart_symm_smooth (T t₀ : ℝ) (hT : T ≤ t₀) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (chart T t₀ hT).symm (chart T t₀ hT).target := by
  intro z hz
  let P := chart T t₀ hT
  let q := P.symm z
  let x := extChartAt (𝓡∂ 2) q q
  let e := localThickening 1 1 1 T x (by decide) (by decide) (by norm_num)
  let u := fun w : ℂ => extChartAt (𝓡∂ 2) q (P.symm w)
  have hP : ContinuousAt P.symm z := P.continuousOn_symm.continuousAt
    (P.open_target.mem_nhds hz)
  have hchart : ContinuousAt (extChartAt (𝓡∂ 2) q) (P.symm z) := continuousAt_extChartAt q
  have hu : ContinuousAt u z := hchart.comp (f := P.symm) hP
  have hq : q ∈ tail T t₀ := by
    have ht := P.map_target hz
    simpa only [P, chart_source] using ht
  have hz0 : z ≠ 0 := by
    have ht := hz
    rw [chart_target] at ht
    exact ht.2
  have hread : reading 1 1 1 T x = puncturePosition 1 1 1 z := by
    have hs := exteriorPosition_eq_reading_extChart 1 1 1 T q q (mem_chart_source _ q)
    have hp := exteriorPosition_eq_puncturePosition 1 1 1 T t₀ hT q hq
    have he : P q = z := P.right_inv hz
    exact hs.symm.trans (hp.trans (congrArg (puncturePosition 1 1 1) he))
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ => (e.symm (puncturePosition 1 1 1 w)).1) z := by
    have he := localThickening_symm_contDiffAt 1 1 1 T x (by decide) (by decide) (by norm_num)
    rw [hread] at he
    exact contDiffAt_fst.comp z (he.comp z (puncturePosition_contDiffAt 1 1 1 z hz0))
  have hn : ∀ᶠ w in 𝓝 z, (u w, (0 : Normal 1 1 1 T x)) ∈ e.source :=
    (hu.prodMk continuousAt_const).eventually
      (e.open_source.mem_nhds (mem_localThickening_source 1 1 1 T x
        (by decide) (by decide) (by norm_num)))
  have hd : ∀ᶠ w in 𝓝 z, P.symm w ∈ (chartAt (EuclideanHalfSpace 2) q).source :=
    hP.eventually ((chartAt (EuclideanHalfSpace 2) q).open_source.mem_nhds (mem_chart_source _ q))
  have heq : u =ᶠ[𝓝 z] (fun w : ℂ => (e.symm (puncturePosition 1 1 1 w)).1) := by
    filter_upwards [hn, hd, P.open_target.mem_nhds hz] with w hw hwd hwt
    have hqs : P.symm w ∈ tail T t₀ := by
      simpa only [P, chart_source] using P.map_target hwt
    have hp := exteriorPosition_eq_puncturePosition 1 1 1 T t₀ hT (P.symm w) hqs
    have hr := exteriorPosition_eq_reading_extChart 1 1 1 T q (P.symm w) hwd
    have he : reading 1 1 1 T (u w) = puncturePosition 1 1 1 w := by
      exact hr.symm.trans (hp.trans (congrArg (puncturePosition 1 1 1) (P.right_inv hwt)))
    have hv := localThickening_symm_reading 1 1 1 T x (u w)
      (by decide) (by decide) (by norm_num) hw
    rw [he] at hv
    exact (congrArg Prod.fst hv).symm
  have hus : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Model2) ∞ u z :=
    (hc.congr_of_eventuallyEq heq).contMDiffAt
  exact (contMDiffAt_iff_target.mpr ⟨hP, hus⟩).contMDiffWithinAt

end SteklovLean.FraserSargentEndChartInverse

/-- info: 'SteklovLean.FraserSargentEndChartInverse.exteriorPosition_eq_reading_extChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChartInverse.exteriorPosition_eq_reading_extChart

/-- info: 'SteklovLean.FraserSargentEndChartInverse.chart_symm_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentEndChartInverse.chart_symm_smooth
