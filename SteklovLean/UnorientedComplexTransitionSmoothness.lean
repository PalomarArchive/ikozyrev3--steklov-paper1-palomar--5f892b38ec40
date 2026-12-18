module

public import SteklovLean.ConnectedConformalOrientation
public import SteklovLean.OpenSubtypeComplexCharts
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

@[expose] public section

/-! Real smoothness of analytic or conjugate-analytic coordinate transitions. -/
noncomputable section
set_option autoImplicit false
open Set Manifold
open scoped ContDiff Topology
namespace SteklovLean.UnorientedComplexTransitionSmoothness

/-- Both possible complex orientations give real smoothness on the same domain. -/
theorem real_smooth {f : ℂ → ℂ} {V : Set ℂ}
    (ha : AnalyticOnNhd ℂ f V ∨
      AnalyticOnNhd ℂ (f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    ContDiffOn ℝ ∞ f V := by
  rcases ha with ha | ha
  · exact ha.contDiffOn_of_completeSpace.restrict_scalars ℝ
  · have hg : ContDiffOn ℝ ∞ (f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V) :=
      ha.contDiffOn_of_completeSpace.restrict_scalars ℝ
    have hh := hg.comp Complex.conjCLE.contDiff.contDiffOn
      (show MapsTo (starRingEnd ℂ) V ((starRingEnd ℂ) ⁻¹' V) from
        fun z hz ↦ by simpa using hz)
    simpa only [Function.comp_def, Complex.conjCLE_apply, RingHom.coe_coe, Complex.conj_conj] using hh

/-- The orientation may differ between components of an overlap. Local choices
still produce a smooth real transition on the entire original open overlap. -/
theorem real_smooth_of_connected_domains {f : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (ha : ∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ W →
      AnalyticOnNhd ℂ f V ∨
        AnalyticOnNhd ℂ (f ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V)) :
    ContDiffOn ℝ ∞ f W := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  refine ⟨connectedComponentIn W z, hW.connectedComponentIn,
    mem_connectedComponentIn hz, ?_⟩
  exact (real_smooth (ha _ hW.connectedComponentIn isPreconnected_connectedComponentIn
    (connectedComponentIn_subset W z))).mono inter_subset_right

/-- Smoothness for the genuine restricted chart system, on its existing topology. -/
theorem subtype_isManifold {M : Type*} [TopologicalSpace M]
    (U : TopologicalSpace.Opens M) (p : U → OpenPartialHomeomorph M ℂ)
    (hpoint : ∀ x : U, x.val ∈ (p x).source)
    (ha : ∀ (x y : U) (V : Set ℂ), IsOpen V → IsPreconnected V →
      V ⊆ (OpenSubtypeComplexCharts.chart U p x).target ∩
        (OpenSubtypeComplexCharts.chart U p x).symm ⁻¹'
          (OpenSubtypeComplexCharts.chart U p y).source →
      AnalyticOnNhd ℂ ((OpenSubtypeComplexCharts.chart U p y) ∘
        (OpenSubtypeComplexCharts.chart U p x).symm) V ∨
      AnalyticOnNhd ℂ (((OpenSubtypeComplexCharts.chart U p y) ∘
        (OpenSubtypeComplexCharts.chart U p x).symm) ∘ starRingEnd ℂ)
          ((starRingEnd ℂ) ⁻¹' V)) :
    letI := OpenSubtypeComplexCharts.chartedSpace U p hpoint
    IsManifold 𝓘(ℝ,ℂ) ∞ U := by
  letI := OpenSubtypeComplexCharts.chartedSpace U p hpoint
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  simpa only [mfld_simps] using
    real_smooth_of_connected_domains
      ((OpenSubtypeComplexCharts.chart U p x).symm.trans
        (OpenSubtypeComplexCharts.chart U p y)).open_source (ha x y)

end SteklovLean.UnorientedComplexTransitionSmoothness
/-- info: 'SteklovLean.UnorientedComplexTransitionSmoothness.real_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.UnorientedComplexTransitionSmoothness.real_smooth
/-- info: 'SteklovLean.UnorientedComplexTransitionSmoothness.real_smooth_of_connected_domains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.UnorientedComplexTransitionSmoothness.real_smooth_of_connected_domains

/-- info: 'SteklovLean.UnorientedComplexTransitionSmoothness.subtype_isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.UnorientedComplexTransitionSmoothness.subtype_isManifold
