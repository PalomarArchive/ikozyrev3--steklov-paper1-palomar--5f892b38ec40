module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryMeasure

@[expose] public section

/-! Ambient-regular boundary parameters lift to genuine C2 manifold curves. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)
  (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
  (hγ : ContDiffOn ℝ ∞ (boundaryPosition S ∘ γ) γ.source)

include hγ

theorem boundaryCurve_contMDiffAt {t : ℝ} (ht : t ∈ γ.source) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun s ↦ (γ s : M)) t := by
  apply (ContMDiffAt.iff_comp_isImmersionAt (f := fun s : ℝ ↦ (γ s : M)) (x := t)
    ((position_isImmersion S).isImmersionAt (γ t : M))).mpr
  refine ⟨continuous_subtype_val.continuousAt.comp (γ.continuousAt ht), ?_⟩
  exact (((hγ t ht).contDiffAt (γ.open_source.mem_nhds ht)).of_le (by simp)).contMDiffAt

theorem boundaryCurve_differential {t : ℝ} (ht : t ∈ γ.source) :
    deriv (boundaryPosition S ∘ γ) t = positionDifferential S (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1) := by
  have hβ := (boundaryCurve_contMDiffAt S γ hγ ht).mdifferentiableAt (by norm_num)
  have hF := S.smooth.mdifferentiable (by simp) (γ t : M)
  have hd := mfderiv_comp_apply t hF hβ (1 : ℝ)
  rw [mfderiv_eq_fderiv (𝕜 := ℝ)] at hd
  exact hd

theorem boundaryCurve_regular {t : ℝ} (ht : t ∈ γ.source)
    (hreg : deriv (boundaryPosition S ∘ γ) t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1 ≠ 0 := by
  intro hz
  apply hreg
  rw [boundaryCurve_differential S γ hγ ht, hz, map_zero]

theorem boundaryCurve_speed {t : ℝ} (ht : t ∈ γ.source) :
    Real.sqrt ((surfaceMetric S).inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1)) =
      ‖deriv (boundaryPosition S ∘ γ) t‖ := by
  rw [surfaceMetric_inner]
  change Real.sqrt (inner ℝ
    (positionDifferential S (γ t) (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1))
    (positionDifferential S (γ t) (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (γ s : M)) t 1))) = _
  rw [← boundaryCurve_differential S γ hγ ht, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem boundaryCurve_normal {t : ℝ} (ht : t ∈ γ.source) :
    (fun s ↦ (show Plane from extChartAt I (γ t : M) (γ s : M)) 0) =ᶠ[𝓝 t]
      (fun _ ↦ (0 : ℝ)) := by
  have hβ := (boundaryCurve_contMDiffAt S γ hγ ht).continuousAt
  have hp : (γ t : M) ∈ (chartAt (EuclideanHalfSpace 2) (γ t : M)).source :=
    mem_chart_source _ _
  filter_upwards [hβ ((chartAt (EuclideanHalfSpace 2) (γ t : M)).open_source.mem_nhds hp)]
    with s hs
  let c : M := γ t
  let q : M := γ s
  change q ∈ (chartAt (EuclideanHalfSpace 2) c).source at hs
  have hfr := (I.isBoundaryPoint_iff_of_mem_atlas (n := 1) (by decide)
    (chart_mem_atlas (EuclideanHalfSpace 2) c) hs).mp (γ s).property
  have hqs : q ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hs
  have hqt := (extChartAt I c).map_source hqs
  have hf : extChartAt I c q ∈ frontier (Set.range I) := by
    refine ⟨subset_closure (extChartAt_target_subset_range c hqt), ?_⟩
    intro hi
    apply hfr.2
    apply mem_interior_iff_mem_nhds.mpr
    have hh := extChartAt_target_mem_nhdsWithin_of_mem hqt
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hh
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hf
  exact hf.symm

end Palomar.Paper1.Bridge
