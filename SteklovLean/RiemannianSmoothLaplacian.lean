module

public import SteklovLean.RiemannianSmoothFluxRegularity
public import SteklovLean.RiemannianSmoothChartFlux
public import SteklovLean.ChartDirectionalDerivative
public import SteklovLean.ConformalBoundarySmoothReduction

@[expose] public section

/-! # Smooth physical Laplacians, including the boundary

Use the intrinsic directional derivative in the actual chart frame.
The normalized divergence of the physical flux is smooth on the chart
source; this avoids assuming a smooth extension of the metric across the
boundary.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianSmoothLaplacian

open ChartDirectionalDerivative RiemannianChartFlux RiemannianChartArea

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

/-- Differentiation in the actual chart frame preserves smoothness on an
open physical domain, also at manifold-boundary points. -/
theorem contMDiffOn_directional
    {U : Set M} (hU : IsOpen U) (hUc : U ⊆ (chartAt H c).source)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (i : Fin 2) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (D I b c i f) U := by
  let τ := trivializationAt E (TangentSpace I) c
  let frame := RiemannianGradient.frame τ b i
  have htm := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  intro p hp
  have hframe : ContMDiffAt I I.tangent ∞
      (fun y ↦ (frame y : TangentBundle I M)) p :=
    RiemannianGradient.contMDiffAt_frame_of_mem τ b I (hUc hp) i
  have hcomp := (htm (frame p : TangentBundle I M) hp).comp p
    hframe.contMDiffWithinAt (fun y hy ↦ hy)
  have hsnd := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)
  have hd := hsnd.contMDiffAt.comp_contMDiffWithinAt p hcomp
  apply ContMDiffAt.contMDiffWithinAt
  apply (hd.contMDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hp] with y hy
  change mvfderiv I f y (frame y) =
    mfderivWithin I 𝓘(ℝ, ℝ) f U y (frame y)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hy)]
  rfl

variable [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]

/-- The physical area-weighted flux, defined also at boundary points. -/
def physicalFlux (f : M → ℝ) (i : Fin 2) (p : M) : ℝ :=
  ∑ j, fluxCoeff I b c i j p * D I b c j f p

/-- The local divergence divided by the genuine metric area density. -/
def localLaplacian (f : M → ℝ) (p : M) : ℝ :=
  (∑ i, D I b c i (physicalFlux I b c f i) p) / area I b c p

theorem contMDiffOn_physicalFlux {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (i : Fin 2) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (physicalFlux I b c f i) (chartAt H c).source := by
  have hD (j : Fin 2) := contMDiffOn_directional I b c
    (chartAt H c).open_source (Subset.refl _) hf.contMDiffOn j
  intro p hp
  apply ContMDiffWithinAt.sum
  intro j _
  exact (RiemannianSmoothFluxRegularity.contMDiffAt_fluxCoeff_top
    I b c p hp i j).contMDiffWithinAt.mul (hD j p hp)

theorem contMDiffOn_localLaplacian {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (localLaplacian I b c f) (chartAt H c).source := by
  have hD (i : Fin 2) := contMDiffOn_directional I b c
    (chartAt H c).open_source (Subset.refl _) (contMDiffOn_physicalFlux I b c hf i) i
  intro p hp
  exact (ContMDiffWithinAt.sum (fun i _ ↦ hD i p hp)).div₀
    (RiemannianSmoothFluxRegularity.contMDiffAt_area_top I b c p hp).contMDiffWithinAt
    (area_pos I b c p hp).ne'

/-- The physical first jet agrees with the ordinary chart flux in the
interior; at the boundary it continues to use the manifold derivative. -/
theorem physicalFlux_eq_chartFlux {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {z : E}
    (hz : z ∈ ClosableManifold.chartU I c) (i : Fin 2) :
    physicalFlux I b c f i ((extChartAt I c).symm z) =
      RiemannianSmoothChartFlux.flux I b c f i z := by
  have hp : (extChartAt I c).symm z ∈ (chartAt H c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
  unfold physicalFlux RiemannianSmoothChartFlux.flux
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
    (hf.mdifferentiable (by simp) _) j,
    (extChartAt I c).right_inv hz.1,
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2),
    ClosableManifold.fderiv_chartRep I c _ hz]

/-- The normalized physical divergence is the actual intrinsic Laplacian
at every interior point of the chart. -/
theorem localLaplacian_eq_on_interior {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : p ∈ (chartAt H c).source) (hpI : I.IsInteriorPoint p) :
    localLaplacian I b c f p = RiemannianSmoothChartFlux.laplacianField I f p := by
  let z := extChartAt I c p
  have hpS : p ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hp
  have hz : z ∈ ClosableManifold.chartU I c :=
    (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c p hpS).mpr hpI
  have hd (i : Fin 2) : D I b c i (physicalFlux I b c f i) p =
      fderiv ℝ (RiemannianSmoothChartFlux.flux I b c f i) z (b i) := by
    rw [ChartDirectionalDerivative.eq_fderivWithin I b c hp
      ((((contMDiffOn_physicalFlux I b c hf i) p hp).contMDiffAt
        ((chartAt H c).open_source.mem_nhds hp)).mdifferentiableAt (by simp)) i,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.2)]
    have heq : physicalFlux I b c f i ∘ (extChartAt I c).symm =ᶠ[𝓝 z]
        RiemannianSmoothChartFlux.flux I b c f i := by
      filter_upwards [(ClosableManifold.isOpen_chartU I c).mem_nhds hz] with y hy
      exact physicalFlux_eq_chartFlux I b c hf hy i
    exact congrArg (fun A : E →L[ℝ] ℝ ↦ A (b i)) heq.fderiv_eq
  unfold localLaplacian
  simp_rw [hd]
  rw [RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace I b c
    (hf.of_le (by simp)) hz, (extChartAt I c).left_inv hpS]
  exact mul_div_cancel_left₀ _ (area_pos I b c p hp).ne'

/-- The intrinsic Laplacian is continuous without any higher-order
regularity assumption on the selected Levi-Civita connection. -/
theorem continuous_laplacianField {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
    Continuous (RiemannianSmoothChartFlux.laplacianField I f) := by
  have heq : RiemannianSmoothChartFlux.laplacianField I f =
      CovariantHessian.laplacian I (RiemannianLeviCivita.connection (M := M) I) f :=
    funext (RiemannianCoordinateLaplacian.laplacianField_eq_covariantLaplacian I hf)
  rw [heq]
  exact CovariantHessian.laplacian_continuous I _
    (RiemannianLeviCivita.connection_contMDiff_zero I)
    (ContGrad.contMDiff_grad_of_contMDiff_two I hf)

/-- Density of the physical interior extends the divergence identity to
the boundary, where both sides are continuous in the actual metric. -/
theorem localLaplacian_eq_on_source {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    EqOn (localLaplacian I b c f) (RiemannianSmoothChartFlux.laplacianField I f)
      (chartAt H c).source := by
  have heq : EqOn (localLaplacian I b c f)
      (RiemannianSmoothChartFlux.laplacianField I f)
      (I.interior M ∩ (chartAt H c).source) :=
    fun _ hp ↦ localLaplacian_eq_on_interior I b c hf hp.2 hp.1
  exact heq.of_subset_closure
    (contMDiffOn_localLaplacian I b c hf).continuousOn
    (continuous_laplacianField I (hf.of_le (by simp))).continuousOn
    inter_subset_right
    (by
      simpa only [inter_comm] using
        ((BoundaryConstantNeighborhood.dense_interior (M := M) I b.addHaar b).open_subset_closure_inter
          (chartAt H c).open_source))

include b in
/-- Smoothness of the actual Laplace-Beltrami operator on a smooth scalar
for an arbitrary smooth intrinsic metric, including all boundary points. -/
theorem contMDiff_laplacianField {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (RiemannianSmoothChartFlux.laplacianField I f) := by
  intro p
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  have hlocal := ((contMDiffOn_localLaplacian I b p hf) p hp).contMDiffAt
    ((chartAt H p).open_source.mem_nhds hp)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(chartAt H p).open_source.mem_nhds hp] with y hy
  exact (localLaplacian_eq_on_source I b p hf hy).symm

end SteklovLean.RiemannianSmoothLaplacian

/-- info: 'SteklovLean.RiemannianSmoothLaplacian.contMDiffOn_directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothLaplacian.contMDiffOn_directional

/-- info: 'SteklovLean.RiemannianSmoothLaplacian.localLaplacian_eq_on_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothLaplacian.localLaplacian_eq_on_source

/-- info: 'SteklovLean.RiemannianSmoothLaplacian.contMDiff_laplacianField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothLaplacian.contMDiff_laplacianField
