module

public import SteklovLean.FullChartInteriorCompactCover
public import SteklovLean.FullChartInteriorPartitionCoordinates
public import SteklovLean.ChartBridge
public import SteklovLean.RiemannianFluxRegularity
public import SteklovLean.RiemannianSmoothChartFlux
public import SteklovLean.InteriorPhysicalTest
public import SteklovLean.RiemannianChartPhysicalIntegration
public import SteklovLean.WholeSpaceC1FluxGreen

@[expose] public section

/-!
# Intrinsic Green identity in a genuine interior full chart

An interior compact patch has an ambient cutoff whose whole support lies
strictly inside the valid chart domain.  Multiplying the actual chart
reading and the actual area-weighted inverse metric by this cutoff therefore
gives globally smooth zero extensions on the model vector space.  The
whole-space Green identity can then be applied without an artificial
boundary or an extension of the metric beyond its chart.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicInteriorSmoothGreen

open BoundaryInteriorAtlas ClosableManifold FullChartCompactPartition
open RiemannianChartFlux RiemannianFluxRegularity
open FullChartInteriorPartitionCoordinates

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)
  (P : Patch (M := M) I)

/-- The genuine scalar in the patch chart, localized before extending it by
zero to the whole model vector space. -/
def scalar (u : M → ℝ) (y : E) : ℝ :=
  P.cutoff y * u ((extChartAt I P.centre).symm y)

/-- The genuine area-weighted inverse metric in the patch chart, localized
by the same geometric cutoff. -/
def coefficient (i j : Fin 2) (y : E) : ℝ :=
  P.cutoff y * fluxCoeff I b P.centre i j ((extChartAt I P.centre).symm y)

/-- Localization strictly inside `chartU` makes the scalar chart reading a
globally `C²` zero extension. -/
theorem contDiff_scalar {u : M → ℝ}
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) :
    ContDiff ℝ 2 (scalar I P u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport P.cutoff
  · have hyU : y ∈ chartU I P.centre :=
      hPU (interior_subset (hPsupp hy))
    have hyT : y ∈ (extChartAt I P.centre).target :=
      ChartBridge.chartU_subset_target'' I P.centre hyU
    have hcompWithin : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
        (u ∘ (extChartAt I P.centre).symm) (range I) y :=
      hu.contMDiffAt.comp_contMDiffWithinAt y
        (contMDiffWithinAt_extChartAt_symm_range P.centre hyT)
    have hcomp : ContDiffAt ℝ 2
        (u ∘ (extChartAt I P.centre).symm) y :=
      contMDiffAt_iff_contDiffAt.mp
        (hcompWithin.contMDiffAt (ChartBridge.range_mem_nhds' I hyU))
    exact P.smooth_cutoff.of_le (by norm_num) |>.contDiffAt.mul hcomp
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change P.cutoff z = 0 at hz
    simp only [scalar, hz, zero_mul]

/-- Localization strictly inside `chartU` makes every actual metric flux
coefficient a globally `C¹` zero extension. -/
theorem contDiff_coefficient
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    (i j : Fin 2) : ContDiff ℝ 1 (coefficient I b P i j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport P.cutoff
  · have hyU : y ∈ chartU I P.centre :=
      hPU (interior_subset (hPsupp hy))
    have hflux : ContDiffAt ℝ 1
        ((fluxCoeff I b P.centre i j) ∘
          (extChartAt I P.centre).symm) y :=
      ((regular I b P.centre i j).mono
        (chartU_subset_target I P.centre)).contDiffAt
          ((isOpen_chartU I P.centre).mem_nhds hyU)
    exact P.smooth_cutoff.of_le (by norm_num) |>.contDiffAt.mul hflux
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change P.cutoff z = 0 at hz
    simp only [coefficient, hz, zero_mul]

/-- Both localized objects have compact support, solely from the geometric
patch cutoff. -/
theorem hasCompactSupport_scalar
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer) (u : M → ℝ) :
    HasCompactSupport (scalar I P u) := by
  have hc : HasCompactSupport P.cutoff :=
    P.compact_buffer.of_isClosed_subset (isClosed_tsupport P.cutoff)
      (hPsupp.trans interior_subset)
  exact hc.mul_right

theorem hasCompactSupport_coefficient
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer) (i j : Fin 2) :
    HasCompactSupport (coefficient I b P i j) := by
  have hc : HasCompactSupport P.cutoff :=
    P.compact_buffer.of_isClosed_subset (isClosed_tsupport P.cutoff)
      (hPsupp.trans interior_subset)
  exact hc.mul_right

/-- On a coordinate neighborhood where the patch cutoff is one, the
localized scalar is exactly the ordinary zero-extended chart reading. -/
theorem scalar_eventuallyEq_chartRep {u : M → ℝ} {x : E}
    (hxU : x ∈ chartU I P.centre)
    (hcut : P.cutoff =ᶠ[𝓝 x] 1) :
    scalar I P u =ᶠ[𝓝 x] chartRep I P.centre u := by
  filter_upwards [hcut, (isOpen_chartU I P.centre).mem_nhds hxU] with y hy hyU
  have hy' : P.cutoff y = (1 : ℝ) := by simpa using hy
  rw [scalar, hy', one_mul, ChartBridge.chartRep_eq_of_mem' I P.centre u hyU]

/-- The same plateau recovers the unlocalized intrinsic flux coefficient,
including its germ and hence all derivatives available there. -/
theorem coefficient_eventuallyEq {i j : Fin 2} {x : E}
    (hcut : P.cutoff =ᶠ[𝓝 x] 1) :
    coefficient I b P i j =ᶠ[𝓝 x]
      (fluxCoeff I b P.centre i j) ∘ (extChartAt I P.centre).symm := by
  filter_upwards [hcut] with y hy
  have hy' : P.cutoff y = (1 : ℝ) := by simpa using hy
  change P.cutoff y * _ = _
  rw [hy', one_mul]
  rfl

/-- On a patch plateau the localized first derivative is the genuine chart
derivative of the original scalar. -/
theorem fderiv_scalar_eq_chartRep {u : M → ℝ} {x : E}
    (hxU : x ∈ chartU I P.centre)
    (hcut : P.cutoff =ᶠ[𝓝 x] 1) :
    fderiv ℝ (scalar I P u) x =
      fderiv ℝ (chartRep I P.centre u) x :=
  (scalar_eventuallyEq_chartRep I P hxU hcut).fderiv_eq

/-- On a patch plateau the localized coefficient derivative is the genuine
derivative of the area-weighted inverse metric. -/
theorem fderiv_coefficient_eq {i j : Fin 2} {x : E}
    (hcut : P.cutoff =ᶠ[𝓝 x] 1) :
    fderiv ℝ (coefficient I b P i j) x =
      fderiv ℝ ((fluxCoeff I b P.centre i j) ∘
        (extChartAt I P.centre).symm) x :=
  (coefficient_eventuallyEq I b P hcut).fderiv_eq

/-- Topological support of a subordinate coordinate reading maps back into
the topological support of the original physical scalar. -/
theorem symm_mem_tsupport_of_mem_coordinateWeight_tsupport
    {q : M → ℝ}
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPint : tsupport P.cutoff ⊆ interior P.buffer)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) {x : E}
    (hx : x ∈ tsupport (coordinateWeight I P q)) :
    (extChartAt I P.centre).symm x ∈ tsupport q := by
  have hspec := coordinateWeight_spec I P hPU hPint hq hqsub
  have hxU : x ∈ chartU I P.centre :=
    hPU (interior_subset (hspec.2.2.1 hx))
  by_contra hp
  have hqzero : q =ᶠ[𝓝 ((extChartAt I P.centre).symm x)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hp
  have hsymm : Tendsto (extChartAt I P.centre).symm
      (𝓝 x) (𝓝 ((extChartAt I P.centre).symm x)) :=
    (continuousAt_extChartAt_symm''
      (ChartBridge.chartU_subset_target'' I P.centre hxU)).tendsto
  have hcomp : q ∘ (extChartAt I P.centre).symm =ᶠ[𝓝 x] 0 :=
    hqzero.comp_tendsto hsymm
  have hread : coordinateWeight I P q =ᶠ[𝓝 x]
      q ∘ (extChartAt I P.centre).symm :=
    ChartBridge.chartRep_eventuallyEq' I P.centre q hxU
  exact (notMem_tsupport_iff_eventuallyEq.mpr (hread.trans hcomp)) hx

/-- Every subordinate coordinate partition weight lies on the actual
plateau of its patch cutoff, as a germ rather than only pointwise. -/
theorem cutoff_eventuallyEq_one_on_coordinateWeight_tsupport
    {q : M → ℝ}
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPint : tsupport P.cutoff ⊆ interior P.buffer)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) {x : E}
    (hx : x ∈ tsupport (coordinateWeight I P q)) :
    P.cutoff =ᶠ[𝓝 x] 1 := by
  have hspec := coordinateWeight_spec I P hPU hPint hq hqsub
  have hxU : x ∈ chartU I P.centre :=
    hPU (interior_subset (hspec.2.2.1 hx))
  have hpreg : (extChartAt I P.centre).symm x ∈ P.region :=
    hqsub (symm_mem_tsupport_of_mem_coordinateWeight_tsupport
      I P hPU hPint hq hqsub hx)
  have htarget : (extChartAt I P.centre).target ∈ 𝓝 x :=
    mem_of_superset ((isOpen_chartU I P.centre).mem_nhds hxU)
      (chartU_subset_target I P.centre)
  have hright : extChartAt I P.centre ((extChartAt I P.centre).symm x) = x :=
    (extChartAt I P.centre).right_inv
      (ChartBridge.chartU_subset_target'' I P.centre hxU)
  have htarget' : (extChartAt I P.centre).target ∈
      𝓝 (extChartAt I P.centre ((extChartAt I P.centre).symm x)) := by
    rw [hright]
    exact htarget
  simpa only [hright] using P.cutoff_eventuallyEq_one_at_coord hpreg htarget'

/-- An interior patch whose absolute cutoff support lies in `chartU` has no
physical plateau points on the manifold boundary. -/
theorem region_subset_source_interior
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer) :
    P.region ⊆ (extChartAt I P.centre).source ∩ I.interior M := by
  intro p hp
  have hps : p ∈ (extChartAt I P.centre).source :=
    P.region_subset_source hp
  have hcut : P.cutoff (extChartAt I P.centre p) = 1 := by
    have hone := P.one_on_region hp
    rw [Patch.physical, ChartPush.chartPush_eq_of_mem I P.centre P.cutoff
      (by simpa only [extChartAt_source] using hps)] at hone
    exact hone
  have hyU : extChartAt I P.centre p ∈ chartU I P.centre := by
    apply hPU
    apply interior_subset
    apply hPsupp
    apply subset_tsupport P.cutoff
    change P.cutoff (extChartAt I P.centre p) ≠ 0
    rw [hcut]
    exact one_ne_zero
  exact ⟨hps, (mem_chartU_iff_isInteriorPoint I P.centre p hps).mp hyU⟩

/-- On a subordinate coordinate weight, the expanded localized divergence
bulk is pointwise the actual area density times the intrinsic Laplacian.
This is the second-order locality step needed before measure transport. -/
theorem bulk_mul_coordinateWeight_eq_area_mul_laplacian
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    {u q : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) (x : E) :
    (∑ i, ∑ j,
      (coefficient I b P i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
        fderiv ℝ (coefficient I b P i j) x (b i) *
          fderiv ℝ (scalar I P u) x (b j)) * coordinateWeight I P q x) =
      (RiemannianChartArea.area I b P.centre
          ((extChartAt I P.centre).symm x) *
        RiemannianSmoothChartFlux.laplacianField I u
          ((extChartAt I P.centre).symm x)) * coordinateWeight I P q x := by
  by_cases hx : x ∈ tsupport (coordinateWeight I P q)
  · have hspec := coordinateWeight_spec I P hPU hPsupp hq hqsub
    have hxU : x ∈ chartU I P.centre :=
      hPU (interior_subset (hspec.2.2.1 hx))
    have hcut := cutoff_eventuallyEq_one_on_coordinateWeight_tsupport
      I P hPU hPsupp hq hqsub hx
    have hs := scalar_eventuallyEq_chartRep I P (u := u) hxU hcut
    have hsD (j : Fin 2) :
        (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) =ᶠ[𝓝 x]
          (fun y ↦ fderiv ℝ (chartRep I P.centre u) y (b j)) :=
      hs.fderiv.mono fun _ h ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L (b j)) h
    let LF : Fin 2 → E → ℝ := fun i y ↦ ∑ j,
      coefficient I b P i j y * fderiv ℝ (scalar I P u) y (b j)
    have hLF (i : Fin 2) : LF i =ᶠ[𝓝 x]
        RiemannianSmoothChartFlux.flux I b P.centre u i := by
      filter_upwards [coefficient_eventuallyEq I b P hcut (i := i) (j := 0),
        coefficient_eventuallyEq I b P hcut (i := i) (j := 1),
        hsD 0, hsD 1] with y hA0 hA1 hD0 hD1
      unfold LF RiemannianSmoothChartFlux.flux
      simp only [Fin.sum_univ_two]
      rw [hA0, hA1, hD0, hD1]
      simp only [Function.comp_apply]
    have hLFderiv (i : Fin 2) :
        fderiv ℝ (LF i) x (b i) =
          fderiv ℝ (RiemannianSmoothChartFlux.flux I b P.centre u i) x (b i) :=
      congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) (hLF i).fderiv_eq
    have hA (i j : Fin 2) := contDiff_coefficient I b P hPU hPsupp i j
    have hscalar := contDiff_scalar I P hPU hPsupp hu
    have hsum (i : Fin 2) : fderiv ℝ (LF i) x (b i) = ∑ j,
        (coefficient I b P i j x *
            fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
          fderiv ℝ (coefficient I b P i j) x (b i) *
            fderiv ℝ (scalar I P u) x (b j)) := by
      unfold LF
      have hd (j : Fin 2) : DifferentiableAt ℝ
          (fun y ↦ coefficient I b P i j y *
            fderiv ℝ (scalar I P u) y (b j)) x := by
        have hD : ContDiff ℝ 1
            (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) :=
          (hscalar.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        exact ((hA i j).differentiable (by norm_num)).differentiableAt.mul
          (hD.differentiable (by norm_num)).differentiableAt
      rw [fderiv_fun_sum (u := Finset.univ) (fun j _ ↦ hd j)]
      simp only [sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact WholeSpaceC1FluxGreen.fderiv_flux_component b
        (hA i j) hscalar i j x
    calc
      _ = ∑ i, (∑ j,
          (coefficient I b P i j x *
              fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
            fderiv ℝ (coefficient I b P i j) x (b i) *
              fderiv ℝ (scalar I P u) x (b j))) *
            coordinateWeight I P q x := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
      _ = (∑ i, fderiv ℝ (LF i) x (b i)) * coordinateWeight I P q x := by
        rw [Finset.sum_mul]
        simp_rw [hsum]
      _ = (∑ i, fderiv ℝ
          (RiemannianSmoothChartFlux.flux I b P.centre u i) x (b i)) *
            coordinateWeight I P q x := by
        simp_rw [hLFderiv]
      _ = _ := by
        rw [RiemannianSmoothChartFlux.divergence_eq_area_mul_intrinsicTrace
          I b P.centre hu hxU]
  · have hzero : coordinateWeight I P q x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp only [hzero, mul_zero, Finset.sum_const_zero]

/-- The localized first-order integrand is the genuine Riemannian gradient
pairing at every point of the valid interior chart. -/
theorem energy_coordinateWeight_eq_area_mul_inner_grad
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    {u q : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) {x : E}
    (hxU : x ∈ chartU I P.centre) :
    (∑ i, ∑ j, coefficient I b P i j x *
        fderiv ℝ (scalar I P u) x (b j) *
          fderiv ℝ (coordinateWeight I P q) x (b i)) =
      RiemannianChartArea.area I b P.centre
          ((extChartAt I P.centre).symm x) *
        inner ℝ (ContGrad.grad I u ((extChartAt I P.centre).symm x))
          (ContGrad.grad I q ((extChartAt I P.centre).symm x)) := by
  let p := (extChartAt I P.centre).symm x
  have hp : p ∈ (chartAt H P.centre).source := by
    simpa only [p, extChartAt_source] using
      (extChartAt I P.centre).map_target hxU.1
  have huD (j : Fin 2) :
      fderiv ℝ (chartRep I P.centre u) x (b j) =
        ChartDirectionalDerivative.D I b P.centre j u p := by
    simpa only [p] using InteriorPhysicalTest.derivative_eq
      I P.centre b (hu.of_le (by norm_num)) hxU j
  have hqD (i : Fin 2) :
      fderiv ℝ (coordinateWeight I P q) x (b i) =
        ChartDirectionalDerivative.D I b P.centre i q p := by
    simpa only [coordinateWeight, p] using InteriorPhysicalTest.derivative_eq
      I P.centre b (hq.of_le (by norm_num)) hxU i
  have hmetric := RiemannianChartFlux.covector_grad_eq I b P.centre p hp
    (mvfderiv I u p) q
  rw [ContGrad.mvfderiv_eq_inner_grad] at hmetric
  have hframe (j : Fin 2) :
      mvfderiv I u p (chartFrameFib I P.centre p (b j)) =
        ChartDirectionalDerivative.D I b P.centre j u p := by
    unfold ChartDirectionalDerivative.D ImmersionChartConormal.axis chartFrameFib
    rw [chartFrame_eq_symmL I hp]
    rfl
  have hraw : (∑ i, ∑ j,
      RiemannianChartFlux.fluxCoeff I b P.centre i j p *
        fderiv ℝ (chartRep I P.centre u) x (b j) *
          fderiv ℝ (coordinateWeight I P q) x (b i)) =
      RiemannianChartArea.area I b P.centre p *
        inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p) := by
    simp_rw [huD, hqD, RiemannianChartFlux.fluxCoeff, hframe] at hmetric ⊢
    calc
      _ = RiemannianChartArea.area I b P.centre p *
          (∑ i, ∑ j, (chartGram I b P.centre p)⁻¹ i j *
            ChartDirectionalDerivative.D I b P.centre j u p *
              ChartDirectionalDerivative.D I b P.centre i q p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := congrArg
        (fun r : ℝ ↦ RiemannianChartArea.area I b P.centre p * r) hmetric.symm
  by_cases hx : x ∈ tsupport (coordinateWeight I P q)
  · have hcut := cutoff_eventuallyEq_one_on_coordinateWeight_tsupport
      I P hPU hPsupp hq hqsub hx
    have hs := scalar_eventuallyEq_chartRep I P (u := u) hxU hcut
    have hA (i j : Fin 2) :=
      (coefficient_eventuallyEq I b P hcut (i := i) (j := j)).eq_of_nhds
    have hD (j : Fin 2) := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b j)) hs.fderiv_eq
    simp_rw [hA, Function.comp_apply, hD]
    exact hraw
  · have hDφ : fderiv ℝ (coordinateWeight I P q) x = 0 :=
      fderiv_of_notMem_tsupport ℝ hx
    have hqzero (i : Fin 2) :
        ChartDirectionalDerivative.D I b P.centre i q p = 0 := by
      rw [← hqD i, hDφ]
      rfl
    have hinner : inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p) = 0 := by
      rw [hmetric]
      simp only [hqzero, mul_zero, Finset.sum_const_zero]
    simp only [hDφ, zero_apply, mul_zero, Finset.sum_const_zero]
    change 0 = RiemannianChartArea.area I b P.centre p *
      inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p)
    rw [hinner, mul_zero]

/-- Whole-space Green for the genuine intrinsic metric and scalar localized
in one interior full chart. -/
theorem green_localized (μ : Measure E) [μ.IsAddHaarMeasure]
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let energy : E → ℝ := fun x ↦ ∑ i, ∑ j,
      coefficient I b P i j x * fderiv ℝ (scalar I P u) x (b j) *
        fderiv ℝ φ x (b i)
    let bulk : E → ℝ := fun x ↦ ∑ i, ∑ j,
      (coefficient I b P i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
        fderiv ℝ (coefficient I b P i j) x (b i) *
          fderiv ℝ (scalar I P u) x (b j)) * φ x
    Integrable energy μ ∧ Integrable bulk μ ∧
      (∫ x, energy x ∂μ) = -∫ x, bulk x ∂μ := by
  exact WholeSpaceC1FluxGreen.green μ b
    (fun i j ↦ contDiff_coefficient I b P hPU hPsupp i j)
    (contDiff_scalar I P hPU hPsupp hu) hφ hφc

/-- The local Green identity is directly available for every genuine smooth
physical partition weight subordinate to the patch region.  The result also
records the germ-level plateau needed to erase both localizers in the next
physical-integral assembly step. -/
theorem green_localized_coordinateWeight (μ : Measure E) [μ.IsAddHaarMeasure]
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    {u q : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) :
    let φ := coordinateWeight I P q
    let energy : E → ℝ := fun x ↦ ∑ i, ∑ j,
      coefficient I b P i j x * fderiv ℝ (scalar I P u) x (b j) *
        fderiv ℝ φ x (b i)
    let bulk : E → ℝ := fun x ↦ ∑ i, ∑ j,
      (coefficient I b P i j x *
          fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
        fderiv ℝ (coefficient I b P i j) x (b i) *
          fderiv ℝ (scalar I P u) x (b j)) * φ x
    (∀ x ∈ tsupport φ, P.cutoff =ᶠ[𝓝 x] 1) ∧
      Integrable energy μ ∧ Integrable bulk μ ∧
        (∫ x, energy x ∂μ) = -∫ x, bulk x ∂μ := by
  dsimp only
  have hs := coordinateWeight_spec I P hPU hPsupp hq hqsub
  refine ⟨fun x hx ↦
    cutoff_eventuallyEq_one_on_coordinateWeight_tsupport
      I P hPU hPsupp hq hqsub hx, ?_⟩
  exact green_localized I b P μ hPU hPsupp hu hs.1 hs.2.1

/-- Genuine physical Green identity for one smooth compact test subordinate
to an interior patch.  Both pairings are integrable on the whole manifold;
the chart restrictions disappear because the physical test and its gradient
vanish off the chart source. -/
theorem physical_green (μ : Measure E) [μ.IsAddHaarMeasure]
    (hPU : P.buffer ⊆ chartU I P.centre)
    (hPsupp : tsupport P.cutoff ⊆ interior P.buffer)
    {u q : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) 1 q)
    (hqsub : tsupport q ⊆ P.region) :
    let rm := Pointwise.riemannianMeasure I μ b
    let energyPhysical : M → ℝ := fun p ↦
      inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p)
    let bulkPhysical : M → ℝ := fun p ↦
      RiemannianSmoothChartFlux.laplacianField I u p * q p
    Integrable energyPhysical rm ∧ Integrable bulkPhysical rm ∧
      (∫ p, energyPhysical p ∂rm) = -∫ p, bulkPhysical p ∂rm := by
  dsimp only
  let φ : E → ℝ := coordinateWeight I P q
  let energy : E → ℝ := fun x ↦ ∑ i, ∑ j,
    coefficient I b P i j x * fderiv ℝ (scalar I P u) x (b j) *
      fderiv ℝ φ x (b i)
  let bulk : E → ℝ := fun x ↦ ∑ i, ∑ j,
    (coefficient I b P i j x *
        fderiv ℝ (fun y ↦ fderiv ℝ (scalar I P u) y (b j)) x (b i) +
      fderiv ℝ (coefficient I b P i j) x (b i) *
        fderiv ℝ (scalar I P u) x (b j)) * φ x
  let energyPhysical : M → ℝ := fun p ↦
    inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p)
  let bulkPhysical : M → ℝ := fun p ↦
    RiemannianSmoothChartFlux.laplacianField I u p * q p
  let rm : Measure M := Pointwise.riemannianMeasure I μ b
  have hspec := coordinateWeight_spec I P hPU hPsupp hq hqsub
  have hgreen := green_localized_coordinateWeight I b P μ hPU hPsupp
    hu hq hqsub
  have hqgeom : tsupport q ⊆
      (extChartAt I P.centre).source ∩ I.interior M :=
    hqsub.trans (region_subset_source_interior I P hPU hPsupp)
  have hφU : tsupport φ ⊆ chartU I P.centre := by
    exact hspec.2.2.1.trans (interior_subset.trans hPU)
  have hφT : tsupport φ ⊆ (extChartAt I P.centre).target :=
    hφU.trans (chartU_subset_target I P.centre)
  have henergyZero : ∀ x, x ∉ (extChartAt I P.centre).target → energy x = 0 := by
    intro x hx
    have hxt : x ∉ tsupport φ := fun ht ↦ hx (hφT ht)
    have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
    simp only [energy, hd, zero_apply, mul_zero, Finset.sum_const_zero]
  have hbulkZero : ∀ x, x ∉ (extChartAt I P.centre).target → bulk x = 0 := by
    intro x hx
    have hxt : x ∉ tsupport φ := fun ht ↦ hx (hφT ht)
    have hz : φ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxt).eq_of_nhds
    simp only [bulk, hz, mul_zero, Finset.sum_const_zero]
  have henergyAE : energy =ᵐ[μ.restrict (extChartAt I P.centre).target]
      (fun x ↦ RiemannianChartArea.area I b P.centre
          ((extChartAt I P.centre).symm x) *
        energyPhysical ((extChartAt I P.centre).symm x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target P.centre)]
      with x hx
    by_cases hxU : x ∈ chartU I P.centre
    · simpa only [energy, energyPhysical] using
        energy_coordinateWeight_eq_area_mul_inner_grad
          I b P hPU hPsupp hu hq hqsub hxU
    ·
      have hxt : x ∉ tsupport φ := fun ht ↦ hxU (hφU ht)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      have hpnot : (extChartAt I P.centre).symm x ∉ tsupport q := by
        intro hpq
        have hi := (mem_chartU_iff_isInteriorPoint I P.centre _ (hqgeom hpq).1).mpr
          (hqgeom hpq).2
        rw [(extChartAt I P.centre).right_inv hx] at hi
        exact hxU hi
      have hg : ContGrad.grad I q ((extChartAt I P.centre).symm x) = 0 :=
        ContGrad.grad_eq_zero_of_notMem_tsupport I hpnot
      change (∑ i, ∑ j, coefficient I b P i j x *
          fderiv ℝ (scalar I P u) x (b j) * fderiv ℝ φ x (b i)) =
        RiemannianChartArea.area I b P.centre
            ((extChartAt I P.centre).symm x) *
          inner ℝ (ContGrad.grad I u ((extChartAt I P.centre).symm x))
            (ContGrad.grad I q ((extChartAt I P.centre).symm x))
      simp only [hd, zero_apply, mul_zero, Finset.sum_const_zero,
        hg, inner_zero_right]
  have hbulkAE : bulk =ᵐ[μ.restrict (extChartAt I P.centre).target]
      (fun x ↦ RiemannianChartArea.area I b P.centre
          ((extChartAt I P.centre).symm x) *
        bulkPhysical ((extChartAt I P.centre).symm x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target P.centre)]
      with x hx
    have hb := bulk_mul_coordinateWeight_eq_area_mul_laplacian
      I b P hPU hPsupp hu hq hqsub x
    have hread := InteriorPhysicalTest.read_eq_on_target
      I P.centre hqgeom hx
    have hread' : coordinateWeight I P q x =
        q ((extChartAt I P.centre).symm x) := by
      change chartRep I P.centre q x = _
      simpa only [Function.comp_apply] using hread
    dsimp only [bulk, bulkPhysical, φ] at hb ⊢
    rw [hb, hread']
    ring
  have hEtransport := RiemannianChartPhysicalIntegration.integrable_integral_area
    I P.centre μ b energyPhysical
  have hBtransport := RiemannianChartPhysicalIntegration.integrable_integral_area
    I P.centre μ b bulkPhysical
  have hEcoord : Integrable energy μ := by
    simpa only [energy, bulk, φ] using hgreen.2.1
  have hBcoord : Integrable bulk μ := by
    simpa only [energy, bulk, φ] using hgreen.2.2.1
  have hEphysOn : Integrable energyPhysical
      (rm.restrict (chartAt H P.centre).source) := by
    apply hEtransport.1.mpr
    exact (hEcoord.mono_measure Measure.restrict_le_self).congr henergyAE
  have hBphysOn : Integrable bulkPhysical
      (rm.restrict (chartAt H P.centre).source) := by
    apply hBtransport.1.mpr
    exact (hBcoord.mono_measure Measure.restrict_le_self).congr hbulkAE
  have hEphysZero : ∀ p, p ∉ (chartAt H P.centre).source → energyPhysical p = 0 := by
    intro p hp
    have hpq : p ∉ tsupport q := fun ht ↦ hp (by
      simpa only [extChartAt_source] using (hqgeom ht).1)
    change inner ℝ (ContGrad.grad I u p) (ContGrad.grad I q p) = 0
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hpq, inner_zero_right]
  have hBphysZero : ∀ p, p ∉ (chartAt H P.centre).source → bulkPhysical p = 0 := by
    intro p hp
    have hqzero : q p = 0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hp (by
      simpa only [extChartAt_source] using (hqgeom ht).1))
    change RiemannianSmoothChartFlux.laplacianField I u p * q p = 0
    rw [hqzero, mul_zero]
  have hEint : (∫ p, energyPhysical p ∂rm) = ∫ x, energy x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hEphysZero).symm.trans
      (hEtransport.2.trans ((integral_congr_ae henergyAE).symm.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero henergyZero)))
  have hBint : (∫ p, bulkPhysical p ∂rm) = ∫ x, bulk x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hBphysZero).symm.trans
      (hBtransport.2.trans ((integral_congr_ae hbulkAE).symm.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hbulkZero)))
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero hEphysOn hEphysZero,
    IntegrableOn.integrable_of_forall_notMem_eq_zero hBphysOn hBphysZero, ?_⟩
  exact hEint.trans (hgreen.2.2.2.trans (congrArg Neg.neg hBint.symm))

end SteklovLean.FullChartIntrinsicInteriorSmoothGreen

section AxiomCheck

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.contDiff_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.contDiff_scalar

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.contDiff_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.contDiff_coefficient

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.green_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.green_localized

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.cutoff_eventuallyEq_one_on_coordinateWeight_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.cutoff_eventuallyEq_one_on_coordinateWeight_tsupport

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.green_localized_coordinateWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.green_localized_coordinateWeight

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.region_subset_source_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.region_subset_source_interior

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.bulk_mul_coordinateWeight_eq_area_mul_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.bulk_mul_coordinateWeight_eq_area_mul_laplacian

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.energy_coordinateWeight_eq_area_mul_inner_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.energy_coordinateWeight_eq_area_mul_inner_grad

/-- info: 'SteklovLean.FullChartIntrinsicInteriorSmoothGreen.physical_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicInteriorSmoothGreen.physical_green

end AxiomCheck
