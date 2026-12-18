module

public import SteklovLean.FullChartIntrinsicFiniteGreen
public import SteklovLean.FullChartPoissonFiniteTrace
public import SteklovLean.FullChartPoissonPhysicalFirstLimit
public import SteklovLean.RiemannianPoissonFiniteFamilyEstimate
public import SteklovLean.RiemannianPoissonW22W12Bridge
public import SteklovLean.RiemannianCompatiblePhysicalLaplacian

@[expose] public section

/-! # Global intrinsic Green identity for finite Poisson sums

The finite plateau Poisson scalar is globally `C²`, so the finite physical
Green assembly applies to it directly.  The patches used to localize the
test are deliberately independent of the boundary patches used to construct
the Poisson scalar.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.FullChartIntrinsicFinitePoissonGreen

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartPoissonFiniteTrace
open FullChartIntrinsicFiniteGreen FiniteCircleSobolevSynthesis
open RiemannianPoissonFiniteFamilyEstimate
open FullChartAffineWeakJet
open FullChartPoissonPhysicalFirstLimit

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "rm" => FullChartIntrinsicFiniteGreen.intrinsicMeasure e

private theorem grad_congr {f g : M → ℝ} {p : M}
    (h : f =ᶠ[𝓝 p] g) : ContGrad.grad I f p = ContGrad.grad I g p := by
  have hmv : mvfderiv I f p = mvfderiv I g p := by
    unfold mvfderiv
    rw [h.mfderiv_eq, h.self_of_nhds]
    rfl
  apply ext_inner_right ℝ
  intro w
  rw [← ContGrad.mvfderiv_eq_inner_grad I f p w,
    ← ContGrad.mvfderiv_eq_inner_grad I g p w, hmv]

/-- The classical intrinsic Laplacian vanishes off the topological support
of a `C²` scalar. -/
theorem laplacianField_eq_zero_of_notMem_tsupport
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u) {p : M}
    (hp : p ∉ tsupport u) :
    RiemannianSmoothChartFlux.laplacianField I u p = 0 := by
  have hg := (ContGrad.contMDiff_grad_of_contMDiff_two I hu p).mdifferentiableAt
    one_ne_zero
  have hh := CovariantHessian.hessian_eq_zero_of_notMem_tsupport I
    (RiemannianLeviCivita.connection (M := M) I) hg hp
  unfold RiemannianSmoothChartFlux.laplacianField
  unfold RiemannianChartHessian.hessianField
  rw [hh]
  simp [IntrinsicHessianTrace.intrinsicTrace,
    IntrinsicHessianTrace.rieszEndomorphism]

/-- The completed intrinsic Laplacian reads the classical metric Laplacian
on every embedded finite Poisson carrier.  Its native measure becomes the
physical area measure by
`RiemannianCompatiblePhysicalLaplacian.unit_measure`. -/
theorem laplacian_familyCompletion_ae
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    ((show Lp ℝ 2
        (MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)) from
      RiemannianCompatibleWeakW22.laplacian
        I mu b (fun _ : M ↦ 1) 0 hE (C.fullAtlas I)
        (RiemannianPoissonFiniteFamilyEstimate.familyCompletion
          e mu C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ by norm_num)
          P Q R a ha scale g N)) : M → ℝ) =ᵐ[
        MS.mu0 I mu b (fun _ : M ↦ 1) (0 + 2)]
      RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) := by
  have htrace := traceToW02_familyCarrier_ae
    e mu C (fun _ : M ↦ 1) 0 hE
    continuous_const (fun _ ↦ by norm_num)
    P Q R a ha scale g N
  simpa only [RiemannianPoissonFiniteFamilyEstimate.familyCompletion,
    RiemannianCompatibleWeakW22.laplacian_coe] using htrace

/-- Every finite plateau Poisson sum satisfies the global physical
Dirichlet Green identity against a `C¹` zero-boundary test whose support has
an arbitrary finite patch cover. -/
theorem green_finitePoissonScalar_zeroBoundary
    {r s : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (S : Fin s → Patch I C)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0)
    (hcover : ∀ p ∈ tsupport f, ∃ i, p ∈ (S i).region) :
    Integrable (fun p ↦ inner ℝ
      (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
      (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I
      (finitePoissonScalar e C P Q R a ha scale g N) p * f p) rm ∧
    (∫ p, inner ℝ
        (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p ∂rm := by
  exact finite_green_zeroBoundary e C S
    (finitePoissonScalar_contMDiff e C P Q R a ha scale g N)
    hf hfzero hcover

/-- The finite Poisson scalar satisfies Green's identity against every
`C¹` zero-boundary test.  No cover of the test support is needed: the
solution itself is supported in the finite union of its construction
patches, and all two integrands vanish off that union. -/
theorem green_finitePoissonScalar_zeroBoundary_global
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hfzero : ∀ p, ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → f p = 0) :
    Integrable (fun p ↦ inner ℝ
      (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
      (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I
      (finitePoissonScalar e C P Q R a ha scale g N) p * f p) rm ∧
    (∫ p, inner ℝ
        (ContGrad.grad I (finitePoissonScalar e C P Q R a ha scale g N) p)
        (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I
        (finitePoissonScalar e C P Q R a ha scale g N) p * f p ∂rm := by
  classical
  let u : M → ℝ := finitePoissonScalar e C P Q R a ha scale g N
  let K : Set M := tsupport u
  let U : Set M := ⋃ i, (P i).region
  have hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u :=
    finitePoissonScalar_contMDiff e C P Q R a ha scale g N
  have hK : IsCompact K :=
    finitePoissonScalar_compactSupport e C P Q R a ha scale g N
  have hU : IsOpen U := isOpen_iUnion (fun i ↦ (P i).open_region)
  have hKU : K ⊆ U :=
    finitePoissonScalar_tsupport_region e C P Q R a ha scale g N
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    ((𝓡∂ 2).transContinuousLinearEquiv e).locallyCompactSpace
  letI : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχone, hχzero, _hχbounds⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
      hK.isClosed hKL
  have hχL : tsupport (χ : M → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro p hp
    by_contra hpL
    exact hp (hχzero p hpL)
  let fχ : M → ℝ := fun p ↦ χ p * f p
  have hfχ : ContMDiff I 𝓘(ℝ, ℝ) 1 fχ :=
    (χ.contMDiff.of_le (by norm_num)).mul hf
  have hfχzero : ∀ p,
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p → fχ p = 0 := by
    intro p hp
    simp only [fχ, hfzero p hp, mul_zero]
  have hfχcover : ∀ p ∈ tsupport fχ, ∃ i, p ∈ (P i).region := by
    intro p hp
    have hpU : p ∈ U := hLU (hχL (tsupport_mul_subset_left hp))
    exact mem_iUnion.mp hpU
  have hgreen := finite_green_zeroBoundary e C P hu hfχ hfχzero hfχcover
  have henergy :
      (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I fχ p)) =
      (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) := by
    funext p
    by_cases hp : p ∈ K
    · have he : fχ =ᶠ[𝓝 p] f := by
        filter_upwards [eventually_nhdsSet_iff_forall.mp hχone p hp] with q hq
        simp only [fχ, hq, one_mul]
      rw [grad_congr e he]
    · rw [ContGrad.grad_eq_zero_of_notMem_tsupport I hp]
      simp
  have hlap :
      (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * fχ p) =
      (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) := by
    funext p
    by_cases hp : p ∈ K
    · have hχp := (eventually_nhdsSet_iff_forall.mp hχone p hp).self_of_nhds
      simp only [fχ, hχp, one_mul]
    · rw [laplacianField_eq_zero_of_notMem_tsupport e hu hp]
      simp
  change
    Integrable (fun p ↦ inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p)) rm ∧
    Integrable (fun p ↦ RiemannianSmoothChartFlux.laplacianField I u p * f p) rm ∧
    (∫ p, inner ℝ (ContGrad.grad I u p) (ContGrad.grad I f p) ∂rm) =
      -∫ p, RiemannianSmoothChartFlux.laplacianField I u p * f p ∂rm
  simpa only [henergy, hlap] using hgreen

end SteklovLean.FullChartIntrinsicFinitePoissonGreen

/-- info: 'SteklovLean.FullChartIntrinsicFinitePoissonGreen.laplacian_familyCompletion_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicFinitePoissonGreen.laplacian_familyCompletion_ae

/-- info: 'SteklovLean.FullChartIntrinsicFinitePoissonGreen.green_finitePoissonScalar_zeroBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicFinitePoissonGreen.green_finitePoissonScalar_zeroBoundary

/-- info: 'SteklovLean.FullChartIntrinsicFinitePoissonGreen.green_finitePoissonScalar_zeroBoundary_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartIntrinsicFinitePoissonGreen.green_finitePoissonScalar_zeroBoundary_global
