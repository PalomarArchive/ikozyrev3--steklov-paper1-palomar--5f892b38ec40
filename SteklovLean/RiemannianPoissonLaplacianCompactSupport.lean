module

public import SteklovLean.FullChartIntrinsicFinitePoissonGreen
public import SteklovLean.FullChartBoundaryFinitePeetreAssembly
public import SteklovLean.RiemannianPoissonW22W12Bridge
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-! # Compact support of the intrinsic Poisson limit Laplacian

Every finite collar is supported in one fixed finite union of compact chart
buffers.  Strong `L²` convergence of the completed intrinsic Laplacians
passes that common support property to the `W²,²` completion limit.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonLaplacianCompactSupport

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartPoissonFiniteTrace
open FullChartPoissonPhysicalFirstLimit FiniteCircleSobolevSynthesis
open FullChartAffineWeakJet RiemannianPoissonFiniteFamilyEstimate
open RiemannianPoissonW22W12Bridge
open FullChartBoundaryFinitePeetreAssembly
open InvariantWeakW22CompactW12Restriction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
local notation "dμ₂" => MS.mu0 (M := M) (I e) mu (b e) (fun _ : M ↦ 1) (0 + 2)
local notation "K" => finiteBoundaryCompactRegion e C P

/-- Every construction region of the finite Poisson family lies in the fixed
finite union of compact chart buffers. -/
theorem region_subset_compactRegion (i : Fin r) :
    (P i).region ⊆ (K).carrier := by
  intro p hp
  apply CompactRegion.subset_finiteUnion
    (fun j ↦ boundaryChartCompactRegion e C P j) i
  change p ∈ (extChartAt (I e) (C.centres (P i).chartIndex)).symm '' (P i).buffer
  have hpcore : p ∈ (P i).core := (P i).region_subset_core hp
  have hps : p ∈ (extChartAt (I e) (C.centres (P i).chartIndex)).source :=
    (P i).core_subset_source hpcore
  refine ⟨extChartAt (I e) (C.centres (P i).chartIndex) p, ?_, ?_⟩
  · exact (P i).model_image_core_subset_buffer ⟨p, hpcore, rfl⟩
  · exact (extChartAt (I e) (C.centres (P i).chartIndex)).left_inv hps

/-- The physical Laplacian of every finite Poisson collar vanishes almost
everywhere outside the same compact chart-buffer union. -/
theorem finite_laplacianField_zero_off
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (p : M) (hp : p ∉ (K).carrier) :
    RiemannianSmoothChartFlux.laplacianField (I e)
      (finitePoissonScalar e C P Q R a ha scale g N) p = 0 := by
  apply _root_.SteklovLean.FullChartIntrinsicFinitePoissonGreen.laplacianField_eq_zero_of_notMem_tsupport e
    (finitePoissonScalar_contMDiff e C P Q R a ha scale g N)
  intro hps
  obtain ⟨i, hi⟩ :=
    Set.mem_iUnion.mp (finitePoissonScalar_tsupport_region
      e C P Q R a ha scale g N hps)
  exact hp (region_subset_compactRegion e C P i hi)

/-- The completed intrinsic Laplacian of every finite Poisson collar vanishes almost
everywhere outside the same compact chart-buffer union. -/
theorem finite_laplacian_ae_zero_off
    (hE : Module.finrank ℝ E = 2)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) :
    let L := RiemannianCompatibleWeakW22.laplacian
      (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))
        (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one)
          P Q R a ha scale g N)
    ∀ᵐ p ∂dμ₂, p ∉ (K).carrier →
      ((show Lp ℝ 2 dμ₂ from L) : M → ℝ) p = 0 := by
  dsimp only
  have hread := _root_.SteklovLean.FullChartIntrinsicFinitePoissonGreen.laplacian_familyCompletion_ae
    e C mu hE P Q R a ha scale g N
  filter_upwards [hread] with p hp pK
  rw [hp]
  exact finite_laplacianField_zero_off e C P Q R a ha scale g N p pK

/-- A `W²,²` limit of the finite Poisson family retains compact support of
its completed intrinsic `L²` Laplacian. -/
theorem limit_laplacian_ae_zero_off
    (hE : Module.finrank ℝ E = 2)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g) atTop (𝓝 u)) :
    ∀ᵐ p ∂dμ₂, p ∉ (K).carrier →
      ((show Lp ℝ 2 dμ₂ from RiemannianCompatibleWeakW22.laplacian
        (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)) u) : M → ℝ) p = 0 := by
  let lap := RiemannianCompatibleWeakW22.laplacian
    (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))
  let rest : Lp ℝ 2 dμ₂ →L[ℝ] Lp ℝ 2 ((dμ₂).restrict (K).carrierᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
      simpa only [one_smul] using Measure.restrict_le_self)
  have hlap : Tendsto (fun N ↦ lap
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g N)) atTop (𝓝 (lap u)) :=
    lap.continuous.continuousAt.tendsto.comp hu
  have hzero (N : ℕ) : rest (lap
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g N)) = 0 := by
    apply Lp.ext
    have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul
      (μ := (dμ₂).restrict (K).carrierᶜ) (ν := dμ₂) (c := 1)
      ENNReal.one_ne_top (by simpa only [one_smul] using Measure.restrict_le_self)
      (lap (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g N))
    filter_upwards [hcoe,
      (ae_restrict_iff' (K).isCompact_carrier.measurableSet.compl).2
        (finite_laplacian_ae_zero_off e mu C P Q R hE a ha scale g N),
      Lp.coeFn_zero ℝ 2 ((dμ₂).restrict (K).carrierᶜ)]
      with p hp hzero hz0
    rw [hp, hzero, hz0]
    exact (Pi.zero_apply (M := fun _ : M ↦ ℝ) p).symm
  have hrest : Tendsto (fun N ↦ rest (lap
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g N))) atTop (𝓝 (rest (lap u))) :=
    rest.continuous.continuousAt.tendsto.comp hlap
  have hz : rest (lap u) = 0 := by
    exact tendsto_nhds_unique hrest (tendsto_const_nhds.congr' <|
      Eventually.of_forall fun N ↦ (hzero N).symm)
  have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul
    (μ := (dμ₂).restrict (K).carrierᶜ) (ν := dμ₂) (c := 1)
    ENNReal.one_ne_top (by simpa only [one_smul] using Measure.restrict_le_self)
    (lap u)
  have hoff : ∀ᵐ p ∂(dμ₂).restrict (K).carrierᶜ,
      ((show Lp ℝ 2 dμ₂ from lap u) : M → ℝ) p = 0 := by
    filter_upwards [hcoe,
      Lp.coeFn_zero ℝ 2 ((dμ₂).restrict (K).carrierᶜ)] with p hp hz0
    rw [← hp, hz, hz0]
    exact Pi.zero_apply (M := fun _ : M ↦ ℝ) p
  exact (ae_restrict_iff' (K).isCompact_carrier.measurableSet.compl).1 hoff

/-- The completed Laplacian is almost everywhere equal to its truncation by
the fixed compact chart-buffer region.  This is the literal compact-load form
used by the Dirichlet Poisson regularity API. -/
theorem limit_laplacian_eq_indicator
    (hE : Module.finrank ℝ E = 2)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (g : Data r (3 / 2))
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))))
    (hu : Tendsto
      (familyCompletion e mu C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one)
        P Q R a ha scale g) atTop (𝓝 u)) :
    let z := RiemannianCompatibleWeakW22.laplacian
      (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)) u
    ((show Lp ℝ 2 dμ₂ from z) : M → ℝ) =ᵐ[dμ₂]
      (K).carrier.indicator ((show Lp ℝ 2 dμ₂ from z) : M → ℝ) := by
  dsimp only
  filter_upwards [limit_laplacian_ae_zero_off
    e mu C P Q R hE a ha scale g u hu] with p hp
  by_cases hpK : p ∈ (K).carrier
  · rw [Set.indicator_of_mem hpK]
  · rw [Set.indicator_of_notMem hpK, hp hpK]

/-- The completed source remains `L²` after restriction to the fixed compact
region, with no extension or new representative choice. -/
theorem limit_laplacian_memLp_restrict
    (hE : Module.finrank ℝ E = 2)
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)))) :
    MemLp
      ((show Lp ℝ 2 dμ₂ from RiemannianCompatibleWeakW22.laplacian
        (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)) u) : M → ℝ)
      2 ((dμ₂).restrict (K).carrier) :=
  (Lp.memLp (RiemannianCompatibleWeakW22.laplacian
    (I e) mu (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e)) u)).mono_measure
      Measure.restrict_le_self

end SteklovLean.RiemannianPoissonLaplacianCompactSupport

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.region_subset_compactRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.region_subset_compactRegion

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.finite_laplacianField_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.finite_laplacianField_zero_off

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.finite_laplacian_ae_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.finite_laplacian_ae_zero_off

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_ae_zero_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_ae_zero_off

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_eq_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_eq_indicator

/-- info: 'SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_memLp_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonLaplacianCompactSupport.limit_laplacian_memLp_restrict
