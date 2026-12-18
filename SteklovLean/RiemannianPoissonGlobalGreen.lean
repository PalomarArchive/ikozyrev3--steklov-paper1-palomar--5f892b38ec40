module

public import SteklovLean.RiemannianPoissonConormalDensity
public import SteklovLean.RiemannianPoissonCorrectionFiniteCover
public import SteklovLean.RiemannianPhysicalBoundaryPair
public import SteklovLean.FiniteL2Gluing

@[expose] public section

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPoissonGlobalGreen

open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartGlobalBoundaryMeasure FullChartBoundaryParameter
open FullChartBoundaryTransition FullChartBoundaryBuffer
open RiemannianBoundaryLengthMeasure RiemannianPhysicalBoundaryMeasure
open RiemannianGlobalBoundaryMeasure RiemannianBoundaryPieceL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact
    (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "z" => P.modelPoint
local notation "c" => C.centres P.chartIndex
local notation "ν" => boundaryMeasure e C g hboundary
local notation "B" => coreBoundary e C P
local notation "S" => boundaryParameters e z P.buffer

/-- A local physical L2 representative converts its set integral directly
to the corresponding metric-length parameter integral. -/
theorem integral_local_pair_eq_buffer
    (v : Lp ℝ 2 ((ν).restrict B)) (n : ℝ → ℝ)
    (hv : (v : M → ℝ) =ᵐ[(ν).restrict B]
      n ∘ boundaryCoordinate e z c)
    {f : M → ℝ} (hf : Continuous f) (hfS : tsupport f ⊆ P.core) :
    IntegrableOn (fun p ↦ n (boundaryCoordinate e z c p) * f p) B ν ∧
      (∫ p in B, n (boundaryCoordinate e z c p) * f p ∂ν) =
        ∫ t, n t * f (physicalPoint e z c t)
          ∂lengthMeasure e z c g S := by
  let V : BoundaryL2 e C g hboundary :=
    FiniteL2Gluing.extend ν (isCompact_coreBoundary e C P).measurableSet
      (Subset.refl B) v
  have hV : (V : M → ℝ) =ᵐ[(ν).restrict B]
      n ∘ boundaryCoordinate e z c := by
    apply (ae_restrict_iff' (isCompact_coreBoundary e C P).measurableSet).mpr
    filter_upwards [FiniteL2Gluing.extend_coe_ae ν
      (isCompact_coreBoundary e C P).measurableSet (Subset.refl B) v,
      ae_imp_of_ae_restrict hv] with p hVp hvp
    intro hp
    rw [hVp, indicator_of_mem hp, hvp hp]
  have H := RiemannianPhysicalBoundaryPair.integral_pair_eq_buffer e C g hboundary P V n hV hf hfS
  have hlocal : (fun p ↦ (V : M → ℝ) p * f p) =ᵐ[(ν).restrict B]
      (fun p ↦ n (boundaryCoordinate e z c p) * f p) := by
    filter_upwards [hV] with p hp
    rw [hp]
    rfl
  have hzero : ∀ᵐ p ∂ν, p ∉ B → (V : M → ℝ) p * f p = 0 := by
    filter_upwards [FiniteL2Gluing.extend_coe_ae ν
      (isCompact_coreBoundary e C P).measurableSet (Subset.refl B) v] with p hp
    intro hpB
    rw [hp, indicator_of_notMem hpB, zero_mul]
  refine ⟨?_, ?_⟩
  · exact H.1.integrableOn.congr hlocal
  · calc
      (∫ p in B, n (boundaryCoordinate e z c p) * f p ∂ν) =
          ∫ p in B, (V : M → ℝ) p * f p ∂ν :=
        integral_congr_ae hlocal.symm
      _ = ∫ p, (V : M → ℝ) p * f p ∂ν :=
        setIntegral_eq_integral_of_ae_compl_eq_zero hzero
      _ = _ := H.2

end SteklovLean.RiemannianPoissonGlobalGreen

namespace SteklovLean.RiemannianPoissonGlobalGreen

open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartFiniteBoundaryCover
open FullChartGlobalBoundaryMeasure FullChartBoundaryParameter
open RiemannianGlobalBoundaryMeasure
open RiemannianFixedZeroTracePoissonGreen
open HalfSpaceW22Extension FullChartBoundaryTransition

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  halfSpaceBasis e

/-- The local physical Green identity, viewed on the whole surface and on
the corresponding compact piece of the canonical boundary measure. -/
theorem physical_green_global
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    (P : Patch (I e) C)
    {S₀ : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
          S₀ ρ G v J z₀ s)
    (hinside : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        ∀ y, y ∈ P.buffer →
          (AffineHaarWeakTransport.affine
            (FullChartAffineWeakJet.coordinateFrame e)
            (-FullChartAffineWeakJet.coordinateFrame e P.modelPoint)) y ∈ D.U)
    :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
      (coreBoundary e C P))),
    (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
      (coreBoundary e C P)]
        RiemannianFixedZeroTraceConormal.reading e
          (C.centres P.chartIndex) P.modelPoint D.Q ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex) →
    ∀ {f : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 1 f →
    tsupport f ⊆ P.core →
    let dA := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C g hboundary
    Integrable (fun p ↦ G p (ContGrad.grad (I e) f p)) dA ∧
    (∫ p, G p (ContGrad.grad (I e) f p) ∂dA) =
      (∫ p in coreBoundary e C P,
        (RiemannianFixedZeroTraceConormal.reading e
          (C.centres P.chartIndex) P.modelPoint D.Q ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) p * f p ∂ds) +
      ∫ p, (S₀.indicator ρ) p * f p ∂dA := by
  intro instMetric instContinuous instContDiff w hw f hf hfS
  dsimp only at D hinside hw ⊢
  have hgreen := RiemannianPoissonConormalDensity.physical_green
    e g C P D hinside hf hfS
  have hboundaryPair := integral_local_pair_eq_buffer e C g hboundary P w
    (RiemannianFixedZeroTraceConormal.reading e
      (C.centres P.chartIndex) P.modelPoint D.Q) hw hf.continuous hfS
  have henergyZero : ∀ p ∉
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source,
      G p (ContGrad.grad (I e) f p) = 0 := by
    intro p hp
    have hpt : p ∉ tsupport f := by
      intro hs
      apply hp
      simpa only [extChartAt_source] using P.core_subset_source (hfS hs)
    rw [ContGrad.grad_eq_zero_of_notMem_tsupport (I e) hpt, map_zero]
  have hsourceZero : ∀ p ∉
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source,
      (S₀.indicator ρ) p * f p = 0 := by
    intro p hp
    have hpt : p ∉ tsupport f := by
      intro hs
      apply hp
      simpa only [extChartAt_source] using P.core_subset_source (hfS hs)
    rw [image_eq_zero_of_notMem_tsupport hpt, mul_zero]
  have hchart : MeasurableSet
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source :=
    (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).open_source.measurableSet
  have henergyIntegrable : Integrable
      (fun p ↦ G p (ContGrad.grad (I e) f p))
      (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) := by
    have hs : IntegrableOn (fun p ↦ G p (ContGrad.grad (I e) f p))
        (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) := hgreen.1
    have hc : IntegrableOn (fun p ↦ G p (ContGrad.grad (I e) f p))
        ((chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source)ᶜ
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) := by
      apply integrableOn_zero.congr_fun
      · intro p hp
        exact (henergyZero p hp).symm
      · exact hchart.compl
    have hall := hs.union hc
    simpa only [union_compl_self, integrableOn_univ] using hall
  have hboundaryEq :
      (∫ p in coreBoundary e C P,
        (RiemannianFixedZeroTraceConormal.reading e
          (C.centres P.chartIndex) P.modelPoint D.Q ∘
            boundaryCoordinate e P.modelPoint (C.centres P.chartIndex)) p * f p
          ∂boundaryMeasure e C g hboundary) =
        ∫ t, RiemannianFixedZeroTraceConormal.reading e
          (C.centres P.chartIndex) P.modelPoint D.Q t *
          f (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
          ∂RiemannianBoundaryLengthMeasure.lengthMeasure e P.modelPoint
            (C.centres P.chartIndex) g
              (FullChartBoundaryBuffer.boundaryParameters e P.modelPoint P.buffer) := by
    simpa only [Function.comp_apply] using hboundaryPair.2
  refine ⟨henergyIntegrable, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero henergyZero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero,
    hboundaryEq]
  exact hgreen.2

/-- A boundary partition splits a compact smooth test into patch-supported
pieces and one genuine Dirichlet-energy test.  The remainder has zero value
on the whole physical boundary because the weights sum to one there. -/
theorem exists_zero_boundary_remainder
    (C : CountableChartCover (M := M) (I e)) {r : ℕ}
    (P : Fin r → Patch (I e) C)
    (Q : FullChartBoundaryPartition.Partition (I e) C P)
    (μ : Measure M) {f : M → ℝ}
    (hf : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 f)
    (hfc : HasCompactSupport f) :
    ∃ u : DirichletEnergySeminorm.Test (I e) μ,
      DirichletEnergySeminorm.fn (I e) μ u =
        fun p ↦ f p - ∑ i, Q.weights i p * f p := by
  classical
  let localized : Fin r → M → ℝ := fun i p ↦ Q.weights i p * f p
  have hlocal (i : Fin r) : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (localized i) :=
    ((Q.weights i).contMDiff.of_le (by norm_num)).mul hf
  have hlocalc (i : Fin r) : HasCompactSupport (localized i) :=
    (Q.compact_support i).mul_right
  let summed : M → ℝ := fun p ↦ ∑ i, localized i p
  have hsum : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 summed :=
    ContMDiff.sum fun i _ ↦ hlocal i
  have hsumeq : summed = ∑ i, localized i := by
    funext p
    exact (Finset.sum_apply p Finset.univ localized).symm
  have hsumc : HasCompactSupport summed := by
    rw [hsumeq]
    exact HasCompactSupport.finset_sum (fun i _ ↦ hlocalc i)
  let rem : M → ℝ := fun p ↦ f p - summed p
  have hrem : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 rem := hf.sub hsum
  have hremc : HasCompactSupport rem := hfc.sub hsumc
  have hzero : ∀ p ∈ (I e).boundary M, rem p = 0 := by
    intro p hp
    dsimp only [rem, summed, localized]
    rw [← Finset.sum_mul, Q.sum_eq_one hp, one_mul, sub_self]
  refine ⟨⟨rem, hrem, hremc, hzero⟩, ?_⟩
  funext p
  rfl

/-- An `L²` load on a compact set pairs integrably with every continuous
compactly supported scalar after extension by zero. -/
theorem integrable_indicator_mul_compact
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {S : Set M} (hS : IsCompact S) {ρ f : M → ℝ}
    (hρ : MemLp ρ 2 (μ.restrict S))
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun p ↦ (S.indicator ρ) p * f p) μ := by
  have hfL : MemLp f 2 (μ.restrict S) :=
    (hf.memLp_of_hasCompactSupport hfc).mono_measure Measure.restrict_le_self
  have hi := hρ.integrable_mul hfL
  have heq : (fun p ↦ (S.indicator ρ) p * f p) =
      S.indicator (fun p ↦ ρ p * f p) := by
    funext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [heq]
  exact (integrable_indicator_iff hS.measurableSet).mpr hi

/-- Pure finite-sum assembly behind the global Green formula.  It records
all integrability needed to move the finite partition through the Bochner
integral instead of relying on formal additivity for nonintegrable terms. -/
theorem finite_green_assembly
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {r : ℕ}
    {energy₀ source₀ energy source : A → ℝ}
    (localEnergy localSource : Fin r → A → ℝ)
    (localBoundary : Fin r → ℝ) (boundary : ℝ)
    (henergy₀ : Integrable energy₀ μ) (hsource₀ : Integrable source₀ μ)
    (hlocalEnergy : ∀ i, Integrable (localEnergy i) μ)
    (hlocalSource : ∀ i, Integrable (localSource i) μ)
    (henergy : energy = fun p ↦ energy₀ p + ∑ i, localEnergy i p)
    (hsource : source = fun p ↦ source₀ p + ∑ i, localSource i p)
    (hzero : (∫ p, energy₀ p ∂μ) = ∫ p, source₀ p ∂μ)
    (hlocal : ∀ i, (∫ p, localEnergy i p ∂μ) =
      localBoundary i + ∫ p, localSource i p ∂μ)
    (hboundary : boundary = ∑ i, localBoundary i) :
    Integrable energy μ ∧ Integrable source μ ∧
      (∫ p, energy p ∂μ) = boundary + ∫ p, source p ∂μ := by
  classical
  have hEsum : Integrable (fun p ↦ ∑ i, localEnergy i p) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hlocalEnergy i)
  have hSsum : Integrable (fun p ↦ ∑ i, localSource i p) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hlocalSource i)
  have hE : Integrable energy μ := by
    rw [henergy]
    exact henergy₀.add hEsum
  have hS : Integrable source μ := by
    rw [hsource]
    exact hsource₀.add hSsum
  refine ⟨hE, hS, ?_⟩
  rw [henergy, integral_add henergy₀ hEsum,
    integral_finsetSum Finset.univ (fun i _ ↦ hlocalEnergy i),
    hsource, integral_add hsource₀ hSsum,
    integral_finsetSum Finset.univ (fun i _ ↦ hlocalSource i),
    hzero, hboundary]
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 10000000 in
/-- A finite retained Poisson cover and its partition-weighted boundary
field satisfy the global Green formula for every compact `C²` physical
test.  The zero-boundary remainder is discharged by the original weak
Poisson equation. -/
theorem finite_physical_green
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C g hboundary
    ∀ {S : Set M}, IsCompact S → ∀ {ρ : M → ℝ},
    MemLp ρ 2 (dA.restrict S) →
    ∀ {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      {N : ℕ} (P : Fin N → Patch (I e) C)
      (Q : FullChartBoundaryPartition.Partition (I e) C P)
      (u₀ : M → ℝ) (s : Fin N → ℝ)
      (D : ∀ i,
        let q := OriginalRobinRellichCover.point e C (P i)
        PoissonGreenConormalData e q.chart q.coordinate S ρ G
          (RiemannianPoissonCorrectionFiniteCover.centeredValue e q u₀)
          (RiemannianPoissonCorrectionFiniteCover.centeredFirst e q G)
          (RiemannianPoissonCorrectionFiniteCover.centeredPoint e q) (s i))
      (hinside : ∀ i y, y ∈ (P i).buffer →
        let q := OriginalRobinRellichCover.point e C (P i)
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e q.coordinate)) y ∈ (D i).U)
      (w : ∀ i, Lp ℝ 2 (ds.restrict (coreBoundary e C (P i))))
      (hw : ∀ i,
        let q := OriginalRobinRellichCover.point e C (P i)
        (w i : M → ℝ) =ᵐ[ds.restrict (coreBoundary e C (P i))]
          RiemannianFixedZeroTraceConormal.reading e q.chart q.coordinate
            (D i).Q ∘ boundaryCoordinate e q.coordinate q.chart)
      (n : Lp ℝ 2 ds)
      (hnpair : ∀ (φ : M → ℝ), MemLp φ 2 ds →
        Integrable (fun p ↦ (n : M → ℝ) p * φ p) ds ∧
        (∫ p, (n : M → ℝ) p * φ p ∂ds) =
          ∑ i, ∫ p in coreBoundary e C (P i),
            (Q.weights i p *
              (RiemannianFixedZeroTraceConormal.reading e
                (OriginalRobinRellichCover.point e C (P i)).chart
                (OriginalRobinRellichCover.point e C (P i)).coordinate
                (D i).Q ∘
                  boundaryCoordinate e
                    (OriginalRobinRellichCover.point e C (P i)).coordinate
                    (OriginalRobinRellichCover.point e C (P i)).chart) p) * φ p ∂ds)
      (hweak : ∀ t : DirichletEnergySeminorm.Test (I e) dA,
        Integrable (fun p ↦ G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA t) p)) dA ∧
        (∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA t) p) ∂dA) =
          ∫ p in S, ρ p * DirichletEnergySeminorm.fn (I e) dA t p ∂dA)
      {f : M → ℝ}, ContMDiff (I e) 𝓘(ℝ, ℝ) 2 f →
      HasCompactSupport f →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) f p)) dA ∧
      Integrable (fun p ↦ (S.indicator ρ) p * f p) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * f p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) f p) ∂dA) =
        (∫ p, (n : M → ℝ) p * f p ∂ds) +
          ∫ p, (S.indicator ρ) p * f p ∂dA := by
  intro instMetric instContinuous instContDiff dA ds S hS ρ hρ G N P Q u₀ s D
    hinside w hw n hnpair hweak f hf hfc
  classical
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hboundary).1
  let localized : Fin N → M → ℝ := fun i p ↦ Q.weights i p * f p
  have hlocalized (i : Fin N) : ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (localized i) :=
    ((Q.weights i).contMDiff.of_le (by norm_num)).mul hf
  have hlocalizedSupport (i : Fin N) : tsupport (localized i) ⊆ (P i).core :=
    tsupport_mul_subset_left.trans (Q.support_subset_core i)
  have hlocalizedCompact (i : Fin N) : HasCompactSupport (localized i) :=
    (Q.compact_support i).mul_right
  have hgreen (i : Fin N) := physical_green_global e g C hboundary (P i)
    (D i) (hinside i) (w i) (hw i) ((hlocalized i).of_le (by norm_num))
      (hlocalizedSupport i)
  obtain ⟨t, ht⟩ := exists_zero_boundary_remainder e C P Q dA hf hfc
  have ht' : DirichletEnergySeminorm.fn (I e) dA t =
      fun p ↦ f p - ∑ i, localized i p := by
    simpa only [localized] using ht
  have hdecomp (p : M) : f p = DirichletEnergySeminorm.fn (I e) dA t p +
      ∑ i, localized i p := by
    rw [congrFun ht' p]
    ring
  have hsumDiff : MDifferentiable (I e) 𝓘(ℝ, ℝ)
      (fun p ↦ ∑ i, localized i p) :=
    (ContMDiff.sum (fun i _ ↦ hlocalized i)).mdifferentiable (by norm_num)
  have hfun : f = DirichletEnergySeminorm.fn (I e) dA t +
      (fun p ↦ ∑ i, localized i p) := by
    funext p
    exact hdecomp p
  have hgrad (p : M) : ContGrad.grad (I e) f p =
      ContGrad.grad (I e) (DirichletEnergySeminorm.fn (I e) dA t) p +
        ∑ i, ContGrad.grad (I e) (localized i) p := by
    rw [hfun, ContGrad.grad_add (I e)
      ((DirichletEnergySeminorm.regular (I e) dA t).mdifferentiable (by norm_num))
      hsumDiff p]
    have hsumEq : (fun p ↦ ∑ i, localized i p) = ∑ i, localized i := by
      funext q
      exact (Finset.sum_apply q Finset.univ localized).symm
    rw [hsumEq]
    rw [FullChartFinitePhysicalTests.grad_sum (I e) Finset.univ localized
      (fun i ↦ (hlocalized i).mdifferentiable (by norm_num)) p]
  let energy₀ : M → ℝ := fun p ↦ G p (ContGrad.grad (I e)
    (DirichletEnergySeminorm.fn (I e) dA t) p)
  let source₀ : M → ℝ := fun p ↦ (S.indicator ρ) p *
    DirichletEnergySeminorm.fn (I e) dA t p
  let localEnergy : Fin N → M → ℝ := fun i p ↦
    G p (ContGrad.grad (I e) (localized i) p)
  let localSource : Fin N → M → ℝ := fun i p ↦
    (S.indicator ρ) p * localized i p
  let energy : M → ℝ := fun p ↦ G p (ContGrad.grad (I e) f p)
  let source : M → ℝ := fun p ↦ (S.indicator ρ) p * f p
  let localBoundary : Fin N → ℝ := fun i ↦
    ∫ p in coreBoundary e C (P i),
      (RiemannianFixedZeroTraceConormal.reading e
        (OriginalRobinRellichCover.point e C (P i)).chart
        (OriginalRobinRellichCover.point e C (P i)).coordinate
        (D i).Q ∘ boundaryCoordinate e
          (OriginalRobinRellichCover.point e C (P i)).coordinate
          (OriginalRobinRellichCover.point e C (P i)).chart) p *
        localized i p ∂ds
  let boundary : ℝ := ∫ p, (n : M → ℝ) p * f p ∂ds
  have henergyDecomp : energy = fun p ↦ energy₀ p + ∑ i, localEnergy i p := by
    funext p
    dsimp only [energy, energy₀, localEnergy]
    rw [hgrad p, map_add, map_sum]
  have hsourceDecomp : source = fun p ↦ source₀ p + ∑ i, localSource i p := by
    funext p
    dsimp only [source, source₀, localSource]
    rw [hdecomp p, mul_add, Finset.mul_sum]
  have hweak₀ := hweak t
  have hsource₀Int : Integrable source₀ dA :=
    integrable_indicator_mul_compact dA hS hρ
      (DirichletEnergySeminorm.regular (I e) dA t).continuous
      (DirichletEnergySeminorm.compact (I e) dA t)
  have hsource₀Eq : (∫ p, source₀ p ∂dA) =
      ∫ p in S, ρ p * DirichletEnergySeminorm.fn (I e) dA t p ∂dA := by
    have heq : source₀ = S.indicator (fun p ↦ ρ p *
        DirichletEnergySeminorm.fn (I e) dA t p) := by
      funext p
      by_cases hp : p ∈ S <;> simp [source₀, hp]
    rw [heq, integral_indicator hS.measurableSet]
  have hzero : (∫ p, energy₀ p ∂dA) = ∫ p, source₀ p ∂dA :=
    hweak₀.2.trans hsource₀Eq.symm
  have hlocalSourceInt (i : Fin N) : Integrable (localSource i) dA :=
    integrable_indicator_mul_compact dA hS hρ
      (hlocalized i).continuous (hlocalizedCompact i)
  have hlocalEq (i : Fin N) : (∫ p, localEnergy i p ∂dA) =
      localBoundary i + ∫ p, localSource i p ∂dA := by
    simpa only [localEnergy, localBoundary, localSource,
      OriginalRobinRellichCover.point] using (hgreen i).2
  have hfBoundary : MemLp f 2 ds := hf.continuous.memLp_of_hasCompactSupport hfc
  have hnpairf := hnpair f hfBoundary
  have hboundaryEq : boundary = ∑ i, localBoundary i := by
    rw [show boundary = ∫ p, (n : M → ℝ) p * f p ∂ds from rfl, hnpairf.2]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [localBoundary, localized]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by ring
  have assembled := finite_green_assembly dA localEnergy localSource localBoundary boundary
    hweak₀.1 hsource₀Int (fun i ↦ (hgreen i).1) hlocalSourceInt
    henergyDecomp hsourceDecomp hzero hlocalEq hboundaryEq
  refine ⟨assembled.1, assembled.2.1, hnpairf.1, ?_⟩
  exact assembled.2.2

set_option maxHeartbeats 4000000 in
/-- The pointwise Poisson regularity package constructs one global physical
`L²` conormal and proves its Green identity against every compact `C²`
test.  No partition, local conormal, or compatibility datum remains as an
input to the conclusion. -/
theorem exists_global_conormal_green
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
    let ds := boundaryMeasure e C g hboundary
    ∀ {S : Set M}, IsCompact S → ∀ {ρ : M → ℝ},
    MemLp ρ 2 (dA.restrict S) →
    ∀ {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} (u₀ : M → ℝ),
    (∀ (chart : M) (z : E), z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) chart).target →
      ∃ radius : ℝ, 0 < radius ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ u₀ ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z) radius ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ u₀ ((extChartAt (I e) chart).symm (T.symm x)))
          (fun _ ↦ 0) (T z) radius ∧
        RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z
          (fun x ↦ u₀ ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z) radius ∧
        PoissonGreenConormalOn e chart z S ρ G
          (fun x ↦ u₀ ((extChartAt (I e) chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            (I e) (b e) chart G i (T.symm x))
          (T z) radius) →
    (∀ t : DirichletEnergySeminorm.Test (I e) dA,
      Integrable (fun p ↦ G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA t) p)) dA ∧
      (∫ p, G p (ContGrad.grad (I e)
        (DirichletEnergySeminorm.fn (I e) dA t) p) ∂dA) =
        ∫ p in S, ρ p * DirichletEnergySeminorm.fn (I e) dA t p ∂dA) →
    ∃ n : Lp ℝ 2 ds, ∀ {f : M → ℝ},
      ContMDiff (I e) 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      Integrable (fun p ↦ G p (ContGrad.grad (I e) f p)) dA ∧
      Integrable (fun p ↦ (S.indicator ρ) p * f p) dA ∧
      Integrable (fun p ↦ (n : M → ℝ) p * f p) ds ∧
      (∫ p, G p (ContGrad.grad (I e) f p) ∂dA) =
        (∫ p, (n : M → ℝ) p * f p ∂ds) +
          ∫ p, (S.indicator ρ) p * f p ∂dA := by
  intro instMetric instContinuous instContDiff dA ds S hS ρ hρ G u₀ hlocal hweak
  obtain ⟨N, P, Q, _hcover, s, D, w, _hs, hinside, hw, n, _hnread, hnpair⟩ :=
    RiemannianPoissonCorrectionFiniteCover.exists_partition_weighted_conormal
      e g C hboundary u₀ hlocal
  refine ⟨n, ?_⟩
  exact finite_physical_green e g C hboundary hS hρ P Q u₀ s D hinside w hw n
    hnpair hweak

end SteklovLean.RiemannianPoissonGlobalGreen


/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.integral_local_pair_eq_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.integral_local_pair_eq_buffer

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.physical_green_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.physical_green_global

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.exists_zero_boundary_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.exists_zero_boundary_remainder

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.integrable_indicator_mul_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.integrable_indicator_mul_compact

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.finite_green_assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.finite_green_assembly

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.finite_physical_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.finite_physical_green

/-- info: 'SteklovLean.RiemannianPoissonGlobalGreen.exists_global_conormal_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGlobalGreen.exists_global_conormal_green
