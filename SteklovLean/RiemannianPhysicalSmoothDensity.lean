module

public import SteklovLean.RiemannianPhysicalSobolevDensity
public import SteklovLean.RiemannianBoundaryReturningFamily
public import SteklovLean.BoundaryMeasurePhysicalSobolevAssembly
public import SteklovLean.FiniteDataPoissonTruncation
public import SteklovLean.FullChartPoissonBoundaryReturn

@[expose] public section

/-!
# Literal smooth density in the intrinsic physical boundary Sobolev space

Finite Fourier truncations of the localized `H³/²` data are returned through
the same geometric boundary charts as globally smooth functions.  Bounded
physical assembly upgrades their local Fourier convergence to convergence in
the complete physical `H³/²` norm.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPhysicalSmoothDensity

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace BoundaryMeasureSobolevSpace
open BoundaryMeasurePhysicalSobolevAssembly
open BoundaryMeasurePhysicalSobolevDensity
open BoundaryRealL2 BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryLinePeriodization FiniteCircleSobolevSynthesis
open FullChartPoissonFiniteTrace FullChartH32PoissonPlateauPush
open FullChartPoissonBoundaryReturn FiniteDataPoissonTruncation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : Bundle.ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "nu" => boundaryMeasure e C g hboundary

/-- The finite Poisson boundary scalar is smooth of every order. -/
theorem finitePoissonScalar_smooth
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P) (R : Plateau Q)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i) (scale : ℝ)
    (d : Data r (3 / 2)) (N : ℕ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (finitePoissonScalar e C P Q R a ha scale d N) := by
  unfold finitePoissonScalar
  have hs := ContMDiff.sum (t := Finset.univ)
    (fun i _ ↦ surfacePlateauLocalPoisson_smooth e C P Q R (ha i) scale d N i)
  have heq : (∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale d N i) =
      fun x ↦ ∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale d N i x := by
    funext x
    exact Finset.sum_apply x Finset.univ _
  rw [heq]
  exact hs

/-- Every intrinsic physical `H³/²` datum is the physical-norm limit of
data whose actual boundary `L²` class has a globally smooth representative. -/
theorem exists_smooth_approximation
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hboundary P Q scale)
    (h32 : (0 : ℝ) ≤ 3 / 2) (v : A.Space h32) :
    ∃ u : ℕ → A.Space h32,
      Tendsto u atTop (𝓝 v) ∧
      ∀ N, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
        (A.physical h32 (u N) : M → ℝ) =ᵐ[nu] f := by
  letI : NormedSpace ℝ (A.Space h32) := inferInstance
  obtain ⟨R⟩ := exists_plateau Q
  have hwindow (i : Fin r) :
      boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
          coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have hm := abs_lt.mp (A.support_margin i t ht)
    have hp := mul_pos A.positive_scale Real.pi_pos
    constructor <;> linarith [hm.1, hm.2]
  obtain ⟨T, hT⟩ := RiemannianBoundaryReturningFamily.exists_returning_family
    e C g hboundary P A.positive_scale hwindow
  have hnu : ∀ᵐ p ∂nu,
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C g hboundary).2.1]
    exact ae_restrict_mem
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary
        (n := ∞) (by simp)).measurableSet
  obtain ⟨assemble, hassemble⟩ :=
    @PhysicalBanachSpaceChange.exists_lift_of_range_subset
      (A.Space h32) (Data r (3 / 2)) (BoundaryL2 e C g hboundary)
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (A.physical h32)
      (physicalAssembly (scale := scale) R h32 T)
      (A.physical_injective h32)
      (physicalAssembly_threeHalf_range A R T hT)
  let d : Data r (3 / 2) := A.localData h32 v
  have hassemble_d : assemble d = v := by
    apply A.physical_injective h32
    rw [hassemble]
    exact physicalAssembly_threeHalf_localData A R T hT hnu v
  let u : ℕ → A.Space h32 := fun N ↦ assemble (poissonTruncData d N)
  refine ⟨u, ?_, ?_⟩
  · have ht := assemble.continuous.continuousAt.tendsto.comp
      (tendsto_poissonTruncData d)
    rwa [hassemble_d] at ht
  · intro N
    let a : Fin r → ℝ := fun _ ↦ 1
    have ha : ∀ i, 0 < a i := fun _ ↦ zero_lt_one
    refine ⟨finitePoissonScalar e C P Q R a ha scale d N,
      finitePoissonScalar_smooth e C P Q R a ha scale d N, ?_⟩
    have hphysical : A.physical h32 (u N) =
        physicalAssembly (scale := scale) R h32 T (poissonTruncData d N) := by
      exact hassemble _
    rw [hphysical]
    simp only [physicalAssembly, sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, poissonTruncData_apply]
    have hterm : ∀ i,
        ((T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis h32 (ProductCollarH32PoissonApproximation.poissonTrunc
            (d i) N))) : BoundaryL2 e C g hboundary) : M → ℝ) =ᵐ[nu]
          surfacePlateauLocalPoisson e C P Q R (ha i) scale d N i := by
      intro i
      have hreturned := hT i _
        (finitePoissonBoundaryLine e C P Q R (ha i) scale d N i)
        (plateauCircleMultiplier_poissonTrunc_coe_ae e C P Q R
          (ha i) A.positive_scale d N i)
      filter_upwards [hreturned, hnu] with p hreturnedp hp
      exact hreturnedp.trans
        (indicator_finitePoissonBoundaryLine_eq_surface e C P Q R
          (ha i) A.positive_scale d N i (hwindow i) hp)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
        T i (plateauCircleMultiplier e C P Q R scale i
          (circleSynthesis h32
            (ProductCollarH32PoissonApproximation.poissonTrunc (d i) N)))),
      ae_all_iff.mpr hterm] with p hsum hterms
    rw [hsum]
    simp only [finitePoissonScalar, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ hterms i)

/-- Physical `H³/²` data represented by literal globally smooth functions
on the manifold.  Equality is in the genuine intrinsic boundary measure. -/
def smoothSubmodule
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hboundary P Q scale) (h32 : (0 : ℝ) ≤ 3 / 2) :
    Submodule ℝ (A.Space h32) where
  carrier := {v | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
    (A.physical h32 v : M → ℝ) =ᵐ[nu] f}
  zero_mem' := by
    refine ⟨0, contMDiff_const, ?_⟩
    rw [ContinuousLinearMap.map_zero]
    exact Lp.coeFn_zero ℝ 2 nu
  add_mem' := by
    rintro x y ⟨f, hf, hfx⟩ ⟨k, hk, hky⟩
    refine ⟨f + k, hf.add hk, ?_⟩
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hfx.add hky)
  smul_mem' := by
    rintro c x ⟨f, hf, hfx⟩
    refine ⟨fun p ↦ c * f p, contMDiff_const.mul hf, ?_⟩
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c
      (A.physical h32 x), hfx] with p hp hfp
    rw [hp]
    simpa only [Pi.smul_apply, smul_eq_mul] using congrArg (c * ·) hfp

/-- Literal globally smooth physical data are dense in the complete
intrinsic physical `H³/²` carrier. -/
theorem dense_smoothSubmodule
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hboundary P Q scale) (h32 : (0 : ℝ) ≤ 3 / 2) :
    Dense (smoothSubmodule e C g hboundary A h32 : Set (A.Space h32)) := by
  intro v
  obtain ⟨u, hu, hsmooth⟩ := exists_smooth_approximation e C g hboundary A h32 v
  exact mem_closure_of_tendsto hu
    (Eventually.of_forall fun N ↦ hsmooth N)

end SteklovLean.RiemannianPhysicalSmoothDensity

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPhysicalSmoothDensity.finitePoissonScalar_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSmoothDensity.finitePoissonScalar_smooth

/-- info: 'SteklovLean.RiemannianPhysicalSmoothDensity.exists_smooth_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSmoothDensity.exists_smooth_approximation

/-- info: 'SteklovLean.RiemannianPhysicalSmoothDensity.smoothSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSmoothDensity.smoothSubmodule

/-- info: 'SteklovLean.RiemannianPhysicalSmoothDensity.dense_smoothSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalSmoothDensity.dense_smoothSubmodule
