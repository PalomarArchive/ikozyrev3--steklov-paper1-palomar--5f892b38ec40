module

public import SteklovLean.RiemannianPoissonHarmonicGreen
public import SteklovLean.CompactIntrinsicRobinPhysicalDomain
public import SteklovLean.DenseCoreRobinSurjectivity

@[expose] public section

/-!
# The geometric Poisson construction solves the physical `H³⁄²` Robin core

This file connects the global harmonic Green representative produced by the
Poisson/correction construction to the abstract physical-domain criterion.
In particular, no Green-conormal existence hypothesis remains on the dense
physical `H³⁄²` core; only the uniform `L²` estimate for the constructed
Green conormal is still needed for the exact `H¹` domain of the intrinsic
Dirichlet-to-Neumann operator.
-/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicRobinCore

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartAffineWeakJet
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The geometric Poisson/correction construction supplies the exact
Green-conormal input on every physical `H³⁄²` datum. -/
theorem green_conormal_on_threeHalf_core
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I (b).addHaar b
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ∃ (w : RobinEnergyCompletion.Space I dA ds) (n : Lp ℝ 2 ds),
        RobinEnergyCompletion.boundary I dA ds w =
            A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
        ∀ q : RobinEnergySeminorm.Test I dA ds,
          inner ℝ w (q : RobinEnergyCompletion.Space I dA ds) =
            inner ℝ n (RobinEnergyCompletion.boundary I dA ds
              (q : RobinEnergyCompletion.Space I dA ds)) +
            inner ℝ (RobinEnergyCompletion.boundary I dA ds w)
              (RobinEnergyCompletion.boundary I dA ds
                (q : RobinEnergyCompletion.Space I dA ds)) := by
  intro instMetric instContinuous dA instFinite ds instDsFinite v
  obtain ⟨w₀, w, f, G, n, hw, hboundary, hcorrection, hglobal,
    _hdecomposition⟩ :=
    RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green
      e metric C hb hcomponent hM P Q R hE scale A v
  obtain ⟨T, hT, hread, hdiff, hmem, _henergy, hpair, hgreen⟩ := hglobal
  exact ⟨w, n, hboundary, hpair⟩

/-- The prescribed physical `H¹` lift is onto the embedded `H³⁄²` core. -/
theorem threeHalf_core
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb) :
    ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ∃ ρ : BoundaryL2 e C metric hb,
        T ρ = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v :=
  CompactIntrinsicRobinPhysicalDomain.threeHalf_core_of_green_conormal
    e C metric hb A T hfactor
      (green_conormal_on_threeHalf_core e metric C hb hcomponent hM
        P Q R hE scale A)

/-- Hence the range of the prescribed lift is dense in physical `H¹`. -/
theorem denseRange_prescribed_lift
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb) :
    DenseRange T :=
  CompactIntrinsicRobinPhysicalDomain.denseRange_of_threeHalf_core
    e C metric hb A T
      (threeHalf_core e metric C hb hcomponent hM P Q R hE scale A T hfactor)

/-- Intrinsic geometry therefore constructs an actual factorizing
`L² → H¹` Robin lift with dense range; neither property is left as an input. -/
theorem exists_dense_prescribed_lift
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I (b).addHaar b
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
    let ds := boundaryMeasure e C metric hb
    let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
    ∃ T : BoundaryL2 e C metric hb →L[ℝ]
        A.Space (zero_le_one : (0 : ℝ) ≤ 1),
      (A.physical zero_le_one).comp T =
          CompactIntrinsicRobin.response e C metric hb ∧
      DenseRange T := by
  intro instMetric instContinuous dA instFinite ds instDsFinite
  obtain ⟨T, hT⟩ :=
    RiemannianRobinPrescribedH1.exists_operator
      e metric C hb hcomponent A
  exact ⟨T, hT, denseRange_prescribed_lift e metric C hb hcomponent hM
    P Q R hE scale A T hT⟩

/-- For the geometrically constructed core, the reverse conormal estimate is
the sole remaining input for the exact physical `H¹` DtN domain. -/
theorem dtn_domain_eq_of_reverse_conormal_estimate
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M)
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hbound : ∀ ρ,
      ‖ρ - CompactIntrinsicRobin.response e C metric hb ρ‖ ≤ c * ‖T ρ‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap :=
  CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_inverse_estimate
    e C metric hb A T hfactor
      (denseRange_prescribed_lift e metric C hb hcomponent hM
        P Q R hE scale A T hfactor) c hbound

set_option maxHeartbeats 3000000 in
/-- It is enough to prove the conormal estimate on the geometrically solved
physical `H³⁄²` core.  The core load is automatically unique and linear;
the abstract dense-core extension produces the full `H¹` Robin load. -/
theorem dtn_domain_eq_of_core_conormal_estimate
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M) [CompactSpace M]
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hbound : ∀ (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
        (ρ : BoundaryL2 e C metric hb),
      T ρ = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v →
      ‖ρ - CompactIntrinsicRobin.response e C metric hb ρ‖ ≤ c *
        ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  rw [CompactIntrinsicRobinOperator.dtn_domain]
  let i32 := A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  let emb := A.physical zero_le_one
  let K := CompactIntrinsicRobin.response e C metric hb
  let instW : NormedSpace ℝ
      (A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) := inferInstance
  let instV : NormedSpace ℝ
      (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  have hi : DenseRange i32 :=
    RiemannianPhysicalSobolevDensity.denseRange_inclusion e C metric hb A
  have hemb : Injective emb := A.physical_injective zero_le_one
  have hK : Injective K :=
    (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
  have hcore : ∀ v, ∃ ρ, T ρ = i32 v :=
    threeHalf_core e metric C hb hcomponent hM P Q R hE scale A T hfactor
  exact @DenseCoreRobinSurjectivity.range_eq_of_dense_core_conormal
    (A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
    (A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (BoundaryL2 e C metric hb)
    inferInstance instW inferInstance instV inferInstance inferInstance inferInstance
    i32 emb T K hi hemb hfactor hK hcore c hbound

set_option maxHeartbeats 3000000 in
/-- A uniform bound for the actual Green conormal on the solved `H³⁄²`
core is enough for the exact physical `H¹` domain.  The associated Robin
load is `n + boundary w`; uniqueness of the factorizing lift identifies it
with every load over the same core datum. -/
theorem dtn_domain_eq_of_bounded_green_conormal
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M) [CompactSpace M]
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hgreen :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure I (b).addHaar b
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
      let ds := boundaryMeasure e C metric hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
      ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ∃ (w : RobinEnergyCompletion.Space I dA ds) (n : Lp ℝ 2 ds),
          RobinEnergyCompletion.boundary I dA ds w =
              A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
          (∀ q : RobinEnergySeminorm.Test I dA ds,
            inner ℝ w (q : RobinEnergyCompletion.Space I dA ds) =
              inner ℝ n (RobinEnergyCompletion.boundary I dA ds
                (q : RobinEnergyCompletion.Space I dA ds)) +
              inner ℝ (RobinEnergyCompletion.boundary I dA ds w)
                (RobinEnergyCompletion.boundary I dA ds
                  (q : RobinEnergyCompletion.Space I dA ds))) ∧
          ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let dA : Measure M := Pointwise.riemannianMeasure I (b).addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  let ds := boundaryMeasure e C metric hb
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
  apply dtn_domain_eq_of_core_conormal_estimate e metric C hb hcomponent hM
    P Q R hE scale A T hfactor c
  intro v ρ hρ
  obtain ⟨w, n, hw, hpair, hn⟩ := hgreen v
  let load : BoundaryL2 e C metric hb :=
    n + RobinEnergyCompletion.boundary I dA ds w
  have hresponse : CompactIntrinsicRobin.response e C metric hb load =
      RobinEnergyCompletion.boundary I dA ds w := by
    change RobinBoundaryResponse.response I dA ds load = _
    exact RobinBoundaryResponse.response_add_conormal_eq_boundary
      I dA ds n w hpair
  have hTload : T load = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (by norm_num : (1 : ℝ) ≤ 3 / 2) v := by
    apply A.physical_injective zero_le_one
    calc
      A.physical zero_le_one (T load) =
          CompactIntrinsicRobin.response e C metric hb load :=
        DFunLike.congr_fun hfactor load
      _ = RobinEnergyCompletion.boundary I dA ds w := hresponse
      _ = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := hw
      _ = A.physical zero_le_one
          (A.inclusion zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (by norm_num : (1 : ℝ) ≤ 3 / 2) v) :=
        (A.physical_inclusion zero_le_one
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v).symm
  let instV : NormedSpace ℝ
      (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  have hTinj : Injective T :=
    @DenseCoreRobinSurjectivity.lift_injective
      (A.Space (zero_le_one : (0 : ℝ) ≤ 1))
      (BoundaryL2 e C metric hb) inferInstance instV inferInstance inferInstance
      (A.physical zero_le_one) T (CompactIntrinsicRobin.response e C metric hb)
      hfactor (CompactIntrinsicRobin.properties e C metric hb).2.2.2.1
  have hρload : ρ = load := hTinj (hρ.trans hTload.symm)
  calc
    ‖ρ - CompactIntrinsicRobin.response e C metric hb ρ‖ = ‖n‖ := by
      rw [hρload, hresponse]
      simp [load]
    _ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖ := hn

set_option maxHeartbeats 3000000 in
/-- In the geometric Poisson construction, existence and the exact Green
pairing are already proved.  Consequently the only remaining input for the
exact domain is a uniform `L²` estimate for any conormal realizing that
proved pairing. -/
theorem dtn_domain_eq_of_green_conormal_estimate
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M) [CompactSpace M]
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hbound :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure I (b).addHaar b
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
      let ds := boundaryMeasure e C metric hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
      ∀ (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
        (w : RobinEnergyCompletion.Space I dA ds) (n : Lp ℝ 2 ds),
        RobinEnergyCompletion.boundary I dA ds w =
            A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v →
        (∀ q : RobinEnergySeminorm.Test I dA ds,
          inner ℝ w (q : RobinEnergyCompletion.Space I dA ds) =
            inner ℝ n (RobinEnergyCompletion.boundary I dA ds
              (q : RobinEnergyCompletion.Space I dA ds)) +
            inner ℝ (RobinEnergyCompletion.boundary I dA ds w)
              (RobinEnergyCompletion.boundary I dA ds
                (q : RobinEnergyCompletion.Space I dA ds))) →
        ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  apply dtn_domain_eq_of_bounded_green_conormal e metric C hb hcomponent hM
    P Q R hE scale A T hfactor c
  intro instMetric instContinuous dA instFinite ds instDsFinite v
  obtain ⟨w, n, hw, hpair⟩ :=
    green_conormal_on_threeHalf_core e metric C hb hcomponent hM
      P Q R hE scale A v
  exact ⟨w, n, hw, hpair, hbound v w n hw hpair⟩

set_option maxHeartbeats 3000000 in
/-- The remaining estimate may use the complete physical harmonic package:
the scalar representative, its weak differential, the Robin pairing, and
the source-free global Green identity are all retained from the geometric
construction. -/
theorem dtn_domain_eq_of_harmonic_global_conormal_estimate
    (metric : ContMDiffRiemannianMetric I 1 E
      (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    (hM : Nonempty M) [CompactSpace M]
    {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (R : Plateau Q) (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (T : BoundaryL2 e C metric hb →L[ℝ]
      A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T =
      CompactIntrinsicRobin.response e C metric hb)
    (c : ℝ)
    (hbound :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let _ : IsContMDiffRiemannianBundle I 1 E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure I (b).addHaar b
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
      let ds := boundaryMeasure e C metric hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
      ∀ (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2))
        (w : RobinEnergyCompletion.Space I dA ds) (f : M → ℝ)
        (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (n : Lp ℝ 2 ds),
        RobinEnergyCompletion.boundary I dA ds w =
            A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v →
        RiemannianPoissonHarmonicGreen.HasHarmonicGlobalConormal
          e dA ds w f G n →
        ‖n‖ ≤ c * ‖A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v‖) :
    (CompactIntrinsicRobinOperator.dtn e C metric hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  apply dtn_domain_eq_of_bounded_green_conormal e metric C hb hcomponent hM
    P Q R hE scale A T hfactor c
  intro instMetric instContinuous dA instFinite ds instDsFinite v
  letI : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨w₀, w, f, G, n, _hw, hboundary, _hcorrection, hglobal,
    _hdecomposition⟩ :=
    RiemannianPoissonHarmonicGreen.exists_harmonic_lift_global_green
      e metric C hb hcomponent hM P Q R hE scale A v
  have hglobal' := hglobal
  obtain ⟨_Tread, _hOnTests, _hreads, _hdiff, _hmem, _henergy, hpair,
    _hgreen⟩ := hglobal'
  exact ⟨w, n, hboundary, hpair,
    hbound v w f G n hboundary hglobal⟩

end SteklovLean.RiemannianPoissonHarmonicRobinCore

/-! Axiom audit. -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.green_conormal_on_threeHalf_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.green_conormal_on_threeHalf_core

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.threeHalf_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.threeHalf_core

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.denseRange_prescribed_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.denseRange_prescribed_lift

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.exists_dense_prescribed_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.exists_dense_prescribed_lift

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_reverse_conormal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_reverse_conormal_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_core_conormal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_core_conormal_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_bounded_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_bounded_green_conormal

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_green_conormal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_green_conormal_estimate

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_harmonic_global_conormal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRobinCore.dtn_domain_eq_of_harmonic_global_conormal_estimate
