module

public import SteklovLean.CompactIntrinsicRobinOperator
public import SteklovLean.RiemannianRobinPrescribedH1
public import SteklovLean.RiemannianPhysicalSobolevDensity
public import SteklovLean.RobinResponseDomainCriterion

@[expose] public section

/-!
# The remaining physical-domain criterion for the intrinsic Robin operator

This specializes the abstract range criterion to the actual boundary measure,
physical `H¹` localization and intrinsic Robin response.  It records exactly
what remains to identify the domain of `K_g⁻¹ - I` with physical `H¹`.
-/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 300000

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.CompactIntrinsicRobinPhysicalDomain

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure
open RiemannianPhysicalSobolevSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "X" => BoundaryL2 e C g hb
local notation "K" => CompactIntrinsicRobin.response e C g hb
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- For the actual intrinsic response and any prescribed physical `H¹`
localization, equality of the exact operator domain with physical `H¹` is
equivalent to surjectivity of the already constructed regularizing lift. -/
theorem dtn_domain_eq_iff_surjective
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
        LinearMap.range (A.physical zero_le_one).toLinearMap ↔
      Surjective T := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  rw [CompactIntrinsicRobinOperator.dtn_domain]
  exact @RobinResponseDomainCriterion.range_eq_iff_surjective _ _ inferInstance instV
    inferInstance inferInstance
    (A.physical zero_le_one) T K (A.physical_injective zero_le_one) hfactor

/-- A bounded physical Robin load `D(v)` with response equal to `v` closes
the reverse inclusion and hence identifies the exact operator domain. -/
theorem dtn_domain_eq_of_load
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (D : A.Space (zero_le_one : (0 : ℝ) ≤ 1) →L[ℝ] X)
    (hload : ∀ v, K (D v) = A.physical zero_le_one v) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  rw [CompactIntrinsicRobinOperator.dtn_domain]
  exact @RobinResponseDomainCriterion.range_eq_of_load _ _ inferInstance instV
    inferInstance inferInstance
    (A.physical zero_le_one) T K hfactor D hload

/-- It is enough to construct a bounded physical conormal on `H¹`, prove
the Robin identity on response traces, and prove those traces dense in the
physical `H¹` topology.  The resulting load is `N + physical`. -/
theorem dtn_domain_eq_of_dense_conormal
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (N : A.Space (zero_le_one : (0 : ℝ) ≤ 1) →L[ℝ] X)
    (hdense : DenseRange T) (hconormal : ∀ ρ, N (T ρ) = ρ - K ρ) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  rw [CompactIntrinsicRobinOperator.dtn_domain]
  exact @RobinResponseDomainCriterion.range_eq_of_dense_conormal _ _ inferInstance instV
    inferInstance inferInstance (A.physical zero_le_one) T K
    (A.physical_injective zero_le_one) hfactor N hdense hconormal

/-- The actual candidate physical conormal, obtained by extending
`ρ ↦ ρ - K_gρ` from a dense Robin-response core under the reverse estimate. -/
noncomputable def physicalConormal
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖) :
    A.Space (zero_le_one : (0 : ℝ) ≤ 1) →L[ℝ] X := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  exact @RobinResponseDomainCriterion.conormalExtension _ _ inferInstance instV
    inferInstance inferInstance inferInstance T K hdense c hbound

/-- The extended physical conormal has the exact Robin value on every load. -/
theorem physicalConormal_apply
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖) (ρ : X) :
    physicalConormal e C g hb A T hdense c hbound (T ρ) = ρ - K ρ := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  exact @RobinResponseDomainCriterion.conormalExtension_apply _ _ inferInstance instV
    inferInstance inferInstance inferInstance T K hdense c hbound ρ

/-- The extended physical conormal satisfies the exact Robin equation on
every physical `H¹` datum.  This is the response identity consumed by the
conformal unbounded-DtN bridge. -/
theorem response_physicalConormal_add_physical
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖)
    (v : A.Space (zero_le_one : (0 : ℝ) ≤ 1)) :
    K (physicalConormal e C g hb A T hdense c hbound v +
        A.physical zero_le_one v) = A.physical zero_le_one v := by
  let instV : NormedSpace ℝ
      (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  exact @RobinResponseDomainCriterion.response_robinLoad_eq_of_dense
    (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) X
    inferInstance instV inferInstance inferInstance
    (A.physical zero_le_one) T K hfactor
    (physicalConormal e C g hb A T hdense c hbound) hdense
    (physicalConormal_apply e C g hb A T hdense c hbound) v

/-- Every physical `H¹` datum belongs to the honest range domain of the
intrinsic DtN, with the witness supplied by its Robin load. -/
theorem physical_mem_dtn_domain
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖)
    (v : A.Space (zero_le_one : (0 : ℝ) ≤ 1)) :
    A.physical zero_le_one v ∈
      (CompactIntrinsicRobinOperator.dtn e C g hb).domain := by
  let load : X := physicalConormal e C g hb A T hdense c hbound v +
    A.physical zero_le_one v
  have hresponse := response_physicalConormal_add_physical
    e C g hb A T hfactor hdense c hbound v
  rw [← hresponse]
  exact CompactIntrinsicRobinOperator.response_mem_domain e C g hb load

/-- On the exact physical domain, the intrinsic unbounded DtN acts by the
extended physical conormal. -/
theorem dtn_physical_eq_physicalConormal
    [CompactSpace M]
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖)
    (v : A.Space (zero_le_one : (0 : ℝ) ≤ 1)) :
    CompactIntrinsicRobinOperator.dtn e C g hb
        ⟨A.physical zero_le_one v,
          physical_mem_dtn_domain e C g hb A T hfactor hdense c hbound v⟩ =
      physicalConormal e C g hb A T hdense c hbound v := by
  let N := physicalConormal e C g hb A T hdense c hbound
  let load : X := N v + A.physical zero_le_one v
  have hresponse : K load = A.physical zero_le_one v := by
    exact response_physicalConormal_add_physical
      e C g hb A T hfactor hdense c hbound v
  let x : (CompactIntrinsicRobinOperator.dtn e C g hb).domain :=
    ⟨A.physical zero_le_one v,
      physical_mem_dtn_domain e C g hb A T hfactor hdense c hbound v⟩
  have hx : x = CompactResolverOperator.resolverValue K load := by
    apply Subtype.ext
    exact hresponse.symm
  change CompactResolverOperator.shiftedInverse K x = N v
  rw [hx, CompactResolverOperator.shiftedInverse_apply_resolver K
    (CompactIntrinsicRobin.properties e C g hb).2.2.2.1 load, hresponse]
  simp [load, N]

/-- Thus the two remaining analytic estimates—density of the response core
and the reverse conormal bound—identify the exact intrinsic operator domain
with physical `H¹`. -/
theorem dtn_domain_eq_of_inverse_estimate
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hdense : DenseRange T) (c : ℝ)
    (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  let instV : NormedSpace ℝ (A.Space (zero_le_one : (0 : ℝ) ≤ 1)) := inferInstance
  rw [CompactIntrinsicRobinOperator.dtn_domain]
  exact @RobinResponseDomainCriterion.range_eq_of_inverse_estimate _ _ inferInstance instV
    inferInstance inferInstance inferInstance (A.physical zero_le_one) T K
    (A.physical_injective zero_le_one) hfactor hdense c hbound

/-- It is enough to solve the Robin lifting equation on the intrinsic
physical `H³/²` core: that core is already dense in physical `H¹`. -/
theorem denseRange_of_threeHalf_core
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hcore : ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ∃ ρ : X, T ρ = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) v) :
    DenseRange T := by
  apply (RiemannianPhysicalSobolevDensity.denseRange_inclusion e C g hb A).mono
  rintro _ ⟨v, rfl⟩
  exact hcore v

/-- Consequently, solvability on the dense `H³/²` core together with the
reverse conormal estimate identifies the exact intrinsic DtN domain. -/
theorem dtn_domain_eq_of_threeHalf_core
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hcore : ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ∃ ρ : X, T ρ = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) v)
    (c : ℝ) (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap :=
  dtn_domain_eq_of_inverse_estimate e C g hb A T hfactor
    (denseRange_of_threeHalf_core e C g hb A T hcore) c hbound

/-- A global `L²` conormal Green pairing for every harmonic lift on the
physical `H³/²` core supplies the load required by `threeHalf_core`: the load
is exactly `conormal + boundary`.  Riesz uniqueness then forces the intrinsic
Robin response to return the prescribed boundary field. -/
theorem threeHalf_core_of_green_conormal
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hgreen :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure I (b).addHaar b
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
      let ds := boundaryMeasure e C g hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hb).1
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
                  (q : RobinEnergyCompletion.Space I dA ds))) :
    ∀ v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ∃ ρ : X, T ρ = A.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (1 : ℝ) ≤ 3 / 2) v := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let dA : Measure M :=
    Pointwise.riemannianMeasure (M := M) I (b).addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  let ds := boundaryMeasure e C g hb
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hb).1
  intro v
  obtain ⟨w, n, hwboundary, hwpair⟩ := hgreen v
  let ρ : X := n + RobinEnergyCompletion.boundary I dA ds w
  have hresponse : K ρ = RobinEnergyCompletion.boundary I dA ds w := by
    change RobinBoundaryResponse.response I dA ds ρ = _
    exact RobinBoundaryResponse.response_add_conormal_eq_boundary
      I dA ds n w hwpair
  refine ⟨ρ, A.physical_injective zero_le_one ?_⟩
  calc
    A.physical zero_le_one (T ρ) = K ρ := DFunLike.congr_fun hfactor ρ
    _ = RobinEnergyCompletion.boundary I dA ds w := hresponse
    _ = A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := hwboundary
    _ = A.physical zero_le_one
        (A.inclusion zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (by norm_num : (1 : ℝ) ≤ 3 / 2) v) :=
      (A.physical_inclusion zero_le_one
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (by norm_num : (1 : ℝ) ≤ 3 / 2) v).symm

/-- Therefore the full exact physical `H¹` domain follows from two analytic
inputs only: the Green-conormal pairing on the concrete `H³/²` core and the
reverse conormal estimate on the already constructed response lift. -/
theorem dtn_domain_eq_of_threeHalf_green_conormal
    {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
    {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale)
    (T : X →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1))
    (hfactor : (A.physical zero_le_one).comp T = K)
    (hgreen :
      let _ : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E
          (fun p : M ↦ TangentSpace I p) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      let dA := Pointwise.riemannianMeasure I (b).addHaar b
      let _ : IsFiniteMeasureOnCompacts dA :=
        isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
      let ds := boundaryMeasure e C g hb
      let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C g hb).1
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
                  (q : RobinEnergyCompletion.Space I dA ds)))
    (c : ℝ) (hbound : ∀ ρ, ‖ρ - K ρ‖ ≤ c * ‖T ρ‖) :
    (CompactIntrinsicRobinOperator.dtn e C g hb).domain =
      LinearMap.range (A.physical zero_le_one).toLinearMap := by
  apply dtn_domain_eq_of_threeHalf_core e C g hb A T hfactor
    (threeHalf_core_of_green_conormal e C g hb A T hfactor hgreen) c hbound

/-- Intrinsic geometry supplies the factorizing `L² → H¹` lift in every
prescribed physical localization.  For this actual lift, the sole remaining
operator-domain obligation is its surjectivity. -/
theorem exists_lift_domain_criterion
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M)
    {r : ℕ} {P : Fin r → Patch I C} {Q : Partition I C P} {scale : ℝ}
    (A : Localization e C g hb P Q scale) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ T : BoundaryL2 e C g hb →L[ℝ] A.Space (zero_le_one : (0 : ℝ) ≤ 1),
      (A.physical zero_le_one).comp T = K ∧
      ((CompactIntrinsicRobinOperator.dtn e C g hb).domain =
          LinearMap.range (A.physical zero_le_one).toLinearMap ↔
        Surjective T) := by
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨T, hT⟩ :=
    RiemannianRobinPrescribedH1.exists_operator e g C hb hcomponent A
  exact ⟨T, hT, dtn_domain_eq_iff_surjective e C g hb A T hT⟩

end SteklovLean.CompactIntrinsicRobinPhysicalDomain

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_iff_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_iff_surjective

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_load

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_dense_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_dense_conormal

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.physicalConormal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.physicalConormal_apply

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.response_physicalConormal_add_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.response_physicalConormal_add_physical

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_physical_eq_physicalConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_physical_eq_physicalConormal

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_inverse_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_inverse_estimate

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.denseRange_of_threeHalf_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.denseRange_of_threeHalf_core

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_threeHalf_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_threeHalf_core

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.threeHalf_core_of_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.threeHalf_core_of_green_conormal

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_threeHalf_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.dtn_domain_eq_of_threeHalf_green_conormal

/-- info: 'SteklovLean.CompactIntrinsicRobinPhysicalDomain.exists_lift_domain_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactIntrinsicRobinPhysicalDomain.exists_lift_domain_criterion
