module

public import SteklovLean.HalfSpaceTangentialGreenMultiplier
public import SteklovLean.HalfSpaceDirichletOddExtension
public import SteklovLean.OddSmoothApproximation
public import SteklovLean.FullChartGlobalZeroTraceLocal
public import SteklovLean.WholePlaneWeakW22Elliptic
public import SteklovLean.FullChartBoundaryFrozenNormalizer

@[expose] public section

/-!
# Partition-localized odd extensions in boundary charts

Each genuine line weight is lifted constantly in the normal direction and
multiplied into the actual coordinate Green carrier.  A zero global value
trace then kills both seam data of this product, so the exact odd extension
is available for every member of the finite boundary partition.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryLocalizedOddExtension

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas
open AffineHaarWeakTransport FullChartAffineWeakJet FullChartBoundaryDensity
open FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartBoundaryLocalizationSystem FullChartCompactBoundaryCompatibility
open FullChartBoundaryGreen FullChartBoundaryTraceOperator
open FullChartGlobalBoundaryMeasure FullChartGlobalZeroTraceLocal
open FullChartBoundaryJetSystem HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceGreenMultiplier HalfSpaceTangentialGreenMultiplier
open HalfSpaceDirichletOddExtension
open OddSmoothApproximation
open WholePlaneWeakW22Elliptic
open FullChartBoundaryFrozenNormalizer

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "X" => Domain e μ C F rho δ hE

/-- Value slot of the genuine tangentially localized coordinate jet. -/
noncomputable def localizedCoordinateValue {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) : CoordinatePlane → ℝ :=
  HalfSpaceGreenMultiplier.mulValue
    (HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i))
    (coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)

/-- First-order slots of the genuine tangentially localized coordinate jet. -/
noncomputable def localizedCoordinateFirst {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) : Fin 2 → CoordinatePlane → ℝ :=
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  HalfSpaceGreenMultiplier.mulFirst
    (HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i))
    (coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)
    (fun m ↦ v.2.1 m)

/-- Ordered second slots of the genuinely partition-localized coordinate
jet, named separately so downstream principal-part identities can refer to
the exact upper-half-plane Hessian without unfolding the Green package. -/
noncomputable def localizedCoordinateSecond {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) : Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let a := tangentialLift (weight e C P Q i)
  mulSecond a f (fun m ↦ v.2.1 m) (fun m n ↦ v.2.2 m n)

/-- The extra tangential partition weight contributes only its explicit
Leibniz commutator to the physical principal contraction. -/
theorem boundaryFlux_contract_localizedCoordinateSecond {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) (y : CoordinatePlane) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
    let a := tangentialLift (weight e C P Q i)
    let A := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
    (∑ kl : Fin 2 × Fin 2,
      A kl.1 kl.2 y *
        localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i
          kl.1 kl.2 y) =
      a y * (∑ kl : Fin 2 × Fin 2,
        A kl.1 kl.2 y * v.2.2 kl.1 kl.2 y) +
      principalCommutator A a f (fun k ↦ v.2.1 k) y := by
  dsimp only [localizedCoordinateSecond]
  exact sum_mulSecond_eq_mul_sum_add_principalCommutator
    (fun k l q ↦ boundaryFluxMatrixAt e C F (P i)
      ((affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)).symm q) k l)
    (tangentialLift (weight e C P Q i))
    (coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)
    (fun m ↦ (coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x).2.1 m)
    (fun m n ↦ (coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x).2.2 m n) y

/-- The tangential partition commutator is locally `L²` on the actual
affine image of the compact physical buffer.  Its proof uses only the value
and first coordinate readings, together with continuity of the genuine
boundary flux matrix up to the model boundary. -/
theorem localizedPrincipalCommutator_memLp_restrict_buffer {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
    let a := tangentialLift (weight e C P Q i)
    let A := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
    MemLp (principalCommutator A a f (fun k ↦ v.2.1 k)) 2
      (volume.restrict (T '' (P i).buffer)) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let a := tangentialLift (weight e C P Q i)
  let A := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
  have hK : IsCompact (T '' (P i).buffer) :=
    (P i).compact_buffer.image T.continuous
  have hA (k l : Fin 2) : ContinuousOn (A k l) (T '' (P i).buffer) := by
    apply (boundaryFluxMatrixAt_apply_continuousOn e C F (P i) k l).comp
      T.symm.continuous.continuousOn
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [T.symm_apply_apply]
    exact (P i).buffer_subset_target hz
  have ha : ContDiff ℝ ∞ a := tangentialLift_contDiff (smooth_weight e C P Q i)
  have ha1 (k : Fin 2) : ContinuousOn
      (fun y ↦ fderiv ℝ a y (coordinateAxis k)) (T '' (P i).buffer) :=
    (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis k)).continuous.continuousOn
  have ha2 (k l : Fin 2) : ContinuousOn
      (fun y ↦ fderiv ℝ (fun q ↦ fderiv ℝ a q (coordinateAxis k)) y
        (coordinateAxis l)) (T '' (P i).buffer) :=
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis k))
        (coordinateAxis l)).continuous.continuousOn
  apply principalCommutator_memLp_restrict_compact hK hA ha1 ha2
  · exact (coordinateValue_memLp e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x).restrict _
  · intro k
    exact (Lp.memLp (v.2.1 k)).restrict _

/-- Since the localized value and first slots vanish off the affine buffer,
the tangential partition commutator is an honest whole-plane `L²` function. -/
theorem localizedPrincipalCommutator_memLp {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
    let a := tangentialLift (weight e C P Q i)
    let A := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
    MemLp (principalCommutator A a f (fun k ↦ v.2.1 k)) 2 volume := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let a := tangentialLift (weight e C P Q i)
  let A := fun k l q ↦ boundaryFluxMatrixAt e C F (P i) (T.symm q) k l
  let q := principalCommutator A a f (fun k ↦ v.2.1 k)
  have hK : IsCompact (T '' (P i).buffer) :=
    (P i).compact_buffer.image T.continuous
  have hm : MemLp q 2 (volume.restrict (T '' (P i).buffer)) :=
    localizedPrincipalCommutator_memLp_restrict_buffer
      e μ C F rho δ hE hrho hpos P Q x i
  have hi : MemLp ((T '' (P i).buffer).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hm
  have hJ := FullChartBoundaryTraceSupport.coordinateJet_zero_off_buffer
    e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff
      (P i).modelPoint x
  have hv : (v.1 : CoordinatePlane → ℝ) =ᵐ[volume] f :=
    coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  apply hi.ae_eq
  filter_upwards [hJ, hv] with y hy hvy
  by_cases hyK : y ∈ T '' (P i).buffer
  · exact indicator_of_mem hyK q
  · have hzero := hy hyK
    have hfzero : f y = 0 := hvy.symm.trans hzero.1
    change coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x y = 0 at hfzero
    simp only [indicator_of_notMem hyK, q, principalCommutator,
      hfzero, hzero.2.1, mul_zero, add_zero, Finset.sum_const_zero]

/-- The exact Green carrier obtained by multiplying the chart carrier by
the normal-constant lift of its genuine partition weight. -/
noncomputable def localizedCoordinateGreen {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) :
    UpperGreenW22Data
      (HalfSpaceGreenMultiplier.mulValue
        (HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i))
        (coordinateValue e μ C F rho δ hE (P i).chartIndex
          (K := (P i).buffer) (P i).cutoff (P i).modelPoint x))
      (HalfSpaceGreenMultiplier.mulFirst
        (HalfSpaceTangentialGreenMultiplier.tangentialLift (weight e C P Q i))
        (coordinateValue e μ C F rho δ hE (P i).chartIndex
          (K := (P i).buffer) (P i).cutoff (P i).modelPoint x)
        (fun m ↦ (coordinateJet e μ C F rho δ hE hrho hpos
          (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
          (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x).2.1 m))
      (localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i) :=
  SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential
    (coordinateGreen e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
      (P i).support_interior (P i).modelPoint_mem_frontier)
    (smooth_weight e C P Q i) (compact_weight e C P Q i)

/-- Before reflection, all seven multiplied slots retain the compact affine
buffer support of the original coordinate jet. -/
theorem localizedCoordinateGreen_zero_off_buffer {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    (x : X) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
      (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
    let a := tangentialLift (weight e C P Q i)
    ∀ᵐ y ∂(volume : Measure CoordinatePlane), y ∉ T '' (P i).buffer →
      mulValue a f y = 0 ∧ (∀ k, mulFirst a f (fun m ↦ v.2.1 m) k y = 0) ∧
        ∀ k l, mulSecond a f (fun m ↦ v.2.1 m) (fun m n ↦ v.2.2 m n) k l y = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let a := tangentialLift (weight e C P Q i)
  have hJ := FullChartBoundaryTraceSupport.coordinateJet_zero_off_buffer
    e μ C F rho δ hE hrho hpos (P i).chartIndex (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff
      (P i).modelPoint x
  have hv : (v.1 : CoordinatePlane → ℝ) =ᵐ[volume] f :=
    coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  filter_upwards [hJ, hv] with y hy hvy hnot
  have hzero := hy hnot
  have hfzero : f y = 0 := hvy.symm.trans hzero.1
  change coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x y = 0 at hfzero
  constructor
  · simp only [mulValue, hfzero, mul_zero]
  constructor
  · intro k
    simp only [mulFirst, hfzero, hzero.2.1 k, mul_zero, add_zero]
  · intro k l
    simp only [mulSecond, hfzero, hzero.2.1 k, hzero.2.1 l, hzero.2.2 k l,
      mul_zero, add_zero]

/-- Both seam traces of the partition-localized carrier vanish when the
global physical Dirichlet trace is zero. -/
theorem localizedCoordinateGreen_trace_zero {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    (localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i).valueTrace
        =ᵐ[volume] (0 : ℝ → ℝ) ∧
      (localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i).firstTrace 1
        =ᵐ[volume] (0 : ℝ → ℝ) := by
  let G := coordinateGreen e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    (P i).support_interior (P i).modelPoint_mem_frontier
  have hvrep : (valueTrace e μ C F rho δ hE hrho hpos (P i) x : ℝ → ℝ)
      =ᵐ[volume] G.valueTrace :=
    coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
      (P i).support_interior (P i).modelPoint_mem_frontier
  have htrep : (firstTrace e μ C F rho δ hE hrho hpos (P i) 1 x : ℝ → ℝ)
      =ᵐ[volume] G.firstTrace 1 :=
    coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
      (P i).support_interior (P i).modelPoint_mem_frontier 1
  have hv := weighted_valueTrace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q V N hread x hx i
  have hdv := weightedDerivative_valueTrace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q V N hread x hx i
  have ht := weighted_firstTrace_tangential_zero e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  have hvraw : (fun t ↦ weight e C P Q i t * G.valueTrace t) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
    filter_upwards [hv, hvrep] with t hzero hrep
    simpa only [Pi.zero_apply, ← hrep] using hzero
  have hdraw : (fun t ↦ deriv (weight e C P Q i) t * G.valueTrace t) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
    filter_upwards [hdv, hvrep] with t hzero hrep
    simpa only [Pi.zero_apply, ← hrep] using hzero
  have htraw : (fun t ↦ weight e C P Q i t * G.firstTrace 1 t) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
    filter_upwards [ht, htrep] with t hzero hrep
    simpa only [Pi.zero_apply, ← hrep] using hzero
  constructor
  · simp only [localizedCoordinateGreen,
      SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential,
      UpperGreenW22Data.mulSmoothOfMemLpTop, UpperGreenW22Data.mulSmooth]
    change mulValueTrace (tangentialLift (weight e C P Q i)) G.valueTrace
      =ᵐ[volume] (0 : ℝ → ℝ)
    unfold mulValueTrace
    simpa only [tangentialLift_boundary] using hvraw
  · simp only [localizedCoordinateGreen,
      SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential,
      UpperGreenW22Data.mulSmoothOfMemLpTop, UpperGreenW22Data.mulSmooth]
    change mulFirstTrace (tangentialLift (weight e C P Q i)) G.valueTrace
      G.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)
    unfold mulFirstTrace
    filter_upwards [htraw, hdraw] with t htzero hdz
    rw [tangentialLift_boundary, fderiv_tangentialLift (smooth_weight e C P Q i),
      if_pos rfl]
    simp only [boundaryPoint, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hdz ⊢
    rw [htzero, hdz]
    simp only [Pi.zero_apply, zero_add]

/-- Every finite boundary weight therefore has a genuine whole-plane weak
`W²,²` odd extension whose upper-half restriction is the exact cutoff product. -/
noncomputable def localizedOddExtension {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) : WholePlaneWeakW22 :=
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let htr := localizedCoordinateGreen_trace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22
    G htr.1 htr.2

/-- On the physical half-plane the localized odd extension is exactly the
original partition-localized coordinate jet, in all seven slots. -/
theorem localizedOddExtension_on_upper {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads
      e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    W.value y = localizedCoordinateValue e μ C F rho δ hE P Q x i y ∧
      (∀ k, W.first k y =
        localizedCoordinateFirst e μ C F rho δ hE hrho hpos P Q x i k y) ∧
      ∀ k l, W.second k l y =
        localizedCoordinateSecond e μ C F rho δ hE hrho hpos P Q x i k l y := by
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let htr := localizedCoordinateGreen_trace_zero
    e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  exact HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
    G htr.1 htr.2 hy

/-- The actual localized odd extension has one explicit compact support,
obtained by reflecting the affine image of the physical chart buffer. -/
theorem localizedOddExtension_zero_off_buffer {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∀ᵐ y ∂(volume : Measure CoordinatePlane),
      y ∉ oddReflectedSupport (T '' (P i).buffer) →
        W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let G := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let htr := localizedCoordinateGreen_trace_zero e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  have hz := localizedCoordinateGreen_zero_off_buffer e μ C F rho δ hE hrho hpos
    P Q x i
  have H := HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside
    G htr.1 htr.2 hz
  simpa only [localizedOddExtension, G, htr] using H

/-- The Fourier-ready readings of every localized odd extension share a
constructed compact support in the standard Euclidean plane. -/
theorem exists_compact_standard_support {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∃ K : Set StandardPlane, IsCompact K ∧
      ∀ᵐ y ∂volume, y ∉ K →
        standardValue W y = 0 ∧ (∀ k, standardFirst W k y = 0) ∧
          ∀ k l, standardSecond W k l y = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
  let S := oddReflectedSupport (T '' (P i).buffer)
  let A := affine FullChartBoundaryH2Rellich.planeEquiv 0
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  have hTK : IsCompact (T '' (P i).buffer) :=
    (P i).compact_buffer.image T.continuous
  have hS : IsCompact S := oddReflectedSupport_compact hTK
  have hz : ∀ᵐ y ∂(volume : Measure CoordinatePlane), y ∉ S →
      W.value y = 0 ∧ (∀ k, W.first k y = 0) ∧ ∀ k l, W.second k l y = 0 :=
    localizedOddExtension_zero_off_buffer e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
  refine ⟨A '' S, hS.image A.continuous, ?_⟩
  exact standard_zero_ae_outside W hz

/-- Each partition-localized zero-Dirichlet boundary reading has a genuine continuous scalar
representative after transport to the standard plane.  This is the local boundary regularity
input needed to glue the interior harmonic representative continuously up to the physical
boundary. -/
theorem exists_continuous_standard_representative {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∃ v : StandardPlane → ℝ, Continuous v ∧
      (standardValue W : StandardPlane → ℝ) =ᵐ[volume] v := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  obtain ⟨K, hK, hz⟩ := exists_compact_standard_support
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  exact WholePlaneWeakW22Elliptic.exists_continuous_standard_representative W hK hz

/-- In the actual affine boundary coordinates, the localized odd extension also has a continuous
representative agreeing almost everywhere with its value field. -/
theorem exists_continuous_coordinate_representative {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∃ v : CoordinatePlane → ℝ, Continuous v ∧ W.value =ᵐ[volume] v := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  obtain ⟨K, hK, hz⟩ := exists_compact_standard_support
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  exact WholePlaneWeakW22Elliptic.exists_continuous_representative_of_compact_support W hK hz

/-- The continuous coordinate representative of every localized zero-trace
odd extension vanishes pointwise on the physical boundary line. -/
theorem exists_continuous_coordinate_representative_zero_on_boundary {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    ∃ v : CoordinatePlane → ℝ, Continuous v ∧ W.value =ᵐ[volume] v ∧
      ∀ y, y 0 = 0 → v y = 0 := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  obtain ⟨v, hv, hae⟩ := exists_continuous_coordinate_representative
    e μ C F rho δ hE hrho hpos hboundary P Q J hwindow V N hread x hx i
  refine ⟨v, hv, hae, fun y hy ↦ ?_⟩
  apply continuous_ae_oddExtendValue_zero_on_boundary hv
    (f := localizedCoordinateValue e μ C F rho δ hE P Q x i) (x := y) ?_ hy
  simpa only [W, localizedOddExtension,
    UpperGreenW22Data.toOddWholePlaneWeakW22, oddExtendValue,
    localizedCoordinateGreen, localizedCoordinateValue,
    SteklovLean.HalfSpaceTangentialGreenMultiplier.UpperGreenW22Data.mulTangential,
    UpperGreenW22Data.mulSmoothOfMemLpTop, UpperGreenW22Data.mulSmooth] using hae

/-- The genuine partition-localized zero-trace extension satisfies the
whole-plane frozen constant-matrix elliptic estimate, with its compact-support
premise now constructed from the physical patch. -/
theorem localizedOdd_sum_norm_standardSecond_le_frozen {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
    {scale : ℝ} {hscale : 0 < scale}
    (J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hscale)
    (hwindow : ∀ i, coreParameters e C (P i) ⊆
      Ioo (-scale * Real.pi) (scale * Real.pi))
    (V N : X →L[ℝ] BoundaryL2 e C F hboundary)
    (hread : FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N)
    (x : X) (hx : V x = 0) (i : Fin r)
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hq0 : ∀ ξ, 0 ≤ FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C₀ * FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ)
    (hainv : (fun ξ : StandardPlane ↦
      (1 + FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ : ℂ)⁻¹).HasTemperateGrowth) :
    let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
      P Q J hwindow V N hread x hx i
    (∑ kl : Fin 2 × Fin 2, ‖standardSecond W kl.1 kl.2‖) ≤
      4 * ((2 * Real.pi) ^ 2 * C₀) *
        (‖standardValue W‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
          ‖FrozenEllipticDistributionH2.frozenReading A
            (fun k l ↦ RealLaplacianH2.complexifyL2 (standardSecond W k l))‖) := by
  let W := localizedOddExtension e μ C F rho δ hE hrho hpos hboundary
    P Q J hwindow V N hread x hx i
  obtain ⟨K, hK, hz⟩ := exists_compact_standard_support e μ C F rho δ hE hrho hpos
    hboundary P Q J hwindow V N hread x hx i
  exact sum_norm_standardSecond_le_frozen W A hK hz hq0 C₀ hC₀ hell hainv

end SteklovLean.FullChartBoundaryLocalizedOddExtension

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedCoordinateGreen_trace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedCoordinateGreen_trace_zero

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOddExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOddExtension

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOddExtension_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOddExtension_on_upper

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_standard_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_standard_representative

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_coordinate_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_coordinate_representative

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_coordinate_representative_zero_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_continuous_coordinate_representative_zero_on_boundary

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedCoordinateGreen_zero_off_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedCoordinateGreen_zero_off_buffer

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_compact_standard_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.exists_compact_standard_support

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOdd_sum_norm_standardSecond_le_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedOdd_sum_norm_standardSecond_le_frozen

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.boundaryFlux_contract_localizedCoordinateSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.boundaryFlux_contract_localizedCoordinateSecond

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedPrincipalCommutator_memLp_restrict_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedPrincipalCommutator_memLp_restrict_buffer

/-- info: 'SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedPrincipalCommutator_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLocalizedOddExtension.localizedPrincipalCommutator_memLp
