module

public import SteklovLean.HalfSpaceInteriorApproxUniformEnergy
public import SteklovLean.HalfSpaceLocalEnergyBound
public import SteklovLean.HalfSpaceWeakDifferenceIdentification
public import SteklovLean.HalfSpaceMixedWeakBridge

@[expose] public section

/-!
# Tangential weak derivatives from uniform half-space energy

The boundary energy estimate is converted into actual local `L²` weak
tangential derivatives.  This is the compactness step after the uniform
difference quotient bound and before normal-flux recovery.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

namespace SteklovLean.HalfSpaceUniformEnergyTangentialDerivative

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference

local notation "ν" => volume.restrict upperHalfPlane

/-- Arbitrary finite-family form of tangential compactness.  A single
weighted energy bound produces all weak tangential derivatives on one common
closed ball, independently of the size of the symmetric derivative layer. -/
theorem exists_local_derivatives_finite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (J : ι → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν)
    (hJ1 : ∀ i, Integrable (J i) ν)
    (δ N : ℝ) (hδ : 0 < δ) (hN : 0 ≤ N)
    (hbound : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x, (η x) ^ 2 *
        ∑ i : ι, (difference (J i) a x) ^ 2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∃ G : ι → CoordinatePlane → ℝ,
        ∀ i : ι,
          MemLp (G i) 2 ((ν).restrict (Metric.closedBall z r)) ∧
          (∫ x in Metric.closedBall z r, (G i x) ^ 2 ∂ν) ≤ N ∧
          ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ →
            HasCompactSupport φ → tsupport φ ⊆ Metric.closedBall z r →
            IntegrableOn (fun x ↦ G i x * φ x) (Metric.closedBall z r) ν ∧
            IntegrableOn
              (fun x ↦ J i x * fderiv ℝ φ x (coordinateAxis 1))
              (Metric.closedBall z r) ν ∧
            (∫ x in Metric.closedBall z r, G i x * φ x ∂ν) =
              -(∫ x in Metric.closedBall z r,
                J i x * fderiv ℝ φ x (coordinateAxis 1) ∂ν) := by
  obtain ⟨r, hr, hplateau, hlocal⟩ :=
    HalfSpaceLocalEnergyBound.exists_neighborhood_before_data_finite
      (ι := ι) η hη hηc z hone
  have hcomponent := hlocal J hJ δ N hbound
  have hex (i : ι) := HalfSpaceWeakDifferenceIdentification.exists_derivative
    (Metric.closedBall z r) (J i) (hJ i) (hJ1 i) δ N hδ hN
    (fun a ha ↦ (hcomponent a ha i).2)
  choose G hG using hex
  exact ⟨r, hr, hplateau, G, hG⟩

/-- Finite-family uniform energy directly yields the local weak tangential
links required by a symmetric top gain. -/
theorem exists_local_weak_derivatives_finite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (J : ι → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν)
    (hJ1 : ∀ i, Integrable (J i) ν)
    (δ N : ℝ) (hδ : 0 < δ) (hN : 0 ≤ N)
    (hbound : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x, (η x) ^ 2 *
        ∑ i : ι, (difference (J i) a x) ^ 2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∃ G : ι → CoordinatePlane → ℝ,
        ∀ i : ι,
          MemLp (G i) 2 ((ν).restrict (Metric.closedBall z r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (J i) (G i) (coordinateAxis 1)
            (Metric.closedBall z r ∩ openUpperHalfPlane) := by
  obtain ⟨r, hr, hplateau, G, hG⟩ :=
    exists_local_derivatives_finite η hη hηc z hone J hJ hJ1
      δ N hδ hN hbound
  refine ⟨r, hr, hplateau, G, fun i ↦ ⟨(hG i).1, ?_⟩⟩
  exact HalfSpaceMixedWeakBridge.interior (coordinateAxis 1)
    ((hJ i).restrict (Metric.closedBall z r)) (hG i).1
    (fun φ hφ hφc hφs ↦ ((hG i).2.2 φ hφ hφc hφs).2.2)

/-- Componentwise finite-family compactness.  Each field may have its own
positive step range and energy constant; the common localization radius is
chosen first from the cutoff plateau and is therefore independent of those
analytic constants.  This is the direct interface for iterating a scalar
one-sided elliptic estimate over a symmetric derivative layer. -/
theorem exists_local_weak_derivatives_componentwise_finite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (J : ι → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν)
    (hJ1 : ∀ i, Integrable (J i) ν)
    (hbound : ∀ i : ι, ∃ δ N : ℝ, 0 < δ ∧ 0 ≤ N ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        (∫ x, (η x) ^ 2 * (difference (J i) a x) ^ 2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∃ G : ι → CoordinatePlane → ℝ,
        ∀ i : ι,
          MemLp (G i) 2 ((ν).restrict (Metric.closedBall z r)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (J i) (G i) (coordinateAxis 1)
            (Metric.closedBall z r ∩ openUpperHalfPlane) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hone
  have hclosed : ∀ x ∈ Metric.closedBall z (r / 2), η x = 1 := by
    intro x hx
    exact hball (lt_of_le_of_lt hx (by linarith))
  have hex (i : ι) : ∃ G : CoordinatePlane → ℝ,
      MemLp G 2 ((ν).restrict (Metric.closedBall z (r / 2))) ∧
      ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ →
        tsupport φ ⊆ Metric.closedBall z (r / 2) →
        IntegrableOn (fun x ↦ G x * φ x) (Metric.closedBall z (r / 2)) ν ∧
        IntegrableOn
          (fun x ↦ J i x * fderiv ℝ φ x (coordinateAxis 1))
          (Metric.closedBall z (r / 2)) ν ∧
        (∫ x in Metric.closedBall z (r / 2), G x * φ x ∂ν) =
          -(∫ x in Metric.closedBall z (r / 2),
            J i x * fderiv ℝ φ x (coordinateAxis 1) ∂ν) := by
    obtain ⟨δ, N, hδ, hN, hb⟩ := hbound i
    have hlocal : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        (∫ x in Metric.closedBall z (r / 2),
          (difference (J i) a x) ^ 2 ∂ν) ≤ N := by
      intro a ha
      have hc := HalfSpaceLocalEnergyBound.component_single
        η hη hηc (J i) (hJ i) measurableSet_closedBall hclosed a
      exact hc.2.trans (hb a ha)
    obtain ⟨G, hGLp, _, hGweak⟩ :=
      HalfSpaceWeakDifferenceIdentification.exists_derivative
        (Metric.closedBall z (r / 2)) (J i) (hJ i) (hJ1 i)
        δ N hδ hN hlocal
    exact ⟨G, hGLp, hGweak⟩
  choose G hG using hex
  refine ⟨r / 2, by linarith, hclosed, G, fun i ↦ ⟨(hG i).1, ?_⟩⟩
  exact HalfSpaceMixedWeakBridge.interior (coordinateAxis 1)
    ((hJ i).restrict (Metric.closedBall z (r / 2))) (hG i).1
    (fun φ hφ hφc hφs ↦ ((hG i).2 φ hφ hφc hφs).2.2)

/-- The componentwise compactness representatives can be zero-extended from
their common closed ball.  The resulting family is globally `L²` on the
closed upper half-plane and keeps the same weak tangential links on the
interior of that ball, exactly as required for a new symmetric jet layer. -/
theorem exists_global_local_weak_derivatives_componentwise_finite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (J : ι → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν)
    (hJ1 : ∀ i, Integrable (J i) ν)
    (hbound : ∀ i : ι, ∃ δ N : ℝ, 0 < δ ∧ 0 ≤ N ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        (∫ x, (η x) ^ 2 * (difference (J i) a x) ^ 2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∃ G : ι → CoordinatePlane → ℝ,
        (∀ i, MemLp (G i) 2 ν) ∧
        ∀ i,
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (J i) (G i) (coordinateAxis 1)
            (Metric.closedBall z r ∩ openUpperHalfPlane) := by
  obtain ⟨r, hr, hplateau, G, hG⟩ :=
    exists_local_weak_derivatives_componentwise_finite
      η hη hηc z hone J hJ hJ1 hbound
  let K := Metric.closedBall z r
  let G' : ι → CoordinatePlane → ℝ := fun i ↦ K.indicator (G i)
  have hGLp (i : ι) : MemLp (G' i) 2 ν := by
    exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr (hG i).1
  have htarget (i : ι) : ∀ x ∈ K ∩ openUpperHalfPlane,
      G i x = G' i x := by
    intro x hx
    exact (indicator_of_mem hx.1 (G i)).symm
  refine ⟨r, hr, hplateau, G', hGLp, fun i ↦ ?_⟩
  exact (hG i).2.congr_on (fun _ _ ↦ rfl) (htarget i)

/-- A cutoff equal to one near a point converts its weighted uniform energy
bound into one local weak tangential derivative for every gradient component.
-/
theorem exists_local_derivatives
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hηc : HasCompactSupport η)
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1)
    (J : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν)
    (hJ1 : ∀ i, Integrable (J i) ν)
    (δ N : ℝ) (hδ : 0 < δ) (hN : 0 ≤ N)
    (hbound : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x, (η x) ^ 2 *
        ∑ i : Fin 2, (difference (J i) a x) ^ 2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∃ G : Fin 2 → CoordinatePlane → ℝ,
        ∀ i : Fin 2,
          MemLp (G i) 2 ((ν).restrict (Metric.closedBall z r)) ∧
          (∫ x in Metric.closedBall z r, (G i x) ^ 2 ∂ν) ≤ N ∧
          ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ →
            HasCompactSupport φ → tsupport φ ⊆ Metric.closedBall z r →
            IntegrableOn (fun x ↦ G i x * φ x) (Metric.closedBall z r) ν ∧
            IntegrableOn
              (fun x ↦ J i x * fderiv ℝ φ x (coordinateAxis 1))
              (Metric.closedBall z r) ν ∧
            (∫ x in Metric.closedBall z r, G i x * φ x ∂ν) =
              -(∫ x in Metric.closedBall z r,
                J i x * fderiv ℝ φ x (coordinateAxis 1) ∂ν) := by
  obtain ⟨r, hr, hplateau, hlocal⟩ :=
    HalfSpaceLocalEnergyBound.exists_neighborhood_before_data
      η hη hηc z hone
  have hcomponent := hlocal J hJ δ N hbound
  have hex (i : Fin 2) := HalfSpaceWeakDifferenceIdentification.exists_derivative
    (Metric.closedBall z r) (J i) (hJ i) (hJ1 i) δ N hδ hN
    (fun a ha ↦ (hcomponent a ha i).2)
  choose G hG using hex
  exact ⟨r, hr, hplateau, G, hG⟩

end SteklovLean.HalfSpaceUniformEnergyTangentialDerivative

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives

/-- info: 'SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_derivatives_finite

/-- info: 'SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_finite

/-- info: 'SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_componentwise_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_local_weak_derivatives_componentwise_finite

/-- info: 'SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_global_local_weak_derivatives_componentwise_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUniformEnergyTangentialDerivative.exists_global_local_weak_derivatives_componentwise_finite

end AxiomCheck
