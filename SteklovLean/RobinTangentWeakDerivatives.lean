module

public import SteklovLean.RobinUniformDifferenceEnergy
public import SteklovLean.HalfSpaceCompactReadingL1

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.RobinTangentWeakDerivatives
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- Local L2 tangential weak derivatives of both literal first readings,
including tests reaching the physical boundary. This is only the tangential
part of second-order regularity, with no normal derivative slot. -/
def LocalDerivatives (J : Fin 2 → CoordinatePlane → ℝ) (z : CoordinatePlane) : Prop :=
  ∃ s Q : ℝ, 0 < s ∧ 0 < Q ∧
    let V := Metric.closedBall z s
    ∃ H : Fin 2 → CoordinatePlane → ℝ, ∀ i : Fin 2,
      MemLp (J i) 2 ((ν).restrict V) ∧ MemLp (H i) 2 ((ν).restrict V) ∧
      (∫ x in V, (H i x)^2 ∂ν) ≤ Q ∧
      ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
        IntegrableOn (fun x ↦ H i x*φ x) V ν ∧
        IntegrableOn (fun x ↦ J i x*fderiv ℝ φ x (coordinateAxis 1)) V ν ∧
        (∫ x in V, H i x*φ x ∂ν) = -(∫ x in V, J i x*fderiv ℝ φ x (coordinateAxis 1) ∂ν)

/-- Uniform Robin energies produce actual tangential derivatives of the
raw fields agreeing with the localized first jet near the cutoff plateau.
Weak compactness and derivative identification are reused from the previous
half-plane theory; no new regularity hypothesis is introduced. -/
theorem of_uniform_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J Jraw : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (hJc : ∀ i, HasCompactSupport (J i))
    (z : CoordinatePlane) (hone : η =ᶠ[𝓝 z] fun _ ↦ 1) (u : ℝ → ℝ)
    (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 < Q)
    (hb : RobinUniformDifferenceEnergy.UniformBound η J u δ Q)
    (hread : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ i, J i x = Jraw i x) :
    LocalDerivatives Jraw z := by
  obtain ⟨s, hs, hball, hlocal⟩ := HalfSpaceLocalEnergyBound.neighborhood η hη hc J hJ z hone δ Q
    (fun a ha ↦ (hb a ha).1)
  have hex (i : Fin 2) := HalfSpaceWeakDifferenceIdentification.exists_derivative
    (Metric.closedBall z s) (J i) (hJ i) (HalfSpaceCompactReadingL1.integrable (hJc i) (hJ i))
    δ Q hδ hQ.le (fun a ha ↦ (hlocal a ha i).2)
  choose H hH using hex
  refine ⟨s, Q, hs, hQ, H, ?_⟩
  intro i
  have hsame : J i =ᵐ[(ν).restrict (Metric.closedBall z s)] Jraw i := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet)] with x hx hu
    have ht : x ∈ tsupport η := subset_tsupport η (by
      change η x ≠ 0
      rw [hball x hx]
      norm_num)
    exact hread x ⟨ht, hu⟩ i
  refine ⟨((hJ i).restrict _).ae_eq hsame, (hH i).1, (hH i).2.1, ?_⟩
  intro φ hφ hφc hφs
  obtain ⟨hi, hj, he⟩ := (hH i).2.2 φ hφ hφc hφs
  have hpair : (fun x ↦ J i x*fderiv ℝ φ x (coordinateAxis 1)) =ᵐ[(ν).restrict (Metric.closedBall z s)]
      (fun x ↦ Jraw i x*fderiv ℝ φ x (coordinateAxis 1)) := by
    filter_upwards [hsame] with x hx
    rw [hx]
  exact ⟨hi, hj.congr hpair, he.trans (congrArg Neg.neg (integral_congr_ae hpair))⟩

end SteklovLean.RobinTangentWeakDerivatives

/-- info: 'SteklovLean.RobinTangentWeakDerivatives.LocalDerivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinTangentWeakDerivatives.LocalDerivatives

/-- info: 'SteklovLean.RobinTangentWeakDerivatives.of_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinTangentWeakDerivatives.of_uniform_bound
