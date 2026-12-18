module

public import SteklovLean.RobinTangentWeakDerivatives

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.RobinFixedTangentDerivatives
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- Tangential derivatives on a prescribed closed ball. The radius is an
input, so choosing it never uses the load or its derivative bound. -/
def OnBall (J : Fin 2 → CoordinatePlane → ℝ) (z : CoordinatePlane) (s : ℝ) : Prop :=
  ∃ Q : ℝ, 0 < Q ∧ ∃ H : Fin 2 → CoordinatePlane → ℝ, ∀ i : Fin 2,
    MemLp (J i) 2 ((ν).restrict (Metric.closedBall z s)) ∧
    MemLp (H i) 2 ((ν).restrict (Metric.closedBall z s)) ∧
    (∫ x in Metric.closedBall z s, (H i x)^2 ∂ν) ≤ Q ∧
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.closedBall z s →
      IntegrableOn (fun x ↦ H i x*φ x) (Metric.closedBall z s) ν ∧
      IntegrableOn (fun x ↦ J i x*fderiv ℝ φ x (coordinateAxis 1)) (Metric.closedBall z s) ν ∧
      (∫ x in Metric.closedBall z s, H i x*φ x ∂ν) =
        -(∫ x in Metric.closedBall z s, J i x*fderiv ℝ φ x (coordinateAxis 1) ∂ν)

/-- Reuse weak difference compactness on any fixed ball in the cutoff
plateau; the difference-energy constant may depend on the smooth load. -/
theorem of_uniform_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J Jraw : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (hJc : ∀ i, HasCompactSupport (J i))
    (z : CoordinatePlane) (s : ℝ) (hone : ∀ x ∈ Metric.closedBall z s, η x = 1)
    (u : ℝ → ℝ) (δ Q : ℝ) (hδ : 0 < δ) (hQ : 0 < Q)
    (hb : RobinUniformDifferenceEnergy.UniformBound η J u δ Q)
    (hread : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ i, J i x = Jraw i x) :
    OnBall Jraw z s := by
  have hlocal (a : ℝ) (ha : ‖boundaryPoint a‖ < δ) (i : Fin 2) :=
    (HalfSpaceLocalEnergyBound.component η hη hc J hJ measurableSet_closedBall hone a i).2.trans
      (hb a ha).1
  have hex (i : Fin 2) := HalfSpaceWeakDifferenceIdentification.exists_derivative
    (Metric.closedBall z s) (J i) (hJ i) (HalfSpaceCompactReadingL1.integrable (hJc i) (hJ i))
    δ Q hδ hQ.le (fun a ha ↦ hlocal a ha i)
  choose H hH using hex
  refine ⟨Q, hQ, H, ?_⟩
  intro i
  have hsame : J i =ᵐ[(ν).restrict (Metric.closedBall z s)] Jraw i := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet)] with x hx hu
    have ht : x ∈ tsupport η := subset_tsupport η (by
      change η x ≠ 0
      rw [hone x hx]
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

end SteklovLean.RobinFixedTangentDerivatives

/-- info: 'SteklovLean.RobinFixedTangentDerivatives.OnBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinFixedTangentDerivatives.OnBall

/-- info: 'SteklovLean.RobinFixedTangentDerivatives.of_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinFixedTangentDerivatives.of_uniform_bound
