module

public import SteklovLean.RobinEnergyTestLocalL2
public import SteklovLean.EnergyLocalL2Restriction

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyLocalL2Restriction
open EnergyLocalL2Restriction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (μ ν : Measure M) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Restriction of the original test class is the original class on the smaller set. -/
theorem restrict_test {K L : Set M} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (u : RobinEnergySeminorm.Test I μ ν) :
    restrict μ hKL (RobinEnergyTestLocalL2.reading I μ ν L hL u) = RobinEnergyTestLocalL2.reading I μ ν K hK u := by
  apply Lp.ext
  have hbig := RobinEnergyTestLocalL2.reading_ae I μ ν L hL u
  have hsmall : (RobinEnergyTestLocalL2.reading I μ ν L hL u : M → ℝ) =ᵐ[μ.restrict K]
      RobinEnergySeminorm.fn I μ ν u :=
    hbig.filter_mono (ae_mono (Measure.restrict_mono hKL (le_refl μ)))
  exact (restrict_ae μ hKL _).trans (hsmall.trans (RobinEnergyTestLocalL2.reading_ae I μ ν K hK u).symm)

/-- Any two continuous completion readings with the proved test identities
commute with restriction; the identity is extended from dense original tests. -/
theorem compatible {K L : Set M} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (A : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K))
    (B : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict L))
    (hA : ∀ u : RobinEnergySeminorm.Test I μ ν, A u = RobinEnergyTestLocalL2.reading I μ ν K hK u)
    (hB : ∀ u : RobinEnergySeminorm.Test I μ ν, B u = RobinEnergyTestLocalL2.reading I μ ν L hL u) :
    (restrict μ hKL).comp B = A := by
  apply ContinuousLinearMap.ext
  intro w
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change restrict μ hKL (B u) = A u
    rw [hA,hB]
    exact restrict_test I μ ν hK hL hKL u

/-- A restriction-compatible family has scalar representatives agreeing
almost everywhere on every compact intersection. -/
theorem family_overlap
    (T : ∀ K : {K : Set M // IsCompact K},
      RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict K.val))
    (hR : ∀ K L (hKL : K.val ⊆ L.val), (restrict μ hKL).comp (T L) = T K)
    (K L : {K : Set M // IsCompact K}) (w : RobinEnergyCompletion.Space I μ ν) :
    (T K w : M → ℝ) =ᵐ[μ.restrict (K.val ∩ L.val)] (T L w : M → ℝ) := by
  let J : {K : Set M // IsCompact K} := ⟨K.val ∩ L.val,K.property.inter L.property⟩
  have h1 := restrict_ae μ (show J.val ⊆ K.val from inter_subset_left) (T K w)
  have h2 := restrict_ae μ (show J.val ⊆ L.val from inter_subset_right) (T L w)
  have e1 := congrArg (fun A : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict J.val) ↦ A w)
    (hR J K inter_subset_left)
  have e2 := congrArg (fun A : RobinEnergyCompletion.Space I μ ν →L[ℝ] Lp ℝ 2 (μ.restrict J.val) ↦ A w)
    (hR J L inter_subset_right)
  change restrict μ (show J.val ⊆ K.val from inter_subset_left) (T K w) = T J w at e1
  change restrict μ (show J.val ⊆ L.val from inter_subset_right) (T L w) = T J w at e2
  rw [e1] at h1
  rw [e2] at h2
  exact h1.symm.trans h2

end SteklovLean.RobinEnergyLocalL2Restriction

/-- info: 'SteklovLean.RobinEnergyLocalL2Restriction.restrict_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalL2Restriction.restrict_test

/-- info: 'SteklovLean.RobinEnergyLocalL2Restriction.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalL2Restriction.compatible

/-- info: 'SteklovLean.RobinEnergyLocalL2Restriction.family_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyLocalL2Restriction.family_overlap
