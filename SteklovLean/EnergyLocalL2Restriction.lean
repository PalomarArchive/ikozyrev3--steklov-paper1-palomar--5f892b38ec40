module

public import SteklovLean.EnergyTestLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.EnergyLocalL2Restriction

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def restrict {K L : Set X} (hKL : K ⊆ L) : Lp ℝ 2 (μ.restrict L) →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono hKL (le_refl μ))

theorem restrict_ae {K L : Set X} (hKL : K ⊆ L) (u : Lp ℝ 2 (μ.restrict L)) :
    restrict μ hKL u =ᵐ[μ.restrict K] (u : X → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_mono hKL (le_refl μ)) u

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I 1 M] (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Restriction of the original test class is the original class on the smaller set. -/
theorem restrict_test {K L : Set M} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (u : DirichletEnergySeminorm.Test I ν) :
    restrict ν hKL (EnergyTestLocalL2.reading I ν L hL u) = EnergyTestLocalL2.reading I ν K hK u := by
  apply Lp.ext
  have hbig := EnergyTestLocalL2.reading_ae I ν L hL u
  have hsmall : (EnergyTestLocalL2.reading I ν L hL u : M → ℝ) =ᵐ[ν.restrict K]
      DirichletEnergySeminorm.fn I ν u :=
    hbig.filter_mono (ae_mono (Measure.restrict_mono hKL (le_refl ν)))
  exact (restrict_ae ν hKL _).trans (hsmall.trans (EnergyTestLocalL2.reading_ae I ν K hK u).symm)

/-- Any two continuous completion readings with the proved test identities
commute with restriction; the identity is extended from dense original tests. -/
theorem compatible {K L : Set M} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (A : DirichletEnergyCompletion.Space I ν →L[ℝ] Lp ℝ 2 (ν.restrict K))
    (B : DirichletEnergyCompletion.Space I ν →L[ℝ] Lp ℝ 2 (ν.restrict L))
    (hA : ∀ u : DirichletEnergySeminorm.Test I ν, A u = EnergyTestLocalL2.reading I ν K hK u)
    (hB : ∀ u : DirichletEnergySeminorm.Test I ν, B u = EnergyTestLocalL2.reading I ν L hL u) :
    (restrict ν hKL).comp B = A := by
  apply ContinuousLinearMap.ext
  intro w
  induction w using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    change restrict ν hKL (B u) = A u
    rw [hA,hB]
    exact restrict_test I ν hK hL hKL u

/-- A restriction-compatible family has scalar representatives agreeing
almost everywhere on every compact intersection. -/
theorem family_overlap
    (T : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space I ν →L[ℝ] Lp ℝ 2 (ν.restrict K.val))
    (hR : ∀ K L (hKL : K.val ⊆ L.val), (restrict ν hKL).comp (T L) = T K)
    (K L : {K : Set M // IsCompact K}) (w : DirichletEnergyCompletion.Space I ν) :
    (T K w : M → ℝ) =ᵐ[ν.restrict (K.val ∩ L.val)] (T L w : M → ℝ) := by
  let J : {K : Set M // IsCompact K} := ⟨K.val ∩ L.val,K.property.inter L.property⟩
  have h1 := restrict_ae ν (show J.val ⊆ K.val from inter_subset_left) (T K w)
  have h2 := restrict_ae ν (show J.val ⊆ L.val from inter_subset_right) (T L w)
  have e1 := congrArg (fun A : DirichletEnergyCompletion.Space I ν →L[ℝ] Lp ℝ 2 (ν.restrict J.val) ↦ A w)
    (hR J K inter_subset_left)
  have e2 := congrArg (fun A : DirichletEnergyCompletion.Space I ν →L[ℝ] Lp ℝ 2 (ν.restrict J.val) ↦ A w)
    (hR J L inter_subset_right)
  change restrict ν (show J.val ⊆ K.val from inter_subset_left) (T K w) = T J w at e1
  change restrict ν (show J.val ⊆ L.val from inter_subset_right) (T L w) = T J w at e2
  rw [e1] at h1
  rw [e2] at h2
  exact h1.symm.trans h2

end SteklovLean.EnergyLocalL2Restriction

/-- info: 'SteklovLean.EnergyLocalL2Restriction.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyLocalL2Restriction.restrict

/-- info: 'SteklovLean.EnergyLocalL2Restriction.restrict_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyLocalL2Restriction.restrict_ae

/-- info: 'SteklovLean.EnergyLocalL2Restriction.restrict_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyLocalL2Restriction.restrict_test

/-- info: 'SteklovLean.EnergyLocalL2Restriction.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyLocalL2Restriction.compatible

/-- info: 'SteklovLean.EnergyLocalL2Restriction.family_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.EnergyLocalL2Restriction.family_overlap
