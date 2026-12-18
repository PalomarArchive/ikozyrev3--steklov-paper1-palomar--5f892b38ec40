module

public import SteklovLean.FullChartWeakDomainExtension

@[expose] public section

/-!
# A common localized scalar and all its weak derivatives

The ordered three-slot constructions agree on their shared slots. This yields
one bounded seven-slot map on the original completed compatible carrier, with
all four second weak identities on the same model interior. The construction
does not assert weak differentiability through the physical boundary.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartCoherentWeakJet

private theorem triple_eq_of_shared {A : Type*} (q : A × A × A) {a g : A}
    (ha : a = q.1) (hg : g = q.2.1) : (a, g, q.2.2) = q := by
  rcases q with ⟨q0, q1, q2⟩
  simp_all only

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv FullChartWeakDomainExtension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- Every ordered-pair construction has the same scalar L² class. -/
theorem extendedReadings_value_eq (i j k l : Fin 2)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x).1 =
      (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n k l hK hKT ψ hψ x).1 := by
  apply Lp.ext
  exact (extendedReadings_value_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x).trans
    (extendedReadings_value_ae I μ b C F rho δ hE hrho hpos n k l hK hKT ψ hψ x).symm

/-- The first derivative is independent of the subsequently selected
second direction, including on the full completed weak carrier. -/
theorem extendedReadings_first_eq (i j k : Fin 2)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x).2.1 =
      (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i k hK hKT ψ hψ x).2.1 := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  apply Lp.ext
  filter_upwards [extendedReadings_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u,
    extendedReadings_coe_ae I μ b C F rho δ hE hrho hpos n i k hK hKT ψ hψ u] with z hz hjz
  exact hz.2.1.trans hjz.2.1.symm

/-- One scalar, two first derivatives, and all four ordered second
derivatives, as a bounded linear map from the same geometric weak space. -/
def coherentJet :
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      (Lp ℝ 2 μ × (Fin 2 → Lp ℝ 2 μ) × (Fin 2 → Fin 2 → Lp ℝ 2 μ)) := by
  let Q := fun i j ↦ extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ
  let V := (ContinuousLinearMap.fst ℝ _ _).comp (Q 0 0)
  let G := ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q i 0))
  let S := ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q i j))
  exact V.prod (G.prod S)

private theorem coherentJet_apply
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x =
      ((extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n 0 0 hK hKT ψ hψ x).1,
        (fun i ↦ (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i 0 hK hKT ψ hψ x).2.1),
        (fun i j ↦ (extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x).2.2)) := by
  simp only [coherentJet, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_pi']

/-- Each pair extracted from the common jet equals the original ordered
weak derivative triple as L² classes, not merely on a smooth subspace. -/
theorem coherentJet_pair (i j : Fin 2)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
    (v.1, v.2.1 i, v.2.2 i j) =
      extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x := by
  exact (congrArg (fun v : Lp ℝ 2 μ × (Fin 2 → Lp ℝ 2 μ) ×
      (Fin 2 → Fin 2 → Lp ℝ 2 μ) ↦ (v.1, v.2.1 i, v.2.2 i j))
    (coherentJet_apply I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x)).trans
      (triple_eq_of_shared _
        (extendedReadings_value_eq I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ 0 0 i j x)
        (extendedReadings_first_eq I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i 0 j x))

/-- All first and second weak identities use one common scalar and one
common family of first derivatives on the interior of the model range. -/
theorem coherentJet_weak (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    (i j : Fin 2) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
    HasWeakSecondLineDerivAtOnLocallyL2 μ v.1 (v.2.1 i) (v.2.2 i j)
      (b i) (b j) (interior (range I)) := by
  change (let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
    (v.1, v.2.1 i, v.2.2 i j)) ∈
      WeakDerivativeLimits.weakSecondLpGraph μ (interior (range I)) (b i) (b j)
  rw [coherentJet_pair]
  exact extendedReadings_weak_on_model I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ hs x

/-- The common scalar remains the localized pullback of the original
global weighted scalar class. -/
theorem coherentJet_value_ae
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ((coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x).1 : E → ℝ)
      =ᵐ[μ] K.indicator (fun z ↦ ψ z *
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
            ((extChartAt I (C.centres n)).symm z)) := by
  rw [coherentJet_apply]
  exact extendedReadings_value_ae I μ b C F rho δ hE hrho hpos n 0 0 hK hKT ψ hψ x

/-- For an actual compatible representative, the common seven-slot jet has the full localized
Leibniz formula simultaneously for its value, both first derivatives, and all four ordered
second derivatives.  This strengthens the pairwise formulas to the common jet needed for a
matrix principal-part contraction. -/
theorem coherentJet_coe_ae
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    ∀ᵐ z ∂μ,
      v.1 z = K.indicator (fun z ↦ ψ z * f z) z ∧
      (∀ i, v.2.1 i z = K.indicator
        (fun z ↦ ψ z * g i z + f z * fderiv ℝ ψ z (b i)) z) ∧
      ∀ i j, v.2.2 i j z = K.indicator
        (fun z ↦ ψ z * s i j z + g i z * fderiv ℝ ψ z (b j) +
          g j z * fderiv ℝ ψ z (b i) +
          f z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j)) z := by
  let x : UniformSpace.Completion
      (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) := u
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
  have hp (i j : Fin 2) :
      (v.1, v.2.1 i, v.2.2 i j) =
        extendedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j
          hK hKT ψ hψ x :=
    coherentJet_pair I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x
  have H : ∀ᵐ z ∂μ, ∀ i j : Fin 2,
      v.1 z = K.indicator (fun z ↦ ψ z *
        (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z)) z ∧
      v.2.1 i z = K.indicator (fun z ↦ ψ z *
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z +
        (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z) *
          fderiv ℝ ψ z (b i)) z ∧
      v.2.2 i j z = K.indicator (fun z ↦ ψ z *
        rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z *
          fderiv ℝ ψ z (b j) +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j z *
          fderiv ℝ ψ z (b i) +
        (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z) *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j)) z := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have hij := extendedReadings_coe_ae I μ b C F rho δ hE hrho hpos n i j
      hK hKT ψ hψ u
    rw [← hp i j] at hij
    exact hij
  filter_upwards [H] with z hz
  exact ⟨(hz 0 0).1, fun i ↦ (hz i 0).2.1, fun i j ↦ (hz i j).2.2⟩

/-- The total energy of the seven common slots is bounded by the four
previously constructed local operator bounds, with no new analytic premise. -/
theorem coherentJet_energy_le
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
    ‖v.1‖ ^ 2 + (∑ i, ‖v.2.1 i‖ ^ 2) + (∑ i, ∑ j, ‖v.2.2 i j‖ ^ 2) ≤
      (3 * ∑ i, ∑ j, ‖FullChartWeakLocalization.localizedReadingsToHaarL2
        I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2) * ‖x‖ ^ 2 := by
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x
  let B := fun i j ↦ ‖FullChartWeakLocalization.localizedReadingsToHaarL2
    I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2
  have hp (i j : Fin 2) :
      ‖v.1‖ ^ 2 + ‖v.2.1 i‖ ^ 2 + ‖v.2.2 i j‖ ^ 2 ≤ 3 * B i j * ‖x‖ ^ 2 := by
    have he := congrArg (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦
      ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2)
        (coherentJet_pair I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x)
    exact he.trans_le
      (extendedReadings_energy_le I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x)
  change ‖v.1‖ ^ 2 + (∑ i, ‖v.2.1 i‖ ^ 2) + (∑ i, ∑ j, ‖v.2.2 i j‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i, ∑ j, (‖v.1‖ ^ 2 + ‖v.2.1 i‖ ^ 2 + ‖v.2.2 i j‖ ^ 2) := by
      simp only [Fin.sum_univ_two]
      linarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2.1 0‖, sq_nonneg ‖v.2.1 1‖]
    _ ≤ ∑ i, ∑ j, (3 * B i j * ‖x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hp i j
    _ = (3 * ∑ i, ∑ j, B i j) * ‖x‖ ^ 2 := by
      simp only [Fin.sum_univ_two]
      ring

/-- info: 'SteklovLean.FullChartCoherentWeakJet.extendedReadings_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_value_eq

/-- info: 'SteklovLean.FullChartCoherentWeakJet.extendedReadings_first_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_first_eq

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet_pair

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet_weak

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet_value_ae

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet_coe_ae

/-- info: 'SteklovLean.FullChartCoherentWeakJet.coherentJet_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coherentJet_energy_le

end SteklovLean.FullChartCoherentWeakJet
