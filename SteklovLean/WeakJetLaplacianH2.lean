module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.RealLaplacianH2
public import SteklovLean.CompactWeakSchwartz
public import SteklovLean.GlobalH1SpatialReading

@[expose] public section

/-!
# A compact weak two-jet as an explicit Fourier H² operator

For an orthonormal two-frame, the sum of the two diagonal weak second derivatives is the
distributional Laplacian.  This file assembles that fact for bounded families of real `L²` slots
and feeds it into the explicit compact-support Fourier construction.
-/

noncomputable section

open MeasureTheory Set Filter FourierTransform TemperedDistribution
open scoped Real Laplacian LineDeriv SchwartzMap

namespace SteklovLean.WeakJetLaplacianH2

open WeakDeriv

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sum of the two diagonal second-order `L²` readings. -/
def laplacianReading
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    X →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  second 0 0 + second 1 1

/-- A common compactly supported genuine weak two-jet has the expected distributional
Laplacian after complexification. -/
theorem laplacian_distribution (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) (x : X) :
    Δ (RealLaplacianH2.complexifyL2 (value x) : 𝓢'(E, ℂ)) =
      (RealLaplacianH2.complexifyL2 (laplacianReading second x) : 𝓢'(E, ℂ)) := by
  have hcomplex (q : Lp ℝ 2 (volume : Measure E)) :
      (RealLaplacianH2.complexifyL2 q : 𝓢'(E, ℂ)) =
        CompactWeakSchwartz.complexDistribution (Lp.memLp q) := by
    exact congrArg (fun r : Lp ℂ 2 (volume : Measure E) ↦ (r : 𝓢'(E, ℂ)))
      (RealLaplacianH2.complexifyL2_eq_ofReal_toLp q)
  have hd (i : Fin 2) :
      ∂_{o i} (∂_{o i} (RealLaplacianH2.complexifyL2 (value x) : 𝓢'(E, ℂ))) =
        (RealLaplacianH2.complexifyL2 (second i i x) : 𝓢'(E, ℂ)) := by
    rw [hcomplex]
    rw [CompactWeakSchwartz.lineDeriv_complexDistribution (Lp.memLp (value x))
      (Lp.memLp (first i x)) hK
      ((hz x).mono fun y hy hyK ↦ ⟨(hy hyK).1, (hy hyK).2.1 i⟩) (hw x i).1]
    rw [CompactWeakSchwartz.lineDeriv_complexDistribution (Lp.memLp (first i x))
      (Lp.memLp (second i i x)) hK
      ((hz x).mono fun y hy hyK ↦ ⟨(hy hyK).2.1 i, (hy hyK).2.2 i i⟩) (hw x i).2]
    exact (hcomplex (second i i x)).symm
  rw [TemperedDistribution.laplacian_eq_sum o, Fin.sum_univ_two, hd, hd]
  change (RealLaplacianH2.complexifyL2 (second 0 0 x) : 𝓢'(E, ℂ)) +
      (RealLaplacianH2.complexifyL2 (second 1 1 x) : 𝓢'(E, ℂ)) =
    (RealLaplacianH2.complexifyL2 (second 0 0 x + second 1 1 x) : 𝓢'(E, ℂ))
  rw [map_add]
  exact (map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2)
    (RealLaplacianH2.complexifyL2 (second 0 0 x))
    (RealLaplacianH2.complexifyL2 (second 1 1 x))).symm

/-- The Fourier `H²` operator associated to a bounded compact weak two-jet. -/
def operator
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    X →L[ℝ] Lp ℂ 2 (GlobalH2FrequencyMeasure.measure E) :=
  RealLaplacianH2.operator value (laplacianReading second)

/-- Value slot extracted from one bounded seven-slot weak-jet operator. -/
def valueOfJointJet
    (jet : X →L[ℝ] (Lp ℝ 2 (volume : Measure E) ×
      (Fin 2 → Lp ℝ 2 (volume : Measure E)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E)))) :
    X →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (ContinuousLinearMap.fst ℝ _ _).comp jet

/-- First-order slot extracted from one bounded seven-slot weak-jet operator. -/
def firstOfJointJet
    (jet : X →L[ℝ] (Lp ℝ 2 (volume : Measure E) ×
      (Fin 2 → Lp ℝ 2 (volume : Measure E)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E)))) (i : Fin 2) :
    X →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp jet))

/-- Second-order slot extracted from one bounded seven-slot weak-jet operator. -/
def secondOfJointJet
    (jet : X →L[ℝ] (Lp ℝ 2 (volume : Measure E) ×
      (Fin 2 → Lp ℝ 2 (volume : Measure E)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure E)))) (i j : Fin 2) :
    X →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ Lp ℝ 2 (volume : Measure E)) j).comp
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ Fin 2 → Lp ℝ 2 (volume : Measure E)) i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp jet)))

/-- The physical-space reading of the Fourier `H²` operator is the complexified value slot. -/
theorem toSpatialL2_operator (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) (x : X) :
    GlobalH2FrequencyMeasure.toSpatialL2 E (operator value second x) =
      RealLaplacianH2.complexifyL2 (value x) := by
  exact RealLaplacianH2.toSpatialL2_operator value (laplacianReading second)
    (laplacian_distribution o hK value first second hz hw) x

/-- After the compact `H² → H¹` inclusion, the physical value reading is still exactly the
complexified value slot of the weak jet. -/
theorem h1_toSpatialL2_inclusion_operator
    (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) (x : X) :
    GlobalH1FrequencyMeasure.toSpatialL2 E
        (GlobalH2FrequencyMeasure.inclusion E (operator value second x)) =
      RealLaplacianH2.complexifyL2 (value x) := by
  rw [GlobalH2FrequencyMeasure.h1_toSpatialL2_inclusion]
  exact toSpatialL2_operator o hK value first second hz hw x

/-- The physical directional derivative read from the compact Fourier `H¹` class is exactly the
complexification of the corresponding first-order weak-jet slot. -/
theorem h1_directionSpatial_inclusion_operator
    (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) (x : X) (i : Fin 2) :
    GlobalH1SpatialReading.directionSpatial (o i) (by simp)
        (GlobalH2FrequencyMeasure.inclusion E (operator value second x)) =
      RealLaplacianH2.complexifyL2 (first i x) := by
  let F := GlobalH2FrequencyMeasure.inclusion E (operator value second x)
  let f := RealLaplacianH2.complexifyL2 (value x)
  let g := RealLaplacianH2.complexifyL2 (first i x)
  have hcomplex (u : Lp ℝ 2 (volume : Measure E)) :
      (RealLaplacianH2.complexifyL2 u : 𝓢'(E, ℂ)) =
        CompactWeakSchwartz.complexDistribution (Lp.memLp u) := by
    exact congrArg (fun z : Lp ℂ 2 (volume : Measure E) ↦ (z : 𝓢'(E, ℂ)))
      (RealLaplacianH2.complexifyL2_eq_ofReal_toLp u)
  have hg : ∂_{o i} (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) := by
    dsimp only [f, g]
    rw [hcomplex]
    rw [CompactWeakSchwartz.lineDeriv_complexDistribution (Lp.memLp (value x))
      (Lp.memLp (first i x)) hK
      ((hz x).mono fun y hy hyK ↦ ⟨(hy hyK).1, (hy hyK).2.1 i⟩) (hw x i).1]
    exact (hcomplex (first i x)).symm
  have hf : GlobalH1FrequencyMeasure.toSpatialL2 E F = f := by
    change GlobalH1FrequencyMeasure.toSpatialL2 E F =
      RealLaplacianH2.complexifyL2 (value x)
    exact h1_toSpatialL2_inclusion_operator o hK value first second hz hw x
  exact GlobalH1SpatialReading.directionSpatial_eq_of_distribution
    F f g (o i) (by simp) hf hg

/-- The Fourier `H²` operator of a compact weak two-jet, with its common support recorded in
the codomain. -/
def supportedOperator (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) :
    X →L[ℝ] CompactSupportH2Rellich.SupportedH2 hK.measurableSet := by
  letI : IsFiniteMeasure ((volume : Measure E).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply RealLaplacianH2.supportedOperator hK.measurableSet value (laplacianReading second)
    (laplacian_distribution o hK value first second hz hw)
  intro x
  apply CompactSupportH2Rellich.spatialProjection_eq_self_of_ae_zero hK.measurableSet
  filter_upwards [RealLaplacianH2.complexifyL2_coe_ae (value x), hz x] with y hc hy hyK
  rw [hc]
  exact_mod_cast (hy hyK).1

/-- A bounded family of compactly supported genuine weak two-jets is compact after the
Fourier `H² → H¹` inclusion. -/
theorem isCompactOperator_inclusion_comp_operator
    (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) :
    IsCompactOperator ((GlobalH2FrequencyMeasure.inclusion E).restrictScalars ℝ |>.comp
      (operator value second)) := by
  let _ : IsFiniteMeasure ((volume : Measure E).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hprojection : ∀ x, CompactSupportH2Rellich.spatialProjection hK.measurableSet
      (RealLaplacianH2.complexifyL2 (value x)) =
        RealLaplacianH2.complexifyL2 (value x) := by
    intro x
    apply CompactSupportH2Rellich.spatialProjection_eq_self_of_ae_zero hK.measurableSet
    filter_upwards [RealLaplacianH2.complexifyL2_coe_ae (value x), hz x] with y hc hy hyK
    rw [hc]
    exact_mod_cast (hy hyK).1
  exact RealLaplacianH2.isCompactOperator_inclusion_comp_operator hK.measurableSet hR hKR
    value (laplacianReading second) (laplacian_distribution o hK value first second hz hw)
    hprojection

/-- Fourier Rellich implies compactness of the actual real physical value and both actual real
first-order weak-jet slots. -/
theorem isCompactOperator_physical_value_and_first
    (o : OrthonormalBasis (Fin 2) ℝ E) {K : Set E} (hK : IsCompact K)
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (value : X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (first : Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (second : Fin 2 → Fin 2 → X →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (hz : ∀ x, ∀ᵐ y ∂volume, y ∉ K →
      value x y = 0 ∧ (∀ i, first i x y = 0) ∧ ∀ i j, second i j x y = 0)
    (hw : ∀ x i, HasWeakSecondLineDerivAt volume
      (value x) (first i x) (second i i x) (o i) (o i)) :
    IsCompactOperator value ∧ ∀ i, IsCompactOperator (first i) := by
  let T := (GlobalH2FrequencyMeasure.inclusion E).restrictScalars ℝ |>.comp
    (operator value second)
  have hT : IsCompactOperator T :=
    isCompactOperator_inclusion_comp_operator o hK hR hKR value first second hz hw
  constructor
  · let readValue := (RealLaplacianH2.realPartL2 (E := E)).comp
      ((GlobalH1FrequencyMeasure.toSpatialL2 E).restrictScalars ℝ)
    have hc := hT.clm_comp readValue
    have heq : readValue.comp T = value := by
      apply ContinuousLinearMap.ext
      intro x
      change RealLaplacianH2.realPartL2
          (GlobalH1FrequencyMeasure.toSpatialL2 E
            (GlobalH2FrequencyMeasure.inclusion E (operator value second x))) = value x
      rw [h1_toSpatialL2_inclusion_operator o hK value first second hz hw x,
        RealLaplacianH2.realPartL2_complexifyL2]
    have hc' : IsCompactOperator (readValue.comp T) := by
      change IsCompactOperator (⇑readValue ∘ ⇑T)
      exact hc
    rw [heq] at hc'
    exact hc'
  · intro i
    let readFirst := (RealLaplacianH2.realPartL2 (E := E)).comp
      ((GlobalH1SpatialReading.directionSpatial (o i) (by simp)).restrictScalars ℝ)
    have hc := hT.clm_comp readFirst
    have heq : readFirst.comp T = first i := by
      apply ContinuousLinearMap.ext
      intro x
      change RealLaplacianH2.realPartL2
          (GlobalH1SpatialReading.directionSpatial (o i) (by simp)
            (GlobalH2FrequencyMeasure.inclusion E (operator value second x))) = first i x
      rw [h1_directionSpatial_inclusion_operator o hK value first second hz hw x i,
        RealLaplacianH2.realPartL2_complexifyL2]
    have hc' : IsCompactOperator (readFirst.comp T) := by
      change IsCompactOperator (⇑readFirst ∘ ⇑T)
      exact hc
    rw [heq] at hc'
    exact hc'

end SteklovLean.WeakJetLaplacianH2

section AxiomCheck

/-- info: 'SteklovLean.WeakJetLaplacianH2.h1_directionSpatial_inclusion_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.h1_directionSpatial_inclusion_operator

/-- info: 'SteklovLean.WeakJetLaplacianH2.isCompactOperator_physical_value_and_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.isCompactOperator_physical_value_and_first

/-- info: 'SteklovLean.WeakJetLaplacianH2.laplacian_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.laplacian_distribution

/-- info: 'SteklovLean.WeakJetLaplacianH2.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.operator

/-- info: 'SteklovLean.WeakJetLaplacianH2.valueOfJointJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.valueOfJointJet

/-- info: 'SteklovLean.WeakJetLaplacianH2.firstOfJointJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.firstOfJointJet

/-- info: 'SteklovLean.WeakJetLaplacianH2.secondOfJointJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.secondOfJointJet

/-- info: 'SteklovLean.WeakJetLaplacianH2.toSpatialL2_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.toSpatialL2_operator

/-- info: 'SteklovLean.WeakJetLaplacianH2.supportedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.supportedOperator

/-- info: 'SteklovLean.WeakJetLaplacianH2.isCompactOperator_inclusion_comp_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetLaplacianH2.isCompactOperator_inclusion_comp_operator

end AxiomCheck
