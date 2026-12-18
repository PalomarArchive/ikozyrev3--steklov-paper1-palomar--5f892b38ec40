module

public import SteklovLean.FullChartBoundaryDominantPhysicalEstimate
public import SteklovLean.FullChartBoundaryLocalizedLowerControl

@[expose] public section

/-!
# Finite physical assembly on dominant boundary collars

The compact pieces selected from the dominant boundary collars admit one
uniform finite constant.  Their complete physical weighted `W^{2,2}` terms
are controlled by the genuine partition-localized coordinate jets.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryDominantFiniteAssembly

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open ImmersionCoordinates BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryDominantCollar
open FullChartBoundaryDominantReconstruction
open FullChartBoundaryDominantPhysicalEstimate
open FullChartBoundaryLocalizedLowerControl AffineHaarWeakTransport
open FullChartAffineWeakJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The three physical summands on one compact collar piece. -/
def physicalW22Term {D : Set M}
    (u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F
      (C.fullAtlas (I e)) μ rho δ hE) : ℝ :=
  weakLpTerm (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
      ((MS.mu0 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
    weakLpTerm
      (invariantGradientNorm (I e)
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
      ((MS.mu1 (I e) μ (halfSpaceBasis e) rho δ).restrict D) +
    weakLpTerm
      (invariantHessianNorm (I e) hE
        (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1))
      ((MS.mu2 (I e) μ (halfSpaceBasis e) rho δ).restrict D)

include hrho hpos in
/-- One finite geometric constant controls the sum of the complete physical
`W^{2,2}` terms on all compact dominant-collar pieces by the sum of the
complete original centered coordinate jets on those collars. -/
theorem exists_sum_physicalW22_le_coordinate {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (D : Fin r → Set M) (hD : ∀ i, IsCompact (D i))
    (hDc : ∀ i, D i ⊆ physicalDominantCollar e C P Q i) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F
          (C.fullAtlas (I e)) μ rho δ hE,
        (∑ i, physicalW22Term e μ C F rho δ hE (D := D i) u) ≤
          A * ∑ i, coordinateJetCollarSize e μ C F rho δ hE hrho hpos
            P Q (u : UniformSpace.Completion
              (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                (C.fullAtlas (I e)) μ rho δ hE)) i := by
  choose A hA hlocal using fun i ↦ exists_w22_term_le_collar
    e μ C F rho δ hE hrho hpos P Q i (hD i) (hDc i)
  let T := ∑ i, A i
  refine ⟨T, Finset.sum_nonneg (fun i _ ↦ hA i), fun u ↦ ?_⟩
  have hAle (i : Fin r) : A i ≤ T := by
    dsimp only [T]
    exact Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ i)
  have hsize (i : Fin r) : 0 ≤ coordinateJetCollarSize
      e μ C F rho δ hE hrho hpos P Q
        (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE)) i := by
    unfold coordinateJetCollarSize
    exact add_nonneg
      (add_nonneg (weakLpTerm_nonneg _ _)
        (Finset.sum_nonneg fun k hk ↦ weakLpTerm_nonneg _ _))
      (Finset.sum_nonneg fun k hk ↦
        Finset.sum_nonneg fun l hl ↦ weakLpTerm_nonneg _ _)
  calc
    _ ≤ ∑ i, A i * coordinateJetCollarSize e μ C F rho δ hE hrho hpos
          P Q (u : UniformSpace.Completion
            (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
              (C.fullAtlas (I e)) μ rho δ hE)) i :=
      Finset.sum_le_sum fun i _ ↦ hlocal i u
    _ ≤ ∑ i, T * coordinateJetCollarSize e μ C F rho δ hE hrho hpos
          P Q (u : UniformSpace.Completion
            (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
              (C.fullAtlas (I e)) μ rho δ hE)) i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hAle i) (hsize i)
    _ = _ := by rw [Finset.mul_sum]

include hrho hpos in
/-- Compactness of the physical boundary supplies the preceding finite
family simultaneously, and its carriers cover every physical boundary
point. -/
theorem exists_compact_cover_sum_physicalW22_le_coordinate {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (hboundary : IsCompact ((I e).boundary M)) :
    ∃ D : Fin r → Set M, (∀ i, IsCompact (D i)) ∧
      ((I e).boundary M ⊆ ⋃ i, D i) ∧
      (∀ i, D i ⊆ physicalDominantCollar e C P Q i) ∧
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE,
          (∑ i, physicalW22Term e μ C F rho δ hE (D := D i) u) ≤
            A * ∑ i, coordinateJetCollarSize e μ C F rho δ hE hrho hpos
              P Q (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE)) i := by
  obtain ⟨D, hD, hcover, hDc⟩ :=
    exists_finite_compact_physicalDominantCover e C P Q hboundary
  obtain ⟨A, hA, hsum⟩ := exists_sum_physicalW22_le_coordinate
    e μ C F rho δ hE hrho hpos P Q D hD hDc
  exact ⟨D, hD, hcover, hDc, A, hA, hsum⟩


include hrho hpos in
/-- After the uniform multiplier reconstruction, the finite physical collar
sum is controlled by the finite sum of the genuine partition-localized
one-sided `W^{2,2}` jet sizes with one input-independent constant. -/
theorem exists_sum_physicalW22_le_localized {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (D : Fin r → Set M) (hD : ∀ i, IsCompact (D i))
    (hDc : ∀ i, D i ⊆ physicalDominantCollar e C P Q i) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F
          (C.fullAtlas (I e)) μ rho δ hE,
        (∑ i, physicalW22Term e μ C F rho δ hE (D := D i) u) ≤
          A * ∑ i, localizedOneSidedW22Size e μ C F rho δ hE hrho hpos
            P Q (u : UniformSpace.Completion
              (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                (C.fullAtlas (I e)) μ rho δ hE)) i := by
  obtain ⟨Ap, hAp, hp⟩ := exists_sum_physicalW22_le_coordinate
    e μ C F rho δ hE hrho hpos P Q D hD hDc
  choose Ar hAr hr using fun i ↦
    exists_uniform_coordinateJetCollarSize_le_localizedOneSidedW22Size
      e μ C F rho δ hE hrho hpos P Q i
  let T := ∑ i, Ar i
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ ↦ hAr i)
  refine ⟨Ap * T, mul_nonneg hAp hT, fun u ↦ ?_⟩
  have hArT (i : Fin r) : Ar i ≤ T := by
    dsimp only [T]
    exact Finset.single_le_sum (fun j _ ↦ hAr j) (Finset.mem_univ i)
  have hsize (i : Fin r) : 0 ≤ localizedOneSidedW22Size
      e μ C F rho δ hE hrho hpos P Q
        (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE)) i := by
    unfold localizedOneSidedW22Size
    exact add_nonneg
      (add_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun k hk ↦ ENNReal.toReal_nonneg))
      (Finset.sum_nonneg fun k hk ↦
        Finset.sum_nonneg fun l hl ↦ ENNReal.toReal_nonneg)
  have hc : (∑ i, coordinateJetCollarSize e μ C F rho δ hE hrho hpos
      P Q (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
          (C.fullAtlas (I e)) μ rho δ hE)) i) ≤
      T * ∑ i, localizedOneSidedW22Size e μ C F rho δ hE hrho hpos
        P Q (u : UniformSpace.Completion
          (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE)) i := by
    calc
      _ ≤ ∑ i, Ar i * localizedOneSidedW22Size e μ C F rho δ hE hrho hpos
            P Q (u : UniformSpace.Completion
              (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                (C.fullAtlas (I e)) μ rho δ hE)) i :=
        Finset.sum_le_sum fun i _ ↦ hr i _
      _ ≤ ∑ i, T * localizedOneSidedW22Size e μ C F rho δ hE hrho hpos
            P Q (u : UniformSpace.Completion
              (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                (C.fullAtlas (I e)) μ rho δ hE)) i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hArT i) (hsize i)
      _ = _ := by rw [Finset.mul_sum]
  exact (hp u).trans ((mul_le_mul_of_nonneg_left hc hAp).trans_eq (by ring))


include hrho hpos in
/-- The compact boundary cover and the uniform finite localized-jet estimate
are selected together. -/
theorem exists_compact_cover_sum_physicalW22_le_localized {r : ℕ}
    (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (hboundary : IsCompact ((I e).boundary M)) :
    ∃ D : Fin r → Set M, (∀ i, IsCompact (D i)) ∧
      ((I e).boundary M ⊆ ⋃ i, D i) ∧
      (∀ i, D i ⊆ physicalDominantCollar e C P Q i) ∧
      ∃ A : ℝ, 0 ≤ A ∧
        ∀ u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F
            (C.fullAtlas (I e)) μ rho δ hE,
          (∑ i, physicalW22Term e μ C F rho δ hE (D := D i) u) ≤
            A * ∑ i, localizedOneSidedW22Size e μ C F rho δ hE hrho hpos
              P Q (u : UniformSpace.Completion
                (CompatibleWeakW22 (I e) (halfSpaceBasis e) F
                  (C.fullAtlas (I e)) μ rho δ hE)) i := by
  obtain ⟨D, hD, hcover, hDc⟩ :=
    exists_finite_compact_physicalDominantCover e C P Q hboundary
  obtain ⟨A, hA, hsum⟩ := exists_sum_physicalW22_le_localized
    e μ C F rho δ hE hrho hpos P Q D hD hDc
  exact ⟨D, hD, hcover, hDc, A, hA, hsum⟩

end SteklovLean.FullChartBoundaryDominantFiniteAssembly

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryDominantFiniteAssembly.physicalW22Term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantFiniteAssembly.physicalW22Term

/-- info: 'SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_sum_physicalW22_le_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_sum_physicalW22_le_coordinate

/-- info: 'SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_compact_cover_sum_physicalW22_le_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_compact_cover_sum_physicalW22_le_coordinate


/-- info: 'SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_sum_physicalW22_le_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_sum_physicalW22_le_localized

/-- info: 'SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_compact_cover_sum_physicalW22_le_localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantFiniteAssembly.exists_compact_cover_sum_physicalW22_le_localized

end AxiomCheck
