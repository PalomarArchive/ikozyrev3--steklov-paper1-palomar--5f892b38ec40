module

public import SteklovLean.OriginalWeakFluxL2
public import SteklovLean.HalfSpaceTangentCoefficientBound
public import SteklovLean.BoundaryFluxUniformConstants
public import SteklovLean.HalfSpaceDifferenceIntegration

@[expose] public section

noncomputable section
open Set Manifold Module
open scoped Topology Manifold ContDiff BigOperators
namespace SteklovLean.OriginalHalfSpaceFluxExpansion
open FullChartAffineWeakJet AffineHaarWeakTransport ImmersionCoordinates ImmersionFluxDerivatives
open InvariantFieldChartLimits HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceTangentialTranslation HalfSpaceDirichletDifference
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
variable (c : M) (z : E)
local notation "q" => Homeomorph.symm (affine (coordinateFrame e) (-coordinateFrame e z))

/-- Exact difference expansion of the SAME original covector flux. -/
theorem flux (F : C2Immersion (M := M) I) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (i : Fin 2) (a : ℝ) (x : CoordinatePlane) :
    difference (fun y ↦ OriginalWeakFluxL2.flux b F c G i (q y)) a x =
      ∑ j : Fin 2,
        (fluxCoeff F b c i j ((extChartAt I c).symm (q (tangentShift a x))) *
          difference (fun y ↦ gradientFieldChartReading I b c G j (q y)) a x +
        difference (fun y ↦ fluxCoeff F b c i j ((extChartAt I c).symm (q y))) a x *
          gradientFieldChartReading I b c G j (q x)) := by
  simp only [OriginalWeakFluxL2.flux, Fin.sum_univ_two, difference]
  ring

/-- Actual original flux replaces the expanded matrix expression in the
pointwise boundary energy bound; no flux/gradient compatibility is assumed. -/
theorem energy (F : C2Immersion (M := M) I) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target) :
    ∃ κ A B : ℝ, 0 < κ ∧ 0 < A ∧ 0 < B ∧
      ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (u : CoordinatePlane → ℝ)
        (x : CoordinatePlane) (a η : ℝ) (d : Fin 2 → ℝ),
        q x ∈ K → q (tangentShift a x) ∈ K → η^2 ≤ 1 →
        let J := fun i y ↦ gradientFieldChartReading I b c G i (q y)
        κ^2 * η^2 * (∑ i : Fin 2, (difference (J i) a x)^2) ≤
          2*κ * (∑ i : Fin 2, (η^2 * difference (J i) a x + 2*η*d i*difference u a x) *
            difference (fun y ↦ OriginalWeakFluxL2.flux b F c G i (q y)) a x) +
          (2+κ)*B*‖b 1‖^2*(∑ i : Fin 2, (J i x)^2) +
          (2*A+κ)*4*(difference u a x)^2*(∑ i : Fin 2, (d i)^2) := by
  obtain ⟨κ, A, B, hκ, hA, hB, he⟩ := BoundaryFluxUniformConstants.energy F b c hK hconv hKT
  refine ⟨κ, A, B, hκ, hA, hB, ?_⟩
  intro G u x a η d hx hy hη J
  have hshift := HalfSpaceTangentCoefficientBound.uncenter_shift e z x a
  have hy' : q x + a • b 1 ∈ K := by rw [← hshift]; exact hy
  have hb := he (q x) (b 1) a hx hy' η (difference u a x)
    (fun i ↦ difference (J i) a x) (fun i ↦ J i x) d hη
  have hf (i : Fin 2) := flux e c z F G i a x
  simp only [Fin.sum_univ_two] at hf
  simp only [Fin.sum_univ_two] at hb ⊢
  simp only [← hshift] at hb
  dsimp only [J, difference] at hb hf ⊢
  rw [hf 0, hf 1]
  nlinarith [hb]

end SteklovLean.OriginalHalfSpaceFluxExpansion

/-- info: 'SteklovLean.OriginalHalfSpaceFluxExpansion.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalHalfSpaceFluxExpansion.flux

/-- info: 'SteklovLean.OriginalHalfSpaceFluxExpansion.energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalHalfSpaceFluxExpansion.energy
