module

public import SteklovLean.RiemannianFluxUniformConstants
public import SteklovLean.HalfSpaceTangentCoefficientBound
public import SteklovLean.HalfSpaceDirichletDifference

@[expose] public section

/-!
# Local coefficient bounds in centered boundary coordinates

Any global coefficient matrix which agrees with the genuine Riemannian flux
matrix at both endpoints of the allowed tangential shifts inherits the three
literal bounds used by the half-space boundary energy theorem.  The estimates
are needed only on the support of the energy cutoff.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianHalfSpaceLocalizedCoefficientBounds

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceTangentialTranslation HalfSpaceDirichletDifference
open RiemannianChartFlux

set_option autoImplicit false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "q" => Homeomorph.symm
  (affine (coordinateFrame e) (-coordinateFrame e z))
local notation "ν" => volume.restrict upperHalfPlane

/-- Compact geometric bounds, transferred to any coefficient representative
which agrees with the physical matrix at both endpoints of every admissible
tangential shift. -/
theorem exists_bounds {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target)
    (η : CoordinatePlane → ℝ)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (δ₀ : ℝ)
    (hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        q x ∈ K ∧ q (tangentShift s x) ∈ K)
    (hagree : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → ∀ i j : Fin 2,
        a i j x = fluxCoeff I b c i j ((extChartAt I c).symm (q x)) ∧
        a i j (tangentShift s x) =
          fluxCoeff I b c i j
            ((extChartAt I c).symm (q (tangentShift s x)))) :
    ∃ κ A B : ℝ, 0 < κ ∧ 0 < A ∧ 0 ≤ B ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ₀ →
        (∀ (J : Fin 2 → CoordinatePlane → ℝ),
          ∀ᵐ x ∂ν, x ∈ tsupport η →
            κ * (∑ i : Fin 2, (difference (J i) s x) ^ 2) ≤
              ∑ i : Fin 2, ∑ j : Fin 2,
                difference (J i) s x * a i j (tangentShift s x) *
                  difference (J j) s x) ∧
        (∀ᵐ x ∂ν, x ∈ tsupport η →
          (∑ i : Fin 2, ∑ j : Fin 2,
            (a i j (tangentShift s x)) ^ 2) ≤ A) ∧
        (∀ᵐ x ∂ν, x ∈ tsupport η →
          (∑ i : Fin 2, ∑ j : Fin 2,
            (difference (a i j) s x) ^ 2) ≤ B) := by
  obtain ⟨κ, hκ, hk⟩ :=
    RiemannianFluxUniformConstants.ellipticity I b c hK hKT
  obtain ⟨A, hA, ha⟩ :=
    RiemannianFluxUniformConstants.entries I b c hK hKT
  obtain ⟨B₀, hB₀, hb⟩ :=
    RiemannianFluxUniformConstants.differences I b c hK hconv hKT
  let B := B₀ * ‖b 1‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨κ, A, B, hκ, hA, hB, ?_⟩
  intro s hs
  have hupper : ∀ᵐ x ∂ν, x ∈ upperHalfPlane :=
    ae_restrict_mem measurableSet_upperHalfPlane
  have hell (J : Fin 2 → CoordinatePlane → ℝ) :
      ∀ᵐ x ∂ν, x ∈ tsupport η →
        κ * (∑ i : Fin 2, (difference (J i) s x) ^ 2) ≤
          ∑ i : Fin 2, ∑ j : Fin 2,
            difference (J i) s x * a i j (tangentShift s x) *
              difference (J j) s x := by
    filter_upwards [hupper] with x hx ht
    have he := hk (q (tangentShift s x)) (hend x ⟨ht, hx⟩ s hs).2
      (fun i ↦ difference (J i) s x)
    simp only [Fin.sum_univ_two] at he ⊢
    simpa only [(hagree x ⟨ht, hx⟩ s hs _ _).2] using he
  have hentries : ∀ᵐ x ∂ν, x ∈ tsupport η →
      (∑ i : Fin 2, ∑ j : Fin 2,
        (a i j (tangentShift s x)) ^ 2) ≤ A := by
    filter_upwards [hupper] with x hx ht
    have he := ha (q (tangentShift s x)) (hend x ⟨ht, hx⟩ s hs).2
    simpa only [(hagree x ⟨ht, hx⟩ s hs _ _).2] using he
  have hdifferences : ∀ᵐ x ∂ν, x ∈ tsupport η →
      (∑ i : Fin 2, ∑ j : Fin 2,
        (difference (a i j) s x) ^ 2) ≤ B := by
    filter_upwards [hupper] with x hx ht
    have hends := hend x ⟨ht, hx⟩ s hs
    have hshift : q x + s • b 1 ∈ K := by
      rw [← HalfSpaceTangentCoefficientBound.uncenter_shift e z x s]
      exact hends.2
    have he := hb (q x) (b 1) s hends.1 hshift
    simp only [difference, (hagree x ⟨ht, hx⟩ s hs _ _).1,
      (hagree x ⟨ht, hx⟩ s hs _ _).2,
      HalfSpaceTangentCoefficientBound.uncenter_shift e z x s] at he ⊢
    exact he
  exact ⟨hell, hentries, hdifferences⟩

end SteklovLean.RiemannianHalfSpaceLocalizedCoefficientBounds

/-- info: 'SteklovLean.RiemannianHalfSpaceLocalizedCoefficientBounds.exists_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHalfSpaceLocalizedCoefficientBounds.exists_bounds
