module

public import SteklovLean.HalfSpaceVariableEllipticBoundaryEnergy
public import SteklovLean.RiemannianHalfSpaceLocalizedCoefficientBounds
public import SteklovLean.RiemannianCenteredSmoothFluxCoefficients

@[expose] public section

/-!
# Boundary energy from genuine Riemannian coefficients

This composition removes the three analytic matrix-bound hypotheses from the
half-space energy theorem.  It is enough that the chosen smooth coefficient
extension agree with the genuine chart flux matrix at both endpoints of every
small tangential shift in the energy localization.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceDirichletDifference HalfSpaceDirichletOddExtension
open HalfSpaceTangentialTranslation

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

/-- The full half-space variable-coefficient energy estimate with coefficient
bounds derived from the intrinsic metric. -/
theorem uniform_of_geometric_agreement
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (ρ : CoordinatePlane → ℝ) (dρ : Fin 2 → CoordinatePlane → ℝ)
    (loadData : HalfSpaceWeakFirstApprox.Approx ρ dρ)
    (horig : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
      tsupport ψ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux a g i x *
            fderiv ℝ ψ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * ψ x)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        q x ∈ K ∧ q (tangentShift s x) ∈ K)
    (hagree : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ → ∀ i j : Fin 2,
        a i j x = RiemannianChartFlux.fluxCoeff I b c i j
          ((extChartAt I c).symm (q x)) ∧
        a i j (tangentShift s x) =
          RiemannianChartFlux.fluxCoeff I b c i j
            ((extChartAt I c).symm (q (tangentShift s x)))) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2 ∂(volume.restrict upperHalfPlane)) ≤ N := by
  obtain ⟨κ, A, B, hκ, hA, hB, hb⟩ :=
    RiemannianHalfSpaceLocalizedCoefficientBounds.exists_bounds
      e c z hK hconv hKT η a δ₀ hend hagree
  exact HalfSpaceVariableEllipticBoundaryEnergy.uniform_of_coefficient_bounds
    base hvalue hK₀ hz₀ η hη hηc U hU hηU D hD hηsq hηderiv
      a hac has ρ dρ loadData horig δ₀ κ A B hδ₀ hκ hA.le hB
      (fun s hs ↦ (hb s hs).1 (fun i ↦ h 1 i))
      (fun s hs ↦ (hb s hs).2.1)
      (fun s hs ↦ (hb s hs).2.2)

variable [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- The geometric boundary estimate with its coefficient representative
constructed from the same smooth cutoff used by the boundary localization.
Thus compact support, one-sided smoothness and agreement with the physical
metric at both difference endpoints are consequences rather than hypotheses. -/
theorem uniform_of_localized_metric
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (hvalue : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ))
    {K₀ : Set CoordinatePlane} (hK₀ : IsCompact K₀)
    (hz₀ : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K₀ →
      oddExtendValue (g 1) x = 0 ∧
        ∀ j, oddExtendFirst (fun k ↦ h 1 k) j x = 0)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (U : Set CoordinatePlane) (hU : IsOpen U)
    (hηU : tsupport η ∩ upperHalfPlane ⊆ U)
    (D : ℝ) (hD : 0 ≤ D)
    (hηsq : ∀ x, (η x) ^ 2 ≤ 1)
    (hηderiv : ∀ x,
      (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ D)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (ρ : CoordinatePlane → ℝ) (dρ : Fin 2 → CoordinatePlane → ℝ)
    (loadData : HalfSpaceWeakFirstApprox.Approx ρ dρ)
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ) g i x *
              fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKT : K ⊆ (extChartAt I c).target)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hend : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        q x ∈ K ∧ q (tangentShift s x) ∈ K)
    (hplateau : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ,
      ‖boundaryPoint s‖ < δ₀ →
        ψ (q x) = 1 ∧ ψ (q (tangentShift s x)) = 1)
    (hz : z ∈ frontier (range I)) :
    ∃ δ N : ℝ, 0 < δ ∧ 0 < N ∧ δ ≤ δ₀ ∧
      ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        Integrable (fun x ↦ (η x) ^ 2 *
          ∑ i : Fin 2, (difference (h 1 i) s x) ^ 2)
          (volume.restrict upperHalfPlane) ∧
        (∫ x, (η x) ^ 2 * ∑ i : Fin 2,
          (difference (h 1 i) s x) ^ 2 ∂(volume.restrict upperHalfPlane)) ≤ N := by
  apply uniform_of_geometric_agreement e c z base hvalue hK₀ hz₀ η hη hηc
    U hU hηU D hD hηsq hηderiv
    (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
    (fun i j ↦
      RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z hψc i j)
    (fun i j ↦
      RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z hz hψ hψs i j)
    ρ dρ loadData horig hK hconv hKT δ₀ hδ₀ hend
  intro x hx s hs i j
  exact ⟨
    RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (hplateau x hx s hs).1 i j,
    RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (hplateau x hx s hs).2 i j⟩

end SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy

/-- info: 'SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_geometric_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_geometric_agreement

/-- info: 'SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_localized_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHalfSpaceGeometricBoundaryEnergy.uniform_of_localized_metric
