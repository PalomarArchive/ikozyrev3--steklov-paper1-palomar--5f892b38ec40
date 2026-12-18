module

public import SteklovLean.RiemannianHalfSpaceFluxExpansion
public import SteklovLean.HalfSpaceEnergyIntegration
public import SteklovLean.CutoffSourceAbsorption

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Set Manifold Module MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators
namespace SteklovLean.RiemannianLocalizedEnergyComparison
open FullChartAffineWeakJet AffineHaarWeakTransport RiemannianChartFlux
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
variable [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
variable (c : M) (z : E)
local notation "q" => Homeomorph.symm (affine (coordinateFrame e) (-coordinateFrame e z))

/-- The actual geometric comparison transfers to agreed localized readings.
Agreement and compact endpoint conditions are explicit inputs, already provided by
separate original localization constructions. No energy comparison is assumed. -/
theorem comparison {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hKT : K ⊆ (extChartAt I c).target) :
    ∃ κ B C : ℝ, 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (u V : CoordinatePlane → ℝ)
        (J A : Fin 2 → CoordinatePlane → ℝ) (η : CoordinatePlane → ℝ),
        ContDiff ℝ 1 η → ∀ a D : ℝ, 0 ≤ D →
        (∀ x ∈ tsupport η ∩ upperHalfPlane,
          q x ∈ K ∧ q (tangentShift a x) ∈ K ∧ (η x)^2 ≤ 1 ∧
          (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D ∧
          difference V a x = difference u a x ∧
          ∀ i, J i x = gradientFieldChartReading I b c G i (q x) ∧
            difference (J i) a x = difference (fun y ↦ gradientFieldChartReading I b c G i (q y)) a x ∧
            difference (A i) a x = difference (fun y ↦ RiemannianWeakFluxL2.flux I b c G i (q y)) a x) →
        ∀ᵐ x ∂volume.restrict upperHalfPlane,
          κ^2 * ((η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤
            2*κ * (∑ i : Fin 2, difference (A i) a x *
              ((η x)^2*difference (J i) a x +
                fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)*difference V a x)) +
            B*(∑ i : Fin 2, (J i x)^2) + C*D*(difference V a x)^2 := by
  obtain ⟨κ, A0, B0, hκ, hA0, hB0, he⟩ := RiemannianHalfSpaceFluxExpansion.energy e c z hK hconv hKT
  refine ⟨κ, (2+κ)*B0*‖b 1‖^2, (2*A0+κ)*4, hκ, by positivity, by positivity, ?_⟩
  intro G u V J A η hη a D hD hread
  filter_upwards [ae_restrict_mem HalfSpaceWithinGreen.isClosed_upper.measurableSet] with x hx
  by_cases ht : x ∈ tsupport η
  · obtain ⟨hxK, haK, hηx, hd, hV, hJ⟩ := hread x ⟨ht, hx⟩
    have hb := he G u x a (η x) (fun i ↦ fderiv ℝ η x (coordinateAxis i)) hxK haK hηx
    have herror := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (2*A0+κ)*4*(difference u a x)^2 by positivity)
    simp only [CutoffSourceAbsorption.derivative_square η (hη.differentiable one_ne_zero), hV]
    simp_rw [(hJ _).1, (hJ _).2.1, (hJ _).2.2]
    simp only [Fin.sum_univ_two] at hb herror ⊢
    nlinarith [hb, herror]
  · have hz := image_eq_zero_of_notMem_tsupport ht
    simp only [CutoffSourceAbsorption.derivative_square η (hη.differentiable one_ne_zero), hz,
      zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    positivity

/-- Integrate the intrinsic geometric comparison using actual localized L2 data. -/
theorem integrated {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hKT : K ⊆ (extChartAt I c).target) :
    ∃ κ B C : ℝ, 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (u V : CoordinatePlane → ℝ)
        (J A : Fin 2 → CoordinatePlane → ℝ) (η : CoordinatePlane → ℝ),
        ContDiff ℝ 1 η → HasCompactSupport η →
        (∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane)) →
        (∀ i, MemLp (A i) 2 (volume.restrict upperHalfPlane)) →
        MemLp V 2 (volume.restrict upperHalfPlane) → ∀ a D : ℝ, 0 ≤ D →
        (∀ x ∈ tsupport η ∩ upperHalfPlane,
          q x ∈ K ∧ q (tangentShift a x) ∈ K ∧ (η x)^2 ≤ 1 ∧
          (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D ∧
          difference V a x = difference u a x ∧
          ∀ i, J i x = gradientFieldChartReading I b c G i (q x) ∧
            difference (J i) a x = difference (fun y ↦ gradientFieldChartReading I b c G i (q y)) a x ∧
            difference (A i) a x = difference (fun y ↦ RiemannianWeakFluxL2.flux I b c G i (q y)) a x) →
        κ^2 * (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤
          2*κ * (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x *
            ((η x)^2*difference (J i) a x +
              fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)*difference V a x)) +
          B*(∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
          C*D*(∫ x in upperHalfPlane, (difference V a x)^2) := by
  obtain ⟨κ, B, C, hκ, hB, hC, hb⟩ := comparison e c z hK hconv hKT
  refine ⟨κ, B, C, hκ, hB, hC, ?_⟩
  intro G u V J A η hη hc hJ hA hV a D hD hread
  exact HalfSpaceEnergyIntegration.bound η hη hc J A V hJ hA hV a κ B (C*D)
    (hb G u V J A η hη a D hD hread)

end SteklovLean.RiemannianLocalizedEnergyComparison

/-- info: 'SteklovLean.RiemannianLocalizedEnergyComparison.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianLocalizedEnergyComparison.comparison

/-- info: 'SteklovLean.RiemannianLocalizedEnergyComparison.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianLocalizedEnergyComparison.integrated
