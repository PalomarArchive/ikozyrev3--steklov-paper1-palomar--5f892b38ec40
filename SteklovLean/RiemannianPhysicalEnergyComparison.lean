module

public import SteklovLean.RiemannianSelectedEnergyComparison
public import SteklovLean.RiemannianBoundaryShiftedEnergyIdentity
public import SteklovLean.HalfSpaceDifferenceFluxEquation
public import SteklovLean.BoundaryShiftedDifferenceEquation
public import SteklovLean.OriginalBoundaryEnergyApproximation
public import SteklovLean.EnergyBoundaryC2Tests
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianPhysicalEnergyComparison
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric DirichletEnergySeminorm
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits
open WeakW12LocalTraceClassical
open HalfSpaceDirichletDifference
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The original physical equation bounds the selected localized energy by the
undifferentiated load pairing and lower order masses, for the same constructed flux. -/
theorem of_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ frontier (range I)) (hzT : z ∈ (extChartAt I c).target) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let ν := Pointwise.riemannianMeasure I (b).addHaar b
    ∃ (δ₀ D κ B C : ℝ) (S : Set E) (U : Set CoordinatePlane)
      (η : CoordinatePlane → ℝ) (χ : E → ℝ),
      0 < δ₀ ∧ 0 < D ∧ 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      IsCompact S ∧ S ⊆ (extChartAt I c).target ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ∩ range I ⊆ S ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, χ ((T).symm x) = 1 ∧
        ∀ i : Fin 2, fderiv ℝ χ ((T).symm x) (b i) = 0) ∧
    ∀ (K : Set M) (_hK : IsCompact K) (ρ : M → ℝ)
      (_hρ : MemLp ρ 2 (ν.restrict K)),
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ (C : Set E), IsCompact C → C ⊆ (extChartAt I c).target →
        ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 ((b).addHaar.restrict C)) →
      (∀ v : Test I ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I ν v) p)) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I ν v) p) ∂ν) = ∫ p in K, ρ p * fn I ν v p ∂ν) →
      ∀ (u : ℕ → Test I ν) (f : M → ℝ),
      MemLp f 2 (ν.restrict ((extChartAt I c).symm '' S)) →
      Tendsto (fun n ↦ (eLpNorm (fun p ↦ fn I ν (u n) p - f p)
        2 (ν.restrict ((extChartAt I c).symm '' S))).toReal) atTop (𝓝 0) →
      (∀ i, Tendsto (fun n ↦ (eLpNorm (fun y ↦
        fderivWithin ℝ (fn I ν (u n) ∘ (extChartAt I c).symm) (range I) y (b i) -
          gradientFieldChartReading I b c G i y) 2 ((b).addHaar.restrict S)).toReal)
          atTop (𝓝 0)) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
        ∃ (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ),
          (∀ i, MemLp (A i) 2 volume) ∧ MemLp R 2 volume ∧
          let V := scalar e c χ z f
          let J := fun i x ↦ χ ((T).symm x) * gradientFieldChartReading I b c G i ((T).symm x) +
            fderiv ℝ χ ((T).symm x) (b i) * f ((extChartAt I c).symm ((T).symm x))
          MemLp V 2 (volume.restrict upperHalfPlane) ∧
          (∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane)) ∧
          ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
            let Q := difference (fun x ↦ (η x)^2 * difference V a x) (-a)
            Integrable (fun x ↦ R x * Q x) (volume.restrict upperHalfPlane) ∧
            κ^2 * (∫ x in upperHalfPlane, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2) ≤
              - (2*κ) * (∫ x in upperHalfPlane, R x * Q x) +
              B*(∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
              C*D*(∫ x in upperHalfPlane, (difference V a x)^2) := by
  intro instMetric instContinuous ν
  obtain ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit, hchart, hcompare⟩ :=
    RiemannianSelectedEnergyComparison.integrated e c z g hzT hz
  refine ⟨δ₀, D, κ, B, C, S, U, η, χ, hδ₀, hD, hκ, hB, hC, hS, hST,
    hχ, hχc, hsχ, hU, hη, hηc, hsη, hone, hnorm, hd, hunit, ?_⟩
  intro K hK ρ hρ G hG hphys u f hf ht htd
  let : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b
  obtain ⟨hV, hJ, hVc, hweak, hzero, htests, hvalue, hfirst⟩ :=
    OriginalBoundaryEnergyApproximation.on_chart e (b).addHaar c χ hχ hχc z hS hST hsχ hz
      u f (gradientFieldChartReading I b c G) hf ht (fun i ↦ ⟨hG S hS hST i, htd i⟩)
  obtain ⟨δ₁, hδ₁, L, ψ, hL, hLT, hψ, hψc, hsψ, hA, hR, hshift, hidentity⟩ :=
    RiemannianBoundaryShiftedEnergyIdentity.of_physical_solution e c z g K hK ρ hz hρ G hG hphys
      χ hχ hχc S hS hST hsχ u f hf ht htd η (hη.of_le (by norm_num)) hηc
        U hU (fun _ hx ↦ hsη hx.1) hchart
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, _, _, hA, hR, ?_⟩
  intro V J
  refine ⟨hV, hJ, ?_⟩
  intro a ha Q
  have ha₀ := lt_of_lt_of_le ha (min_le_left _ _)
  have ha₁ := lt_of_lt_of_le ha (min_le_right _ _)
  have hn : boundaryPoint (-a) = -boundaryPoint a := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hneg : ‖boundaryPoint (-a)‖ < δ₁ := by simpa only [hn, norm_neg] using ha₁
  obtain ⟨hpair, hload, heq⟩ := hidentity a hneg
  have hb := hcompare G f _ hJ (fun i ↦ (hA i).restrict upperHalfPlane) hV a ha₀
    (fun x hx i ↦ (hshift x hx a ha₁ i).2)
  refine ⟨hload, ?_⟩
  rw [heq] at hb
  simpa only [mul_neg, neg_mul] using hb

end SteklovLean.RiemannianPhysicalEnergyComparison

/-- info: 'SteklovLean.RiemannianPhysicalEnergyComparison.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalEnergyComparison.of_physical_solution
