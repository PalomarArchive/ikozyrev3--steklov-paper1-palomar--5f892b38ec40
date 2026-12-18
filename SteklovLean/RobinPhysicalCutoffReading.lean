module

public import SteklovLean.OriginalRobinDifferenceIdentity
public import SteklovLean.OriginalLocalizedEnergyComparison

@[expose] public section

noncomputable section
open Bundle Manifold Set Function Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinPhysicalCutoffReading
open ImmersionCoordinates ImmersionChartFlux RiemannianGradient
open FullChartAffineWeakJet AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference WeakW12LocalTraceClassical
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
variable [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)) (c : M) (z : E)
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- On a genuine chart plateau the scalar, covector in the actual bundle
frame, and cutoff flux have their original coordinate readings. -/
theorem at_point (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (K : Set E) (hKT : K ⊆ (extChartAt I c).target) (ψ : E → ℝ)
    (x : CoordinatePlane) (hx : (T).symm x ∈ K)
    (hone : ψ ((T).symm x) = 1) (hd : fderiv ℝ ψ ((T).symm x) = 0) :
    let p := (extChartAt I c).symm ((T).symm x)
    scalar e c ψ z f x = f p ∧
    (∀ i : Fin 2, ψ ((T).symm x) * G p
      (frame (trivializationAt E (TangentSpace I (M := M)) c) b i p) +
        fderiv ℝ ψ ((T).symm x) (b i) * f p =
          gradientFieldChartReading I b c G i ((T).symm x)) ∧
    ∀ i : Fin 2, K.indicator (fun y ↦ ψ y * OriginalWeakFluxL2.flux b F c G i y) ((T).symm x) =
      OriginalWeakFluxL2.flux b F c G i ((T).symm x) := by
  intro p
  have hp : p ∈ (extChartAt I c).source :=
    (extChartAt I c).map_target (hKT hx)
  refine ⟨by simp only [scalar, hone, one_mul, p], ?_, ?_⟩
  · intro i
    simp only [hone, hd, one_mul, zero_apply, zero_mul, add_zero, gradientFieldChartReading]
    rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c _ hp i]
  · intro i
    rw [indicator_of_mem hx, hone, one_mul]

/-- One retained geometric plateau gives the exact base and shifted
readings required by the original bulk elliptic comparison, including the
true flux difference. No different scalar or covector is introduced. -/
theorem shifted (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (K : Set E) (hKT : K ⊆ (extChartAt I c).target) (ψ : E → ℝ)
    (η : CoordinatePlane → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hplateau : ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
      let y := (T).symm (tangentShift s x)
      y ∈ K ∧ (ψ =ᶠ[𝓝 y] fun _ ↦ 1) ∧ ψ y = 1 ∧ fderiv ℝ ψ y = 0) :
    let A := fun i ↦ (K.indicator (fun y ↦ ψ y * OriginalWeakFluxL2.flux b F c G i y)) ∘ (T).symm
    let V := scalar e c ψ z f
    let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
    let J := fun i x ↦ ψ ((T).symm x) * G (q x)
      (frame (trivializationAt E (TangentSpace I (M := M)) c) b i (q x)) +
        fderiv ℝ ψ ((T).symm x) (b i) * f (q x)
    ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      difference V a x = difference (fun y ↦ f (q y)) a x ∧
      ∀ i, J i x = gradientFieldChartReading I b c G i ((T).symm x) ∧
        difference (J i) a x = difference (fun y ↦ gradientFieldChartReading I b c G i ((T).symm y)) a x ∧
        difference (A i) a x = difference (fun y ↦ OriginalWeakFluxL2.flux b F c G i ((T).symm y)) a x := by
  intro A V q J x hx a ha
  have hz0 : boundaryPoint (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ := by simpa only [hz0, norm_zero] using hδ
  have hb := hplateau x hx 0 hzero
  simp only [tangentShift, hz0, add_zero] at hb
  have hn := hplateau x hx a ha
  have h0 := at_point e F c z f G K hKT ψ x hb.1 hb.2.2.1 hb.2.2.2
  have h1 := at_point e F c z f G K hKT ψ (tangentShift a x) hn.1 hn.2.2.1 hn.2.2.2
  refine ⟨?_, ?_⟩
  · simp only [difference, V, h0.1, h1.1]
    rfl
  · intro i
    have hJ0 : J i x = gradientFieldChartReading I b c G i ((T).symm x) := h0.2.1 i
    have hJ1 : J i (tangentShift a x) =
        gradientFieldChartReading I b c G i ((T).symm (tangentShift a x)) := h1.2.1 i
    refine ⟨hJ0, ?_, ?_⟩
    · simp only [difference, hJ0, hJ1]
    · simp only [difference, A, Function.comp_apply, h0.2.2 i, h1.2.2 i]

end SteklovLean.RobinPhysicalCutoffReading

/-- info: 'SteklovLean.RobinPhysicalCutoffReading.at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinPhysicalCutoffReading.at_point

/-- info: 'SteklovLean.RobinPhysicalCutoffReading.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinPhysicalCutoffReading.shifted
