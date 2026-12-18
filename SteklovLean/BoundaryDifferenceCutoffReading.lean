module

public import SteklovLean.BoundaryDifferenceModelNeighborhood
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

noncomputable section
open Set Function Manifold Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.BoundaryDifferenceCutoffReading
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
open HalfSpaceTangentialTranslation FullChartAffineWeakJet AffineHaarWeakTransport
open WeakW12LocalTraceClassical
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- One geometric cutoff preserves the scalar and the full first weak reading,
and their actual signed differences, on the energy cutoff support. -/
theorem exists_reading (hz : z ∈ frontier (range I))
    {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U) (hs : tsupport η ∩ upperHalfPlane ⊆ U)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (K : Set E) (ψ : E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ∩ range I ⊆ K ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane,
        ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        ψ ((T).symm x) = 1 ∧ ψ ((T).symm (tangentShift a x)) = 1) ∧
      ∀ (f : M → ℝ) (h : Fin 2 → E → ℝ),
        let V := scalar e c ψ z f
        let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
        let J := fun i x ↦ ψ ((T).symm x) * h i ((T).symm x) +
          fderiv ℝ ψ ((T).symm x) (halfSpaceBasis e i) * f (q x)
        ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
          V x = f (q x) ∧ (∀ i, J i x = h i ((T).symm x)) ∧
          difference V a x = difference (fun y ↦ f (q y)) a x ∧
          ∀ i, difference (J i) a x = difference (fun y ↦ h i ((T).symm y)) a x := by
  obtain ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, htest⟩ :=
    BoundaryDifferenceModelNeighborhood.exists_buffer e c z hz hc hU hs hchart
  refine ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, ?_, ?_, ?_⟩
  · intro x hx
    have hbzero : boundaryPoint (0 : ℝ) = 0 := by
      ext i
      fin_cases i <;> simp [boundaryPoint]
    have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ := by
      simpa only [hbzero, norm_zero] using hδ
    have hb := hshift x hx 0 hzero
    simpa only [tangentShift, hbzero, add_zero] using hb.2.1
  · intro x hx a ha
    have hbzero : boundaryPoint (0 : ℝ) = 0 := by
      ext i
      fin_cases i <;> simp [boundaryPoint]
    have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ := by
      simpa only [hbzero, norm_zero] using hδ
    have hb := hshift x hx 0 hzero
    have ha' := hshift x hx a ha
    constructor
    · simpa only [tangentShift, hbzero, add_zero] using hb.2.2.1
    · exact ha'.2.2.1
  intro f h V q J x hx a ha
  have hbzero : boundaryPoint (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ := by
    simpa only [hbzero, norm_zero] using hδ
  have hb := hshift x hx 0 hzero
  have ha' := hshift x hx a ha
  have hb' : ψ ((T).symm x) = 1 ∧ fderiv ℝ ψ ((T).symm x) = 0 := by
    simpa only [tangentShift, hbzero, add_zero] using hb.2.2
  have hV0 : V x = f (q x) := by
    change ψ ((T).symm x) * f (q x) = _
    rw [hb'.1, one_mul]
  have hVa : V (tangentShift a x) = f (q (tangentShift a x)) := by
    change ψ ((T).symm (tangentShift a x)) * f (q (tangentShift a x)) = _
    rw [ha'.2.2.1, one_mul]
  have hJ0 (i : Fin 2) : J i x = h i ((T).symm x) := by
    simp only [J, hb'.1, hb'.2, one_mul, zero_apply, zero_mul, add_zero]
  have hJa (i : Fin 2) : J i (tangentShift a x) = h i ((T).symm (tangentShift a x)) := by
    simp only [J, ha'.2.2.1, ha'.2.2.2, one_mul, zero_apply, zero_mul, add_zero]
  refine ⟨hV0, hJ0, ?_, ?_⟩
  · simp only [difference, hVa, hV0]
  · intro i
    simp only [difference, hJa, hJ0]

end SteklovLean.BoundaryDifferenceCutoffReading

/-- info: 'SteklovLean.BoundaryDifferenceCutoffReading.exists_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryDifferenceCutoffReading.exists_reading
