module

public import SteklovLean.BoundaryDifferenceModelNeighborhood
public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.RiemannianCoordinateLoadL2

@[expose] public section

noncomputable section
open Bundle Set Function Manifold MeasureTheory
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianBoundaryShiftedFluxLocalization
open HalfSpaceTangentialTranslation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
open FullChartAffineWeakJet AffineHaarWeakTransport InvariantFieldChartLimits
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- A common geometric cutoff constructs actual global L2 flux/load readings
agreeing with the original ones on every sufficiently small difference test. -/
theorem exists_localization (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ (K : Set E), IsCompact K → K ⊆ (extChartAt I c).target →
      ∀ j : Fin 2, MemLp (gradientFieldChartReading I b c G j) 2 ((b).addHaar.restrict K))
    {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2 ((Pointwise.riemannianMeasure I (b).addHaar b).restrict S))
    (hz : z ∈ frontier (range I)) {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U) (hs : tsupport η ∩ upperHalfPlane ⊆ U)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (K : Set E) (ψ : E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ∩ range I ⊆ K ∧
      let A := fun i ↦ (K.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)) ∘ (T).symm
      let R := (K.indicator (fun y ↦ ψ y * (RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
        (S.indicator ρ) ((extChartAt I c).symm y)))) ∘ (T).symm
      (∀ i, MemLp (A i) 2 volume) ∧ MemLp R 2 volume ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        ∀ i, A i x = RiemannianWeakFluxL2.flux I b c G i ((T).symm x) ∧
          difference (A i) a x =
            difference (fun y ↦ RiemannianWeakFluxL2.flux I b c G i ((T).symm y)) a x) ∧
      ∀ (f : CoordinatePlane → ℝ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
        ∀ x ∈ tsupport (difference (fun y ↦ (η y)^2 * difference f a y) (-a)) ∩ upperHalfPlane,
          (∀ i, A i x = RiemannianWeakFluxL2.flux I b c G i ((T).symm x)) ∧
          R x = RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
            (S.indicator ρ) ((extChartAt I c).symm ((T).symm x)) := by
  obtain ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, htest⟩ :=
    BoundaryDifferenceModelNeighborhood.exists_buffer e c z hz hc hU hs hchart
  have hf := RiemannianCoordinateLoadL2.on_compact I (b).addHaar b hS hρ c hK hKT
  let u := hf.toLp _
  have hr := CompactAffineL2Convergence.reading_ae (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) hK ψ hψ.continuous u hf.coeFn_toLp
  have hload : MemLp ((K.indicator (fun y ↦ ψ y *
      (RiemannianChartArea.area I b c ((extChartAt I c).symm y) *
        (S.indicator ρ) ((extChartAt I c).symm y)))) ∘ (T).symm) 2 volume :=
    (Lp.memLp (CompactAffineL2Convergence.reading (b).addHaar volume
      (coordinateFrame e) (-coordinateFrame e z) hK ψ hψ.continuous u)).ae_eq hr
  refine ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, ?_⟩
  dsimp only
  refine ⟨fun i ↦ RiemannianWeakFluxL2.localized I (b).addHaar b c G hK hKT
      (hG K hK hKT) ψ hψ.continuous (coordinateFrame e) (-coordinateFrame e z) i,
    hload, ?_, ?_⟩
  · intro x hx a ha i
    have hbzero : boundaryPoint (0 : ℝ) = 0 := by
      ext j
      fin_cases j <;> simp [boundaryPoint]
    have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ := by simpa only [hbzero, norm_zero] using hδ
    have hbase := hshift x hx 0 hzero
    simp only [tangentShift, hbzero, add_zero] at hbase
    have hnext := hshift x hx a ha
    have hread0 : K.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)
        ((T).symm x) = RiemannianWeakFluxL2.flux I b c G i ((T).symm x) := by
      rw [indicator_of_mem hbase.1, hbase.2.2.1, one_mul]
    have hreada : K.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)
        ((T).symm (tangentShift a x)) =
          RiemannianWeakFluxL2.flux I b c G i ((T).symm (tangentShift a x)) := by
      rw [indicator_of_mem hnext.1, hnext.2.2.1, one_mul]
    exact ⟨hread0, by simp only [difference, Function.comp_apply, hread0, hreada]⟩
  · intro f a ha x hx
    obtain ⟨hxK, _, hxψ, _⟩ := htest f a ha x hx
    simp only [Function.comp_apply, indicator_of_mem hxK, hxψ, one_mul, implies_true, and_self]

end SteklovLean.RiemannianBoundaryShiftedFluxLocalization

/-- info: 'SteklovLean.RiemannianBoundaryShiftedFluxLocalization.exists_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryShiftedFluxLocalization.exists_localization
