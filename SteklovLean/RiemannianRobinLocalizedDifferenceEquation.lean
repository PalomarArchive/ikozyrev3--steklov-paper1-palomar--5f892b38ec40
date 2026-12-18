module

public import SteklovLean.RiemannianCenteredRobinEquation
public import SteklovLean.RobinBoundaryDifferenceEquation
public import SteklovLean.BoundaryDifferenceModelNeighborhood
public import SteklovLean.RiemannianWeakFluxL2
public import SteklovLean.RiemannianRobinBoundaryLocalization
public import SteklovLean.RobinTestLocalization

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinLocalizedDifferenceEquation
open RiemannianChartFlux RobinEnergySeminorm
open FullChartBoundaryParameter RiemannianBoundaryLength RiemannianGlobalBoundaryMeasure
open FullChartAffineWeakJet AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference HalfSpaceTangentialTranslation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- One physical buffer constructs the L2 flux, trace, mass and load for
every sufficiently small smooth difference test. The intrinsic metric density
and the intrinsic Robin equation are retained on the whole half-plane and line.
The buffer is locally one on both base and shifted cutoff supports. -/
theorem of_physical_solution (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (hb : IsCompact ((I).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range I)) (τ ρ : M → ℝ) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    MemLp τ 2 ν → MemLp ρ 2 ν →
    ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ,
      (∀ K : Set E, IsCompact K → K ⊆ (extChartAt I c).target →
        ∀ i, MemLp (gradientFieldChartReading I b c G i) 2 ((b).addHaar.restrict K)) →
      (∀ v : Test I μ ν,
        Integrable (fun p ↦ G p (ContGrad.grad I (fn I μ ν v) p)) μ ∧
        Integrable (fun p ↦ τ p * fn I μ ν v p) ν ∧
        Integrable (fun p ↦ ρ p * fn I μ ν v p) ν ∧
        (∫ p, G p (ContGrad.grad I (fn I μ ν v) p) ∂μ) +
          (∫ p, τ p * fn I μ ν v p ∂ν) = ∫ p, ρ p * fn I μ ν v p ∂ν) →
      let T := affine (coordinateFrame e) (-coordinateFrame e z)
      ∀ η : CoordinatePlane → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
        ∀ U : Set CoordinatePlane, IsOpen U → tsupport η ∩ upperHalfPlane ⊆ U →
        (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) →
        ∃ δ : ℝ, 0 < δ ∧ ∃ (K : Set E) (ψ : E → ℝ),
          IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧
          HasCompactSupport ψ ∧ tsupport ψ ∩ range I ⊆ K ∧
          (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
            let y := T.symm (tangentShift s x)
            y ∈ K ∧ (ψ =ᶠ[𝓝 y] fun _ ↦ 1) ∧ ψ y = 1 ∧ fderiv ℝ ψ y = 0) ∧
          let A := fun i ↦ (K.indicator (fun y ↦ ψ y * RiemannianWeakFluxL2.flux I b c G i y)) ∘ T.symm
          let u := fun t ↦ ψ (linePoint e z t) * τ (physicalPoint e z c t)
          let m := fun t ↦ density e g z c t * u t
          let r := fun t ↦ density e g z c t *
            (ψ (linePoint e z t) * ρ (physicalPoint e z c t))
          (∀ i, MemLp (A i) 2 volume) ∧ MemLp u 2 volume ∧ MemLp m 2 volume ∧ MemLp r 2 volume ∧
          ∀ f : CoordinatePlane → ℝ, ContDiffOn ℝ 2 f upperHalfPlane →
            ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
            let φ := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
            Integrable (fun x ↦ ∑ i : Fin 2, A i x * withinPartial φ i x)
              (volume.restrict upperHalfPlane) ∧
            Integrable (fun t ↦ m t * φ (boundaryPoint t)) volume ∧
            Integrable (fun t ↦ r t * φ (boundaryPoint t)) volume ∧
            (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * withinPartial φ i x) +
              (∫ t, m t * φ (boundaryPoint t)) = ∫ t, r t * φ (boundaryPoint t) := by
  intro instMetric instContinuous μ ν hτ hρ G hG hphys T η hη hηc U hU hs hchart
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, htest⟩ :=
    BoundaryDifferenceModelNeighborhood.exists_buffer e c z hz hηc hU hs hchart
  have hA (i : Fin 2) := RiemannianWeakFluxL2.localized I (b).addHaar b c G hK hKT
    (hG K hK hKT) ψ hψ.continuous (coordinateFrame e) (-coordinateFrame e z) i
  obtain ⟨hu, hm⟩ := RiemannianRobinBoundaryLocalization.cutoff_memLp
    e C g hb c z hz hK hKT ψ hψ.continuous hsψ hτ
  have hr := (RiemannianRobinBoundaryLocalization.cutoff_memLp
    e C g hb c z hz hK hKT ψ hψ.continuous hsψ hρ).2
  refine ⟨δ, hδ, K, ψ, hK, hKT, hψ, hψc, hsψ, hshift, hA, hu, hm, hr, ?_⟩
  intro f hf a ha φ
  let D := T '' (extChartAt I c).target
  let A0 := fun i x ↦ RiemannianWeakFluxL2.flux I b c G i (T.symm x)
  have ht := RobinBoundaryDifferenceEquation.test_admissible hf η hη hηc a
  have hD : MeasurableSet D := T.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_extChartAt_target c)
  have hDU : D ⊆ upperHalfPlane := by
    rintro _ ⟨y, hy, rfl⟩
    exact HalfSpaceEnergyLift.center_mem_upper e z hz (extChartAt_target_subset_range c hy)
  have hsD : tsupport φ ∩ upperHalfPlane ⊆ D := by
    intro x hx
    exact ⟨T.symm x, hKT (htest f a ha x hx).1, T.apply_symm_apply x⟩
  have hsphys : ∀ y ∈ range I, T y ∈ tsupport φ → y ∈ (extChartAt I c).target := by
    intro y hy hφ
    have hh := hKT (htest f a ha (T y) ⟨hφ, HalfSpaceEnergyLift.center_mem_upper e z hz hy⟩).1
    simpa only [T, Homeomorph.symm_apply_apply] using hh
  have hbd (t : ℝ) (ht : φ (boundaryPoint t) ≠ 0) :
      t ∈ parameterDomain e z c ∧ ψ (linePoint e z t) = 1 := by
    have hx : boundaryPoint t ∈ tsupport φ ∩ upperHalfPlane :=
      ⟨subset_tsupport φ ht, by simp [upperHalfPlane, boundaryPoint]⟩
    have hh := htest f a ha (boundaryPoint t) hx
    rw [← linePoint_eq_inverse_affine] at hh
    exact ⟨hKT hh.1, hh.2.2.1⟩
  have hraw := (RiemannianCenteredRobinEquation.of_physical_solution e C g hb c z hz τ ρ G hphys
    φ ht.1 ht.2 hsphys).2.2.2
  have H : (∫ x in D, ∑ i : Fin 2, A0 i x * withinPartial φ i x) +
      (∫ t in parameterDomain e z c, density e g z c t * τ (physicalPoint e z c t) *
        φ (boundaryPoint t)) =
      ∫ t in parameterDomain e z c, density e g z c t * ρ (physicalPoint e z c t) *
        φ (boundaryPoint t) := by
    simpa only [A0, RiemannianWeakFluxL2.contraction] using hraw
  apply RobinTestLocalization.equation (ht.1.of_le (by norm_num)) ht.2 hD hDU hsD
    (isOpen_parameterDomain e z c hz).measurableSet (fun t ht ↦ (hbd t ht).1)
    A0 _ _ _ _ _ ?_ ?_ ?_ (fun i ↦ (hA i).restrict upperHalfPlane) hm hr H
  · intro i x hx
    have hh := htest f a ha x hx
    simp only [A0, T, Function.comp_apply, indicator_of_mem hh.1, hh.2.2.1, one_mul]
  · intro t ht
    simp only [(hbd t ht).2, one_mul]
  · intro t ht
    simp only [(hbd t ht).2, one_mul]

end SteklovLean.RiemannianRobinLocalizedDifferenceEquation

/-- info: 'SteklovLean.RiemannianRobinLocalizedDifferenceEquation.of_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinLocalizedDifferenceEquation.of_physical_solution
