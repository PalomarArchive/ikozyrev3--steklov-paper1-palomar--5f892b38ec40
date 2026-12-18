module

public import SteklovLean.RiemannianLocalizedEnergyComparison
public import SteklovLean.BoundaryEnergyLocalization

@[expose] public section

noncomputable section
open Bundle Set Manifold Module MeasureTheory Filter
open scoped Topology Manifold ContDiff BigOperators
namespace SteklovLean.RiemannianSelectedEnergyComparison
open WeakW12LocalTraceClassical FullChartAffineWeakJet AffineHaarWeakTransport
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

/-- Select the scalar boundary localization and all intrinsic geometric energy
conditions before the physical solution is supplied. -/
theorem integrated
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (hz : z ∈ (extChartAt I c).target) (hzb : z ∈ frontier (range I)) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∃ (δ D κ B C : ℝ) (S : Set E) (U : Set CoordinatePlane)
      (η : CoordinatePlane → ℝ) (ψ : E → ℝ),
      0 < δ ∧ 0 < D ∧ 0 < κ ∧ 0 ≤ B ∧ 0 ≤ C ∧
      IsCompact S ∧ S ⊆ (extChartAt I c).target ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ∩ range I ⊆ S ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)) z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ψ (q x) = 1 ∧
        ∀ i : Fin 2, fderiv ℝ ψ (q x) (b i) = 0) ∧
      (∀ y ∈ range I, affine (coordinateFrame e) (-coordinateFrame e z) y ∈ U →
        y ∈ (extChartAt I c).target) ∧
      ∀ (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (f : M → ℝ)
        (A : Fin 2 → CoordinatePlane → ℝ),
        let V := scalar e c ψ z f
        let J := fun i x ↦ ψ (q x) * gradientFieldChartReading I b c G i (q x) +
          fderiv ℝ ψ (q x) (b i) * f ((extChartAt I c).symm (q x))
        (∀ i, MemLp (J i) 2 (volume.restrict upperHalfPlane)) →
        (∀ i, MemLp (A i) 2 (volume.restrict upperHalfPlane)) →
        MemLp V 2 (volume.restrict upperHalfPlane) →
        ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ i,
          difference (A i) a x = difference
            (fun y ↦ RiemannianWeakFluxL2.flux I b c G i (q y)) a x) →
        κ^2 * (∫ x in upperHalfPlane, (η x)^2 *
          ∑ i : Fin 2, (difference (J i) a x)^2) ≤
          2*κ * (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x *
            ((η x)^2*difference (J i) a x +
              fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)*difference V a x)) +
          B*(∫ x in upperHalfPlane, ∑ i : Fin 2, (J i x)^2) +
          C*D*(∫ x in upperHalfPlane, (difference V a x)^2) := by
  intro instMetric instContinuous
  let : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ, D, K, S, U, η, ψ, hδ, hD, hK, hconv, hKT, hU, hη, hc, hs,
    hone, hnorm, hd, hchart, hS, hST, hψ, hψc, hsψ, _hlocal, hunit,
    _hplateau, hread⟩ :=
    BoundaryEnergyLocalization.exists_localization e c z hz hzb
  obtain ⟨κ, B, C, hκ, hB, hC, he⟩ :=
    RiemannianLocalizedEnergyComparison.integrated e c z hK hconv hKT
  refine ⟨δ, D, κ, B, C, S, U, η, ψ, hδ, hD, hκ, hB, hC, hS, hST,
    hψ, hψc, hsψ, hU, hη, hc, hs, hone, hnorm, hd, hunit, hchart, ?_⟩
  intro G f A V J hJ hA hV a ha hflux
  apply he G (fun x ↦ f ((extChartAt I c).symm (q x))) V J A η
    (hη.of_le (by norm_num)) hc hJ hA hV a D hD.le
  intro x hx
  obtain ⟨hxK, haK, hvalue, hfirst, hscalar, hdiff⟩ :=
    hread f (gradientFieldChartReading I b c G) x hx a ha
  exact ⟨hxK, haK, (hnorm x).2.2, hd x, hscalar,
    fun i ↦ ⟨hfirst i, hdiff i, hflux x hx i⟩⟩

end SteklovLean.RiemannianSelectedEnergyComparison

/-- info: 'SteklovLean.RiemannianSelectedEnergyComparison.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSelectedEnergyComparison.integrated
