module

public import SteklovLean.RiemannianWeakW22CarrierAssembly
public import SteklovLean.RiemannianCompactChartPhysicalL2
public import SteklovLean.RiemannianInteriorCoefficientL2
public import SteklovLean.RiemannianWeakHessianSymmetry
public import SteklovLean.BoundaryHalfBallNeighborhood

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianEnergyWeakW22Poisson
open GenuineWeakW22 InvariantFieldChartLimits RiemannianGradient
open FullChartAffineWeakJet HalfSpaceW22Extension AffineHaarWeakTransport
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Model-coordinate L2 for the energy gradient supplies the missing physical
first-order coefficient in every compatible Hessian neighborhood. Hence the
intrinsic Hessian neighborhoods assemble into one weak-W22 carrier. -/
theorem exists_of_neighborhoods (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hsym : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b),
      ∀ v w, A p v w = A p w v)
    (hgradient : ∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K →
      K ⊆ (extChartAt I c).target →
      let q := (extChartAt I c).symm
      let v := frame (trivializationAt E (TangentSpace I (M := M)) c) b i
      MemLp (fun y ↦ G (q y) (v (q y))) 2 (μ.restrict K))
    (hlocal : ∀ p : M, ∃ (c : M) (K S : Set E) (J : Fin 2 → Fin 2 → E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧
      ((extChartAt I c).symm '' K) ∈ nhds p ∧
      IsOpen S ∧ K ∩ interior (range I) ⊆ S ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (J i j) (b i) (b j) S) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i))
        (chartFrameFib I c q (b j))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G A C u := by
  apply RiemannianWeakW22CarrierAssembly.exists_carrier I b μ f G A hA hsym
  intro p
  obtain ⟨c, K, S, J, hK, hKT, hN, hS, hKS, hw, hh⟩ := hlocal p
  refine ⟨c, K, S, J, hK, hKT, hN, hS, hKS, hw, ?_, hh⟩
  intro i
  have hframe := RiemannianCompactChartPhysicalL2.transfer_signed I μ b c
    (fun q ↦ G q (frame (trivializationAt E (TangentSpace I (M := M)) c) b i q))
    hK hKT (hgradient c i K hK hKT)
  apply hframe.ae_eq
  have hP := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  filter_upwards [ae_restrict_mem hP.measurableSet] with q hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c _
    ((extChartAt I c).map_target (hKT hy)) i]

end SteklovLean.RiemannianEnergyWeakW22Poisson

/-- info: 'SteklovLean.RiemannianEnergyWeakW22Poisson.exists_of_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyWeakW22Poisson.exists_of_neighborhoods

namespace SteklovLean.RiemannianEnergyWeakW22Poisson
open GenuineWeakW22 InvariantFieldChartLimits RiemannianGradient
open FullChartAffineWeakJet HalfSpaceW22Extension AffineHaarWeakTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Interior weak Hessian charts and the boundary half-ball estimates produced
by the energy argument give the compatible neighborhoods required by
`exists_of_neighborhoods`. -/
theorem exists_of_boundary_regular_data
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I (halfSpaceBasis e)
      (halfSpaceBasis e).addHaar f G A)
    (hzero : ∀ p, p ∉ (I).interior M → A p = 0)
    (hgradient : ∀ (c : M) (i : Fin 2) (K : Set E), IsCompact K →
      K ⊆ (extChartAt I c).target →
      let q := (extChartAt I c).symm
      let v := frame (trivializationAt E (TangentSpace I (M := M)) c)
        (halfSpaceBasis e) i
      MemLp (fun y ↦ G (q y) (v (q y))) 2 ((halfSpaceBasis e).addHaar.restrict K))
    (hboundary : ∀ (c : M) (z : E), z ∈ frontier (range I) →
      z ∈ (extChartAt I c).target →
      ∃ r : ℝ, 0 < r ∧
        let T := affine (coordinateFrame e) (-coordinateFrame e z)
        MemLp (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
          («I» := I) (by simpa using
            (Module.finrank_eq_card_basis (halfSpaceBasis e))) A) 2
          ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e)).restrict ((extChartAt I c).symm ''
              (T.symm '' (Metric.closedBall (T z) r ∩ upperHalfPlane)))) ∧
        let Km := T.symm '' (Metric.closedBall (T z) r ∩ upperHalfPlane)
        IsCompact Km ∧ Km ⊆ (extChartAt I c).target ∧
        ∃ (O : Set E) (J : Fin 2 → Fin 2 → E → ℝ), IsOpen O ∧
          Km ∩ interior (range I) ⊆ O ∧
          (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2
            (halfSpaceBasis e).addHaar (ClosableManifold.chartRep I c f)
            (gradientFieldChartReading I (halfSpaceBasis e) c G i)
            (J i j) (halfSpaceBasis e i) (halfSpaceBasis e j) O) ∧
          ∀ i j, MemLp (fun p ↦ A p (chartFrameFib I c p (halfSpaceBasis e i))
            (chartFrameFib I c p (halfSpaceBasis e j))) 2
            ((Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e)).restrict ((extChartAt I c).symm '' Km))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
        (halfSpaceBasis e).addHaar f G A C u := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    isClosed_le continuous_const (by fun_prop)
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := hclosed.locallyCompactSpace
  apply exists_of_neighborhoods I (halfSpaceBasis e) (halfSpaceBasis e).addHaar
    f G A hA (RiemannianWeakHessianSymmetry.ae I (halfSpaceBasis e)
      (halfSpaceBasis e).addHaar f G A hA hzero) hgradient
  intro p
  rcases (I).isInteriorPoint_or_isBoundaryPoint p with hp | hp
  · exact RiemannianInteriorCoefficientL2.neighborhood I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G A hA p hp
  · obtain ⟨r, hr, _hL, hK, hKT, O, J, hO, hKO, hw, hh⟩ :=
      hboundary p (extChartAt I p p) hp (mem_extChartAt_target p)
    exact ⟨p, _, O, J, hK, hKT,
      BoundaryHalfBallNeighborhood.image_mem_nhds e p hp hr, hO, hKO, hw, hh⟩

end SteklovLean.RiemannianEnergyWeakW22Poisson

/-- info: 'SteklovLean.RiemannianEnergyWeakW22Poisson.exists_of_boundary_regular_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyWeakW22Poisson.exists_of_boundary_regular_data
