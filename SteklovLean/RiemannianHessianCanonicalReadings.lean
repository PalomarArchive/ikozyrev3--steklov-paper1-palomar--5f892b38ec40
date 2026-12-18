module

public import SteklovLean.RiemannianHessianBoundaryAgreement
public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.RiemannianConnectionCoefficientBounds

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianHessianCanonicalReadings
open ImmersionCoordinates ImmersionPullbackMetric
open WeakCorrectedHessianGluing InvariantFieldChartLimits
open InvariantWeakCoefficientBounds InvariantWeakLimitCarrier
open WeakCotangentGluing WeakCotangentTransition WeakCotangentRiemannian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- The canonical raw ordered second reading determined by an intrinsic
covector field, a covariant Hessian and the Levi--Civita connection. -/
def rawSecondFieldChartReading (c : M)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (i j : Fin 2) (y : E) : ℝ :=
  let p := (extChartAt I c).symm y
  A p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) +
    basisCovector b (fun k ↦ G p (chartFrameFib I c p (b k)))
      (RiemannianChartHessian.coefficients I c p (b i) (b j))

/-- Reading a model bilinear form through its own chart frame returns its
original model value. -/
theorem chartCovariant2_apply_chartFrame (c p : M)
    (hp : p ∈ (extChartAt I c).source) (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    GenuineWeakW22.chartCovariant2 I c p B
        (chartFrameFib I c p v) (chartFrameFib I c p w) = B v w := by
  unfold GenuineWeakW22.chartCovariant2
  change B
    (((tangentCoordChange I p c p).comp
      (tangentModelEquiv (I := I) p).toContinuousLinearMap) (chartFrameFib I c p v))
    (((tangentCoordChange I p c p).comp
      (tangentModelEquiv (I := I) p).toContinuousLinearMap) (chartFrameFib I c p w)) = B v w
  simp only [ContinuousLinearMap.comp_apply]
  have hmodel (z : E) :
      (tangentModelEquiv (I := I) p).toContinuousLinearMap (chartFrameFib I c p z) =
        (tangentCoordChange I c p p) z := rfl
  rw [hmodel, hmodel]
  have hcancel (z : E) :
      (tangentCoordChange I p c p) ((tangentCoordChange I c p p) z) = z := by
    rw [tangentCoordChange_comp (I := I)
      (h := ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩)]
    exact tangentCoordChange_self (I := I) hp
  rw [hcancel, hcancel]

/-- The canonical raw reading recovers the supplied weak second coefficient
from the corrected intrinsic tensor and the same covector. -/
theorem raw_eq (c : M) (y : E) (hy : y ∈ (extChartAt I c).target)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (J : Fin 2 → Fin 2 → E → ℝ)
    (hA : A ((extChartAt I c).symm y) =
      RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c
        (gradientFieldChartReading I b c G) J ((extChartAt I c).symm y)) (i j : Fin 2) :
    rawSecondFieldChartReading I b c G A i j y = J i j y := by
  let p := (extChartAt I c).symm y
  have hp : p ∈ (extChartAt I c).source := (extChartAt I c).map_target hy
  unfold rawSecondFieldChartReading
  dsimp only
  rw [hA]
  unfold RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart
  rw [chartCovariant2_apply_chartFrame I c p hp]
  rw [CovariantHessianTransition.correctedChartHessian_apply]
  rw [WeakCorrectedHessianTransition.basisBilinear_apply_basis]
  have hpy : extChartAt I c p = y := (extChartAt I c).right_inv hy
  have hread (a : Fin 2) : gradientFieldChartReading I b c G a (extChartAt I c p) =
      G p (chartFrameFib I c p (b a)) := by
    exact congrArg (fun x : M ↦ G x (chartFrameFib I c x (b a)))
      ((extChartAt I c).left_inv hp)
  rw [hpy]
  have hreadY (a : Fin 2) : gradientFieldChartReading I b c G a y =
      G p (chartFrameFib I c p (b a)) := by
    rw [← hpy]
    exact hread a
  simp only [hreadY]
  change J i j y -
      basisCovector b (fun k ↦ G p (chartFrameFib I c p (b k)))
        (RiemannianChartHessian.coefficients I c p (b i) (b j)) +
      basisCovector b (fun k ↦ G p (chartFrameFib I c p (b k)))
        (RiemannianChartHessian.coefficients I c p (b i) (b j)) = J i j y
  ring

/-- On a compatible physical compact the canonical raw readings agree AE
with the local weak second coefficients. -/
theorem physical_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
      (J i j) (b i) (b j) S)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hKS : K ∩ interior (range I) ⊆ S) (i j : Fin 2) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K),
      rawSecondFieldChartReading I b c G A i j (extChartAt I c p) =
        J i j (extChartAt I c p) := by
  have he := RiemannianHessianBoundaryAgreement.ae_eq I b μ f G A hA c J hS hw hK hKT hKS
  have hP := hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT)
  filter_upwards [he, ae_restrict_mem hP.measurableSet] with p hp hpK
  obtain ⟨y, hy, rfl⟩ := hpK
  simpa only [(extChartAt I c).right_inv (hKT hy)] using
    raw_eq I b c y (hKT hy) G A J hp i j

/-- Physical AE agreement pulls back to Haar AE agreement on the compact. -/
theorem haar_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
      (J i j) (b i) (b j) S)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hKS : K ∩ interior (range I) ⊆ S) (i j : Fin 2) :
    rawSecondFieldChartReading I b c G A i j =ᵐ[μ.restrict K] J i j := by
  have he := physical_ae I b μ f G A hA c J hS hw hK hKT hKS i j
  have hew : (fun p ↦ rawSecondFieldChartReading I b c G A i j (extChartAt I c p)) =ᵐ[
      (((Pointwise.riemannianMeasure I μ b).withDensity (Pointwise.wt (fun _ ↦ 1) 0)).restrict
        ((extChartAt I c).symm '' K))] (fun p ↦ J i j (extChartAt I c p)) := by
    change ∀ᵐ p ∂_, _
    simpa [Pointwise.wt] using he
  have hh := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq I μ b c
    (rho := fun _ ↦ 1) continuous_const (fun _ ↦ zero_lt_one) 0 hK hKT hew
  filter_upwards [hh, ae_restrict_mem hK.measurableSet] with y hy hyK
  simpa only [(extChartAt I c).right_inv (hKT hyK)] using hy

/-- On the interior of a compatible full-chart compact, the canonical
readings satisfy the ordered weak second identities. -/
theorem weak_on_interior (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (c : M) (J : Fin 2 → Fin 2 → E → ℝ) {S : Set E} (hS : IsOpen S)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
      (J i j) (b i) (b j) S)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I c).target)
    (hKS : K ∩ interior (range I) ⊆ S) (i j : Fin 2) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
      (rawSecondFieldChartReading I b c G A i j) (b i) (b j) (interior K) := by
  have hUS : interior K ⊆ S := fun y hy ↦ hKS
    ⟨interior_subset hy, interior_mono (hKT.trans (extChartAt_target_subset_range c)) hy⟩
  have h := (hw i j).restrict hUS
  have he := (ae_restrict_iff' hK.measurableSet).mp
    (haar_ae I b μ f G A hA c J hS hw hK hKT hKS i j)
  have hfirst : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i) (b i) (interior K) :=
    ⟨h.1.1, fun C hC hCU ↦ ⟨(h.2 C hC hCU).1, (h.2 C hC hCU).2.1⟩⟩
  have hsecond : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 μ
      (gradientFieldChartReading I b c G i) (J i j) (b j) (interior K) :=
    ⟨h.1.2, fun C hC hCU ↦ ⟨(h.2 C hC hCU).2.1, (h.2 C hC hCU).2.2⟩⟩
  apply hfirst.second
  apply hsecond.congr_ae_on (Filter.Eventually.of_forall (fun _ _ ↦ rfl))
  filter_upwards [he] with y hy hyU
  exact (hy (interior_subset hyU)).symm

end SteklovLean.RiemannianHessianCanonicalReadings

/-- info: 'SteklovLean.RiemannianHessianCanonicalReadings.weak_on_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianHessianCanonicalReadings.weak_on_interior
