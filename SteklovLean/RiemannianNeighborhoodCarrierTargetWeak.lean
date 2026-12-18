module

public import SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings
public import SteklovLean.RiemannianCompatibleWeakW22
public import SteklovLean.WeakOpenCover
public import SteklovLean.ChartFieldMeasurability

@[expose] public section

/-!
# A neighbourhood weak carrier on a fixed full interior atlas

Canonical target readings remove the source-patch dependence, so the genuine
open cover from the neighbourhood atlas glues to a weak second-order graph on
every chart of any preselected full atlas.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianNeighborhoodCarrierTargetWeak

open GenuineWeakW22 InvariantWeakW22 WeakDeriv ClosableManifold
open WeakCotangentGluing WeakCotangentTransition RiemannianNeighborhoodCarrierTransport
open RiemannianNeighborhoodCarrierCanonicalReadings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)

/-- The physical scalar, covector, and Levi--Civita Hessian of a neighbourhood
carrier satisfy the ordered weak contract throughout an arbitrary target
interior chart. -/
theorem weak_second_on_chart
    (hcover : ∀ p : M, ∃ n, A.patch n ∈ 𝓝 p)
    (hweak : ∀ n i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    (hgr : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p)
    (hconn : ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) A u)
    (c : M) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c u.fn)
      (first I b A c u i) (second I b A c u i j)
      (b i) (b j) (chartU I c) := by
  exact WeakOpenCover.weakSecond
    (fun n ↦ isOpen_targetDomain I A n c) (cover_target I A c hcover)
    (fun n ↦
      RiemannianNeighborhoodCarrierCanonicalReadings.weak_second_on_targetDomain
        I μ b A n c u (hweak n) hgr hconn i j)

/-- On every chart of a fixed full atlas, the canonical raw record made from
the neighbourhood carrier's three global fields has the required weak
second-order readings. -/
theorem rawFromFields_weak_reading
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hcover : ∀ p : M, ∃ n, A.patch n ∈ 𝓝 p)
    (hweak : ∀ n i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    (hgr : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p)
    (hconn : ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) A u)
    (m : ℕ) (i j : Fin 2) :
    let r' := RiemannianCompatibleWeakW22.rawFromFields I b (D.fullAtlas I)
      u.fn u.gradient u.hessian
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (D.centres m) r'.fn)
      (gradientCoeffChartReading I r' m i) (rawSecondChartReading I r' m i j)
      (b i) (b j) (WeakW22Atlas.testDomain I (D.fullAtlas I) m) := by
  dsimp only
  rw [D.testDomain_fullAtlas I m]
  apply (weak_second_on_chart I μ b A u hcover hweak hgr hconn
    (D.centres m) i j).congr_on
  · intro _ _
    rfl
  · intro z hz
    unfold gradientCoeffChartReading
    unfold RiemannianCompatibleWeakW22.rawFromFields
    unfold ConnectionCompatibleWeakW22.rawFromFields
    change first I b A (D.centres m) u i z =
      u.gradient ((extChartAt I (D.centres m)).symm z)
        (chartFrameFib I (D.centres m) ((extChartAt I (D.centres m)).symm z) (b i))
    rfl
  · intro z hz
    unfold rawSecondChartReading
    unfold RiemannianCompatibleWeakW22.rawFromFields
    unfold ConnectionCompatibleWeakW22.rawFromFields
    change second I b A (D.centres m) u i j z =
      u.hessian ((extChartAt I (D.centres m)).symm z)
          (chartFrameFib I (D.centres m) ((extChartAt I (D.centres m)).symm z) (b i))
          (chartFrameFib I (D.centres m) ((extChartAt I (D.centres m)).symm z) (b j)) +
        basisCovector b (fun k ↦
          u.gradient ((extChartAt I (D.centres m)).symm z)
            (chartFrameFib I (D.centres m)
              ((extChartAt I (D.centres m)).symm z) (b k)))
          (RiemannianChartHessian.coefficients I (D.centres m)
            ((extChartAt I (D.centres m)).symm z) (b i) (b j))
    unfold RiemannianNeighborhoodCarrierCanonicalReadings.second
    dsimp only
    have hp : (extChartAt I (D.centres m)).symm z ∈
        (extChartAt I (D.centres m)).source :=
      (extChartAt I (D.centres m)).map_target hz.1
    let Γ := RiemannianChartHessian.coefficients I (D.centres m)
      ((extChartAt I (D.centres m)).symm z) (b i) (b j)
    have hc := congrArg (fun η : TangentSpace I ((extChartAt I (D.centres m)).symm z) →L[ℝ] ℝ ↦
        η (chartFrameFib I (D.centres m)
          ((extChartAt I (D.centres m)).symm z) Γ))
      (CoordinateWeakD1.chartCovector_basisReadings_eq I b (D.centres m)
        ((extChartAt I (D.centres m)).symm z) hp
        (u.gradient ((extChartAt I (D.centres m)).symm z)))
    rw [WeakCotangentTransition.chartCovector_chartFrameFib I hp] at hc
    rw [hc]

/-- Packaged specialization: every intrinsic carrier assembled from physical
neighbourhoods has canonical weak readings on any fixed full atlas. -/
theorem of_isCarrier
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hcarrier : RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G Hess A u)
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (m : ℕ) (i j : Fin 2) :
    let r' := RiemannianCompatibleWeakW22.rawFromFields I b (D.fullAtlas I)
      u.fn u.gradient u.hessian
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (D.centres m) r'.fn)
      (gradientCoeffChartReading I r' m i) (rawSecondChartReading I r' m i j)
      (b i) (b j) (WeakW22Atlas.testDomain I (D.fullAtlas I) m) := by
  exact rawFromFields_weak_reading I μ b A u D
    (RiemannianWeakW22CarrierAssembly.IsCarrier.cover I b hcarrier)
    (RiemannianWeakW22CarrierAssembly.IsCarrier.weak_second I b hcarrier)
    (RiemannianWeakW22CarrierAssembly.IsCarrier.gradient_reconstruction I b hcarrier)
    (RiemannianWeakW22CarrierAssembly.IsCarrier.connection I b hcarrier) m i j

/-- Once the three global weighted L² slots are known, a neighbourhood
carrier becomes a genuine Riemannian-compatible weak W²² representative on
any fixed full atlas.  All coefficient measurability and weak derivatives on
that target atlas are derived here. -/
def compatible_of_isCarrier
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hcarrier : RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G Hess A u)
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hvalue : MemLp u.fn 2 (MS.mu0 I μ b rho δ))
    (hgradient : MemLp (invariantGradientNorm I u) 2 (MS.mu1 I μ b rho δ))
    (hhessian : MemLp (invariantHessianNorm I hE u) 2 (MS.mu2 I μ b rho δ)) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
      I μ b rho δ hE (D.fullAtlas I) := by
  have hsym := RiemannianWeakW22CarrierAssembly.IsCarrier.symmetric I b hcarrier
  have hweighted :=
    RiemannianWeakW22CarrierAssembly.IsCarrier.weighted I b hcarrier rho δ hE
  have hgc := hweighted.1
  have hhc := hweighted.2.1
  have hgrw := hweighted.2.2.1
  have hhrw := hweighted.2.2.2.1
  let r := RiemannianCompatibleWeakW22.rawFromFields I b (D.fullAtlas I)
    u.fn u.gradient u.hessian
  have hgm (m : ℕ) (i : Fin 2) : AEStronglyMeasurable
      (r.gradientCoeff m i) ((MS.mu1 I μ b rho δ).restrict ((D.fullAtlas I).patch m)) := by
    apply ChartFieldMeasurability.covector_on_chart_of_patches I b
      (MS.mu1 I μ b rho δ) A u.gradient
    intro n k
    apply (hgc n k).congr
    filter_upwards [hgrw n, ae_restrict_mem (A.patch_measurable n)] with p hp hpatch
    rw [hp]
    exact (InvariantWeakCoefficientBounds.localCotangentField_apply_chartFrame
      I b (A.centres n) p (A.patch_subset_source n hpatch) (u.gradientCoeff n) k).symm
  have hhm (m : ℕ) (i j : Fin 2) : AEStronglyMeasurable
      (r.hessianCoeff m i j) ((MS.mu2 I μ b rho δ).restrict ((D.fullAtlas I).patch m)) := by
    apply ChartFieldMeasurability.covariant2_on_chart_of_patches I b
      (MS.mu2 I μ b rho δ) A u.hessian
    intro n k l
    apply (hhc n k l).congr
    filter_upwards [hhrw n, ae_restrict_mem (A.patch_measurable n)] with p hp hpatch
    rw [hp]
    have hs := A.patch_subset_source n hpatch
    have he := IntrinsicChartNorm.localCovariant2Field_frame_reading
      I b hs (u.hessianCoeff n) k l
    simp only [← InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
      I b (A.centres n) p hs] at he
    exact he.symm
  have hdata : InvariantWeakW22Data I μ b rho δ hE (D.fullAtlas I) r := by
    refine ⟨hgm, hhm, ?_, ?_, hsym, ?_, hvalue, hgradient, hhessian⟩
    · intro m
      filter_upwards [ae_restrict_mem ((D.fullAtlas I).patch_measurable m)] with p hp
      exact InvariantWeakLimitCarrier.localCotangentField_of_frame_readings I b hp _
    · intro m
      filter_upwards [ae_restrict_mem ((D.fullAtlas I).patch_measurable m)] with p hp
      exact InvariantWeakLimitCarrier.localCovariant2Field_of_frame_readings I b hp _
    · exact of_isCarrier I μ b A u f G Hess hcarrier D
  exact ⟨⟨r, hdata⟩,
    RiemannianCompatibleWeakW22.rawFromFields_hasMetricHessian I b
      (D.fullAtlas I) (MS.mu2 I μ b rho δ) u.fn u.gradient u.hessian⟩

/-- The fixed-atlas compatible representative constructed from a carrier has
exactly the carrier's physical scalar, gradient and Hessian fields.  This is
the stable interface used by Green and conormal arguments downstream. -/
theorem compatible_of_isCarrier_readings
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hcarrier : RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G Hess A u)
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hvalue : MemLp u.fn 2 (MS.mu0 I μ b rho δ))
    (hgradient : MemLp (invariantGradientNorm I u) 2 (MS.mu1 I μ b rho δ))
    (hhessian : MemLp (invariantHessianNorm I hE u) 2 (MS.mu2 I μ b rho δ)) :
    let v := compatible_of_isCarrier I μ b A u rho δ hE f G Hess
      hcarrier D hvalue hgradient hhessian
    (InvariantWeakW22T.raw I μ b v.1).fn = f ∧
      (InvariantWeakW22T.raw I μ b v.1).gradient = G ∧
      (∀ᵐ p ∂Pointwise.riemannianMeasure I μ b,
        (InvariantWeakW22T.raw I μ b v.1).hessian p = Hess p) := by
  dsimp only [compatible_of_isCarrier]
  exact ⟨RiemannianWeakW22CarrierAssembly.IsCarrier.fn_eq I b
      (C := A) (u := u) hcarrier,
    RiemannianWeakW22CarrierAssembly.IsCarrier.gradient_eq I b
      (C := A) (u := u) hcarrier,
    RiemannianWeakW22CarrierAssembly.IsCarrier.hessian_eq_ae I b
      (C := A) (u := u) hcarrier⟩

end SteklovLean.RiemannianNeighborhoodCarrierTargetWeak

section AxiomCheck

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.weak_second_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.weak_second_on_chart

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.rawFromFields_weak_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.rawFromFields_weak_reading

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.of_isCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.of_isCarrier

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier_readings

end AxiomCheck
