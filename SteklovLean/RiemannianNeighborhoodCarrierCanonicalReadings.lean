module

public import SteklovLean.RiemannianNeighborhoodCarrierTransport
public import SteklovLean.RiemannianWeakCorrectedHessianTransition
public import SteklovLean.RiemannianHessianCanonicalReadings
public import SteklovLean.BoundaryWeakScalarClasses
public import SteklovLean.WeakSecondAE

@[expose] public section

/-!
# Canonical readings of a neighbourhood weak carrier

The chart-chain readings transported from an arbitrary neighbourhood atlas
are identified with the carrier's global covector and Levi--Civita Hessian.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings

open GenuineWeakW22 InvariantWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open WeakCotangentGluing InducedLeviChristoffelTransition
open RiemannianNeighborhoodCarrierTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (A : WeakW22Atlas (M := M) I) (n : ℕ) (c : M)

variable (u : WeakW22Raw I A)

/-- The original intrinsic covector on the target chart frame. -/
def first (i : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I c).symm z
  u.gradient p (chartFrameFib I c p (b i))

/-- The original intrinsic Hessian, with the actual target Levi--Civita
correction restored to the stored covariant Hessian. -/
def second (i j : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I c).symm z
  u.hessian p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) +
    u.gradient p (chartFrameFib I c p
      (RiemannianChartHessian.coefficients I c p (b i) (b j)))

private theorem source_readings_at {z : E}
    (hz : z ∈ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target) :
    (∀ i, gradientCoeffChartReading I u n i
      (((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z) =
      u.gradientCoeff n i ((extChartAt I c).symm z)) ∧
    (∀ i j, rawSecondChartReading I u n i j
      (((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z) =
      u.rawSecondCoeff n i j ((extChartAt I c).symm z)) := by
  constructor
  · intro i
    change u.gradientCoeff n i
      ((extChartAt I (A.centres n)).symm
        (extChartAt I (A.centres n) ((extChartAt I c).symm z))) = _
    rw [(extChartAt I (A.centres n)).left_inv hz.2]
  · intro i j
    change u.rawSecondCoeff n i j
      ((extChartAt I (A.centres n)).symm
        (extChartAt I (A.centres n) ((extChartAt I c).symm z))) = _
    rw [(extChartAt I (A.centres n)).left_inv hz.2]

private theorem cotangent_at {z : E}
    (hz : z ∈ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target)
    (hzint : z ∈ interior (range I))
    (hg : u.gradient ((extChartAt I c).symm z) =
      localCotangentField I b (A.centres n)
        (u.gradientCoeff n) ((extChartAt I c).symm z))
    (v : E) :
    basisCovector b (fun i ↦ firstReading I b A n c u i z) v =
      u.gradient ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) v) := by
  have hzInv : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (A.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (A.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz) hzint
  have hcoord : basisCovector b
      (fun i ↦ firstReading I b A n c u i z) =
      (basisCovector b (fun i ↦
        u.gradientCoeff n i
          ((extChartAt I c).symm z))).comp
        (extCoordChangeFirst (I := I) (A.centres n) c z) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    simp only [basisCovector_apply_basis, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, firstReading,
      (source_readings_at I A n c u hz).1]
  rw [hcoord, ContinuousLinearMap.comp_apply, hg, localCotangentField]
  have hframe : chartFrameFib I c ((extChartAt I c).symm z) v =
      chartFrameFib I (A.centres n) ((extChartAt I c).symm z)
        (extCoordChangeFirst (I := I) (A.centres n) c z v) :=
    chartConstantField_transition (A.centres n) c hzInv v
  rw [hframe, chartCovector_chartFrameFib I hz.2]

private theorem hessian_at {z : E}
    (hz : z ∈ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target)
    (hzint : z ∈ interior (range I))
    (hg : u.gradient ((extChartAt I c).symm z) =
      localCotangentField I b (A.centres n)
        (u.gradientCoeff n) ((extChartAt I c).symm z))
    (hh : u.hessian ((extChartAt I c).symm z) =
      ConnectionCompatibleWeakW22.localCorrectedHessian I b
        (RiemannianChartHessian.coefficients I) (A.centres n)
        (u.gradientCoeff n)
        (u.rawSecondCoeff n)
        ((extChartAt I c).symm z))
    (i j : Fin 2) :
    secondReading I b A n c u i j z =
      second I b A c u i j z := by
  have hzInv : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (A.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (A.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz) hzint
  let p := (extChartAt I c).symm z
  let g := fun i ↦ u.gradientCoeff n i p
  let h := fun i j ↦ u.rawSecondCoeff n i j p
  let g' := fun i ↦ firstReading I b A n c u i z
  let h' := fun i j ↦ secondReading I b A n c u i j z
  have ht :=
    RiemannianWeakCorrectedHessianTransition.corrected_basisBilinear_riemannian_transform
      (I := I) b c (A.centres n) hzInv hzint g g' h h'
      (fun i ↦ by simp only [g', firstReading,
        (source_readings_at I A n c u hz).1]; rfl)
      (fun i j ↦ by simp only [h', secondReading,
        (source_readings_at I A n c u hz).1,
        (source_readings_at I A n c u hz).2]; rfl)
  have hw :=
    RiemannianWeakCorrectedHessianTransition.chartCovariant2_eq_of_coordChange
      (I := I) (A.centres n) c hzInv
      (correctedChartHessian (basisCovector b g) (basisBilinear b h)
        (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
          (A.centres n) p))
      (correctedChartHessian (basisCovector b g') (basisBilinear b h')
        (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c p)) ht
  have hsource :
      GenuineWeakW22.chartCovariant2 I (A.centres n) p
        (correctedChartHessian (basisCovector b g) (basisBilinear b h)
          (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
            (A.centres n) p)) =
      ConnectionCompatibleWeakW22.localCorrectedHessian I b
        (RiemannianChartHessian.coefficients I) (A.centres n)
        (u.gradientCoeff n)
        (u.rawSecondCoeff n) p := by
    apply InvariantWeakLimitCarrier.covariant2_eq_of_chartFrame I b hz.2
    intro a d
    rw [RiemannianHessianCanonicalReadings.chartCovariant2_apply_chartFrame
      I (A.centres n) p hz.2]
    unfold ConnectionCompatibleWeakW22.localCorrectedHessian
    have hright := IntrinsicChartNorm.localCovariant2Field_frame_reading
      I b hz.2
      (ConnectionCompatibleWeakW22.correctedCoeff b
        (RiemannianChartHessian.coefficients I) (A.centres n)
        (u.gradientCoeff n)
        (u.rawSecondCoeff n)) a d
    rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I b (A.centres n) p hz.2,
      InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I b (A.centres n) p hz.2]
    rw [hright]
    simp only [correctedChartHessian_apply, basisBilinear_apply_basis,
      ConnectionCompatibleWeakW22.correctedCoeff, g, h,
      RiemannianChartHessian.coefficients]
    rfl
  rw [hsource] at hw
  have he := congrArg (fun Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ ↦
    Q (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) hw
  have hpc : p ∈ (extChartAt I c).source :=
    (extChartAt I c).map_target (ext_coord_change_target_subset c (A.centres n) hz)
  rw [RiemannianHessianCanonicalReadings.chartCovariant2_apply_chartFrame I c p hpc,
    correctedChartHessian_apply, basisBilinear_apply_basis] at he
  change h' i j - basisCovector b g'
      (RiemannianChartHessian.coefficients I c p (b i) (b j)) =
    ConnectionCompatibleWeakW22.localCorrectedHessian I b
      (RiemannianChartHessian.coefficients I) (A.centres n)
      (u.gradientCoeff n)
      (u.rawSecondCoeff n) p
      (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) at he
  rw [← hh] at he
  rw [cotangent_at I b A n c u hz hzint hg] at he
  exact sub_eq_iff_eq_add.mp he

/-- On one open transport domain, the chain readings agree almost everywhere
with the target-chart readings of the carrier's global covector and intrinsic
Levi--Civita Hessian. -/
theorem chain_eq_canonical_ae
    (hgr : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p)
    (hconn : ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) A u) :
    ∀ᵐ z ∂μ, z ∈ targetDomain I A n c →
      (∀ i, firstReading I b A n c u i z = first I b A c u i z) ∧
      (∀ i j, secondReading I b A n c u i j z = second I b A c u i j z) := by
  have hg0 : ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b, p ∈ A.patch n →
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p :=
    (ae_restrict_iff' (A.patch_measurable n)).mp (hgr n)
  have hh0 : ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b, p ∈ A.patch n →
      u.hessian p = ConnectionCompatibleWeakW22.localCorrectedHessian I b
        (RiemannianChartHessian.coefficients I) (A.centres n)
        (u.gradientCoeff n) (u.rawSecondCoeff n) p :=
    (ae_restrict_iff' (A.patch_measurable n)).mp (hconn n)
  have hg := BoundaryWeakScalarClasses.ae_chart_of_ae_riemannian I μ b c hg0
  have hh := BoundaryWeakScalarClasses.ae_chart_of_ae_riemannian I μ b c hh0
  filter_upwards [hg, hh] with z hgz hhz
  intro hz
  have hzT : z ∈ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target :=
    interior_subset hz.1.1
  have hzt : z ∈ (extChartAt I c).target :=
    ext_coord_change_target_subset c (A.centres n) hzT
  have hpA :=
    RiemannianNeighborhoodCarrierTransport.physical_mem_patch_of_mem_targetDomain
      I A n c hz
  have hg' := hgz hzt hpA
  have hh' := hhz hzt hpA
  constructor
  · intro i
    have hi := cotangent_at I b A n c u hzT hz.1.2 hg' (b i)
    simpa only [basisCovector_apply_basis, first] using hi
  · intro i j
    exact hessian_at I b A n c u hzT hz.1.2 hg' hh' i j

/-- The carrier scalar has the fixed canonical intrinsic weak readings on
the complete open target domain supplied by one source neighbourhood. -/
theorem weak_second_on_targetDomain
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    (hgr : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (A.patch n),
      u.gradient p = localCotangentField I b (A.centres n) (u.gradientCoeff n) p)
    (hconn : ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) A u)
    (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c u.fn)
      (first I b A c u i) (second I b A c u i j) (b i) (b j)
      (targetDomain I A n c) := by
  have heq := chain_eq_canonical_ae I μ b A n c u hgr hconn
  exact (RiemannianNeighborhoodCarrierTransport.weak_second_on_targetDomain
    I μ b A n c u hweak i j).congr_ae_on
      (.of_forall fun _ _ ↦ rfl)
      (heq.mono fun _ hz hU ↦ (hz hU).1 i)
      (heq.mono fun _ hz hU ↦ (hz hU).2 i j)


end SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings

section AxiomCheck

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings.chain_eq_canonical_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings.chain_eq_canonical_ae

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings.weak_second_on_targetDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierCanonicalReadings.weak_second_on_targetDomain

end AxiomCheck
