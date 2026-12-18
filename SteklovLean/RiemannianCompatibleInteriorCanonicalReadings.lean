module

public import SteklovLean.RiemannianCompatibleInteriorChartTransport
public import SteklovLean.RiemannianWeakCorrectedHessianTransition
public import SteklovLean.RiemannianHessianCanonicalReadings
public import SteklovLean.WeakSecondAE

@[expose] public section

/-!
# Canonical intrinsic covariant readings in an arbitrary interior chart

The chain readings of an intrinsic Riemannian-compatible weak `W²,²`
representative agree almost everywhere with its original covector and its
Levi--Civita Hessian read in the new chart.  No immersion and no target weak
derivative are assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCompatibleInteriorCanonicalReadings

open GenuineWeakW22 InvariantWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open WeakCotangentGluing InducedLeviChristoffelTransition
open RiemannianCompatibleInteriorChartTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (n : ℕ) (c : M)

variable (u : RiemannianCompatibleWeakW22.CompatibleWeakW22
  I μ b rho δ hE (C.fullAtlas I))

/-- The original intrinsic covector on the target chart frame. -/
def first (i : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I c).symm z
  (InvariantWeakW22T.raw I μ b u.1).gradient p (chartFrameFib I c p (b i))

/-- The original intrinsic Hessian, with the actual target Levi--Civita
correction restored to the stored covariant Hessian. -/
def second (i j : Fin 2) (z : E) : ℝ :=
  let p := (extChartAt I c).symm z
  let r := InvariantWeakW22T.raw I μ b u.1
  r.hessian p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) +
    r.gradient p (chartFrameFib I c p
      (RiemannianChartHessian.coefficients I c p (b i) (b j)))

private theorem source_readings_at {z : E}
    (hz : z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target) :
    (∀ i, gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z) =
      (InvariantWeakW22T.raw I μ b u.1).gradientCoeff n i ((extChartAt I c).symm z)) ∧
    (∀ i j, rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).symm z) =
      (InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n i j ((extChartAt I c).symm z)) := by
  constructor
  · intro i
    change (InvariantWeakW22T.raw I μ b u.1).gradientCoeff n i
      ((extChartAt I (C.centres n)).symm
        (extChartAt I (C.centres n) ((extChartAt I c).symm z))) = _
    rw [(extChartAt I (C.centres n)).left_inv hz.2]
  · intro i j
    change (InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n i j
      ((extChartAt I (C.centres n)).symm
        (extChartAt I (C.centres n) ((extChartAt I c).symm z))) = _
    rw [(extChartAt I (C.centres n)).left_inv hz.2]

private theorem cotangent_at {z : E}
    (hz : z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
    (hzint : z ∈ interior (range I))
    (hg : (InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm z) =
      localCotangentField I b (C.centres n)
        ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n) ((extChartAt I c).symm z))
    (v : E) :
    basisCovector b (fun i ↦ firstReading I μ b rho δ hE C n c u i z) v =
      (InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm z)
        (chartFrameFib I c ((extChartAt I c).symm z) v) := by
  have hzInv : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (C.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (C.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz) hzint
  have hcoord : basisCovector b
      (fun i ↦ firstReading I μ b rho δ hE C n c u i z) =
      (basisCovector b (fun i ↦
        (InvariantWeakW22T.raw I μ b u.1).gradientCoeff n i
          ((extChartAt I c).symm z))).comp
        (extCoordChangeFirst (I := I) (C.centres n) c z) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    simp only [basisCovector_apply_basis, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, firstReading,
      (source_readings_at I μ b rho δ hE C n c u hz).1]
  rw [hcoord, ContinuousLinearMap.comp_apply, hg, localCotangentField]
  have hframe : chartFrameFib I c ((extChartAt I c).symm z) v =
      chartFrameFib I (C.centres n) ((extChartAt I c).symm z)
        (extCoordChangeFirst (I := I) (C.centres n) c z v) :=
    chartConstantField_transition (C.centres n) c hzInv v
  rw [hframe, chartCovector_chartFrameFib I hz.2]

private theorem hessian_at {z : E}
    (hz : z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target)
    (hzint : z ∈ interior (range I))
    (hg : (InvariantWeakW22T.raw I μ b u.1).gradient ((extChartAt I c).symm z) =
      localCotangentField I b (C.centres n)
        ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n) ((extChartAt I c).symm z))
    (hh : (InvariantWeakW22T.raw I μ b u.1).hessian ((extChartAt I c).symm z) =
      ConnectionCompatibleWeakW22.localCorrectedHessian I b
        (RiemannianChartHessian.coefficients I) (C.centres n)
        ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n)
        ((InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n)
        ((extChartAt I c).symm z))
    (i j : Fin 2) :
    secondReading I μ b rho δ hE C n c u i j z =
      second I μ b rho δ hE C c u i j z := by
  have hzInv : z ∈ interior ((extChartAt I c).symm.trans
      (extChartAt I (C.centres n))).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range (C.centres n) c
      (by simpa only [ext_coord_change_source_eq_target] using hz) hzint
  let p := (extChartAt I c).symm z
  let g := fun i ↦ (InvariantWeakW22T.raw I μ b u.1).gradientCoeff n i p
  let h := fun i j ↦ (InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n i j p
  let g' := fun i ↦ firstReading I μ b rho δ hE C n c u i z
  let h' := fun i j ↦ secondReading I μ b rho δ hE C n c u i j z
  have ht :=
    RiemannianWeakCorrectedHessianTransition.corrected_basisBilinear_riemannian_transform
      (I := I) b c (C.centres n) hzInv hzint g g' h h'
      (fun i ↦ by simp only [g', firstReading,
        (source_readings_at I μ b rho δ hE C n c u hz).1]; rfl)
      (fun i j ↦ by simp only [h', secondReading,
        (source_readings_at I μ b rho δ hE C n c u hz).1,
        (source_readings_at I μ b rho δ hE C n c u hz).2]; rfl)
  have hw :=
    RiemannianWeakCorrectedHessianTransition.chartCovariant2_eq_of_coordChange
      (I := I) (C.centres n) c hzInv
      (correctedChartHessian (basisCovector b g) (basisBilinear b h)
        (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
          (C.centres n) p))
      (correctedChartHessian (basisCovector b g') (basisBilinear b h')
        (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c p)) ht
  have hsource :
      GenuineWeakW22.chartCovariant2 I (C.centres n) p
        (correctedChartHessian (basisCovector b g) (basisBilinear b h)
          (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
            (C.centres n) p)) =
      ConnectionCompatibleWeakW22.localCorrectedHessian I b
        (RiemannianChartHessian.coefficients I) (C.centres n)
        ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n)
        ((InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n) p := by
    apply InvariantWeakLimitCarrier.covariant2_eq_of_chartFrame I b hz.2
    intro a d
    rw [RiemannianHessianCanonicalReadings.chartCovariant2_apply_chartFrame
      I (C.centres n) p hz.2]
    unfold ConnectionCompatibleWeakW22.localCorrectedHessian
    have hright := IntrinsicChartNorm.localCovariant2Field_frame_reading
      I b hz.2
      (ConnectionCompatibleWeakW22.correctedCoeff b
        (RiemannianChartHessian.coefficients I) (C.centres n)
        ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n)
        ((InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n)) a d
    rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I b (C.centres n) p hz.2,
      InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I b (C.centres n) p hz.2]
    rw [hright]
    simp only [correctedChartHessian_apply, basisBilinear_apply_basis,
      ConnectionCompatibleWeakW22.correctedCoeff, g, h,
      RiemannianChartHessian.coefficients]
    rfl
  rw [hsource] at hw
  have he := congrArg (fun Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ ↦
    Q (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j))) hw
  have hpc : p ∈ (extChartAt I c).source :=
    (extChartAt I c).map_target (ext_coord_change_target_subset c (C.centres n) hz)
  rw [RiemannianHessianCanonicalReadings.chartCovariant2_apply_chartFrame I c p hpc,
    correctedChartHessian_apply, basisBilinear_apply_basis] at he
  change h' i j - basisCovector b g'
      (RiemannianChartHessian.coefficients I c p (b i) (b j)) =
    ConnectionCompatibleWeakW22.localCorrectedHessian I b
      (RiemannianChartHessian.coefficients I) (C.centres n)
      ((InvariantWeakW22T.raw I μ b u.1).gradientCoeff n)
      ((InvariantWeakW22T.raw I μ b u.1).rawSecondCoeff n) p
      (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)) at he
  rw [← hh] at he
  rw [cotangent_at I μ b rho δ hE C n c u hz hzint hg] at he
  exact sub_eq_iff_eq_add.mp he

/-- On a source/target interior overlap, the chain readings agree almost
everywhere with the canonical readings of the original intrinsic fields. -/
theorem chain_eq_canonical_ae (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p) :
    ∀ᵐ z ∂μ, z ∈ ((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
        interior (range I) →
      (∀ i, firstReading I μ b rho δ hE C n c u i z =
        first I μ b rho δ hE C c u i z) ∧
      (∀ i j, secondReading I μ b rho δ hE C n c u i j z =
        second I μ b rho δ hE C c u i j z) := by
  have hg := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I μ b c hrho hpos
    (2 * δ + 2) ((ae_restrict_iff' ((C.fullAtlas I).patch_measurable n)).mp
      ((InvariantWeakW22T.data I μ b u.1).gradient_chart_reading n))
  have hh := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted I μ b c hrho hpos
    (2 * δ + 4) ((ae_restrict_iff' ((C.fullAtlas I).patch_measurable n)).mp (u.2 n))
  filter_upwards [hg, hh] with z hgz hhz
  intro hz
  have hzt := ext_coord_change_target_subset c (C.centres n) hz.1
  have hg' := hgz hzt hz.1.2
  have hh' := hhz hzt hz.1.2
  constructor
  · intro i
    have hi := cotangent_at I μ b rho δ hE C n c u hz.1 hz.2 hg' (b i)
    simpa only [basisCovector_apply_basis, first] using hi
  · intro i j
    exact hessian_at I μ b rho δ hE C n c u hz.1 hz.2 hg' hh' i j

/-- The original scalar has the fixed canonical intrinsic weak derivatives on
every interior overlap with an arbitrary new chart. -/
theorem weak_second_on_overlap (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)
    (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I c (InvariantWeakW22T.raw I μ b u.1).fn)
      (first I μ b rho δ hE C c u i) (second I μ b rho δ hE C c u i j)
      (b i) (b j)
      (((extChartAt I (C.centres n)).symm.trans (extChartAt I c)).target ∩
        interior (range I)) := by
  have heq := chain_eq_canonical_ae I μ b rho δ hE C n c u hrho hpos
  exact (RiemannianCompatibleInteriorChartTransport.weak_second_on_overlap
    I μ b rho δ hE C n c u i j).congr_ae_on
      (.of_forall fun _ _ ↦ rfl)
      (heq.mono fun _ hz hU ↦ (hz hU).1 i)
      (heq.mono fun _ hz hU ↦ (hz hU).2 i j)

end SteklovLean.RiemannianCompatibleInteriorCanonicalReadings

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.first

/-- info: 'SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.second

/-- info: 'SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.chain_eq_canonical_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.chain_eq_canonical_ae

/-- info: 'SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.weak_second_on_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleInteriorCanonicalReadings.weak_second_on_overlap

end AxiomCheck
