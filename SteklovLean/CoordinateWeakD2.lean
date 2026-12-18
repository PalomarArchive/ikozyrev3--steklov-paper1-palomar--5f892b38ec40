module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.WeakCorrectedHessianGluing
public import SteklovLean.ImmersionCoordinateHessian
public import SteklovLean.RegularEndCoordinateGlobalAssembly

@[expose] public section

/-!
# Semantic weak Hessians of ambient coordinates

This module identifies the invariant scalar Hessian of an ambient coordinate with the Gauss
tensor, constructs its corrected readings in every tangent chart, and glues those readings over
a countable cover.  The resulting `CoordinateWeakD2Package` records genuine weak second-reading
semantics, chartwise coefficient measurability, symmetry, and the weighted Hilbert--Schmidt slot.

The finite-end constructor derives the global weighted slot from the literal regular-end
estimates and compact-core assembly.  It does not assume the final tensor equality or
integrability.  The remaining input is the local weak derivative identity for the explicitly
defined raw coefficients; this is the precise adapter seam to `GenuineWeakW22`.
-/

open Bundle Manifold MeasureTheory
open scoped Manifold
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
namespace SteklovLean.CoordinateWeakD2
open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionCoordinateHessian ImmersionPointwiseSecondFundamentalForm
open MinimalCoordinateTrace
open WeakCorrectedHessianTransition WeakCorrectedHessianGluing
open InducedCorrectedHessianBundle CovariantHessianTransition
open WeakCotangentTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]

/-- The scalar intrinsic Levi--Civita Hessian of an ambient coordinate. -/
def coordinateIntrinsicHessian (F : C2Immersion (M := M) I) (i : Fin 3) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  (pullbackInner F p).comp
    (CovariantHessian.hessian I (inducedLeviConnection F) (F.immersionCoordinate i) p)

/-- Evaluation of the scalar Hessian is metric pairing with the vector Hessian. -/
@[simp] theorem coordinateIntrinsicHessian_apply
    (F : C2Immersion (M := M) I) (i : Fin 3) (p : M)
    (X Y : TangentSpace I p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    coordinateIntrinsicHessian F i p X Y =
      pullbackInner F p
        (CovariantHessian.hessian I (inducedLeviConnection F) (F.immersionCoordinate i) p X) Y := by
  simp [coordinateIntrinsicHessian, ContinuousLinearMap.comp_apply]

/-- The scalar coordinate Hessian is the corresponding ambient component of the genuine II. -/
theorem coordinateIntrinsicHessian_eq_gauss
    (F : C2Immersion (M := M) I) (i : Fin 3) (p : M)
    (X Y : TangentSpace I p) :
    coordinateIntrinsicHessian F i p X Y =
      inner ℝ (ambientStandardVector i)
        (pointwiseSecondFundamentalForm F p X Y : Ambient3) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  rw [coordinateIntrinsicHessian_apply]
  exact coordinateHessian_inner_eq_secondFundamentalForm F i p X Y

/-- Symmetry follows from the proved symmetry of the genuine pointwise second fundamental form. -/
theorem coordinateIntrinsicHessian_symm
    (F : C2Immersion (M := M) I) (i : Fin 3) (p : M)
    (X Y : TangentSpace I p) :
    coordinateIntrinsicHessian F i p X Y =
      coordinateIntrinsicHessian F i p Y X := by
  rw [coordinateIntrinsicHessian_eq_gauss, coordinateIntrinsicHessian_eq_gauss]
  rw [ImmersionSecondFundamentalFormSymmetry.pointwiseSecondFundamentalForm_symm]

/-- The invariant bilinear norm is exactly the existing intrinsic Hessian density. -/
theorem intrinsicHessianHilbertSchmidtNorm_coordinate_eq
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (i : Fin 3) (p : M) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
        (I := I) hE (coordinateIntrinsicHessian F i) p =
      SecondOrderPre.hessianHilbertSchmidtNorm I hE
        (inducedLeviConnection F) (F.immersionCoordinate i) p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [ImmersionCoordinateHessian.hessianHilbertSchmidtNorm_coordinate_eq F hE i p]
  unfold WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  rw [coordinateIntrinsicHessian_eq_gauss]

/-- A covector is reconstructed exactly from its readings on a basis. -/
theorem basisCovector_readings_eq (b : Module.Basis (Fin 2) ℝ E)
    (A : E →L[ℝ] ℝ) : basisCovector b (fun a ↦ A (b a)) = A := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro a
  simp

/-- A continuous bilinear form is reconstructed exactly from its basis coefficients. -/
theorem basisBilinear_readings_eq (b : Module.Basis (Fin 2) ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    basisBilinear b (fun a c ↦ B (b a) (b c)) = B := by
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro a
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro c
  simp

/-- Model-coordinate pullback of the genuine intrinsic coordinate Hessian. -/
def coordinateChartTensor
    (F : C2Immersion (M := M) I) (i : Fin 3) (centre p : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  (coordinateIntrinsicHessian F i p).bilinearComp
    (chartFrame I centre p) (chartFrame I centre p)

/-- Classical first chart differential of the ambient coordinate restriction. -/
def coordinateChartFirst (F : C2Immersion (M := M) I)
    (i : Fin 3) (centre p : M) : E →L[ℝ] ℝ :=
  fderiv ℝ (ClosableManifold.chartRep I centre (F.immersionCoordinate i))
    (extChartAt I centre p)

/-- The raw second coefficient whose Christoffel correction is the intrinsic Hessian reading. -/
def coordinateChartRawSecond (F : C2Immersion (M := M) I)
    (i : Fin 3) (centre p : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  coordinateChartTensor F i centre p +
    (ContinuousLinearMap.postcomp E (coordinateChartFirst F i centre p)).comp
      (InducedLeviChristoffelTransition.inducedLeviChristoffel F centre p)

/-- The Christoffel term cancels exactly, leaving the tensorial chart reading. -/
theorem coordinateChartRawSecond_corrected
    (F : C2Immersion (M := M) I) (i : Fin 3) (centre p : M) :
    correctedChartHessian (coordinateChartFirst F i centre p)
      (coordinateChartRawSecond F i centre p)
      (InducedLeviChristoffelTransition.inducedLeviChristoffel F centre p) =
        coordinateChartTensor F i centre p := by
  simp only [coordinateChartRawSecond, correctedChartHessian]
  abel

/-- Wrapping the model reading through the honest chart frame recovers the intrinsic tensor. -/
theorem chartCovariantTwoTensor_coordinateChartTensor
    (F : C2Immersion (M := M) I) (i : Fin 3) (centre p : M)
    (hp : p ∈ (extChartAt I centre).source) :
    chartCovariantTwoTensor F centre p (coordinateChartTensor F i centre p) =
      coordinateIntrinsicHessian F i p := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  have hpbase : p ∈ (trivializationAt E (TangentSpace I (M := M)) centre).baseSet := by
    simpa [extChartAt_source] using hp
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  rw [chartCovariantTwoTensor_apply]
  simp only [coordinateChartTensor]
  rw [chartFrame_eq_symmL I hpbase]
  change coordinateIntrinsicHessian F i p
    ((trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p
      ((trivializationAt E (TangentSpace I (M := M)) centre).continuousLinearMapAt ℝ p X))
    ((trivializationAt E (TangentSpace I (M := M)) centre).symmL ℝ p
      ((trivializationAt E (TangentSpace I (M := M)) centre).continuousLinearMapAt ℝ p Y)) = _
  rw [(trivializationAt E (TangentSpace I (M := M)) centre).symmL_continuousLinearMapAt hpbase X]
  rw [(trivializationAt E (TangentSpace I (M := M)) centre).symmL_continuousLinearMapAt hpbase Y]

/-- Basis coefficients of the classical first chart differential. -/
def coordinateWeakFirstCoefficient (F : C2Immersion (M := M) I)
    (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E) (centre : M) :
    Fin 2 → M → ℝ :=
  fun a p ↦ coordinateChartFirst F i centre p (b a)

/-- Basis coefficients of the canonical raw second chart differential. -/
def coordinateWeakSecondCoefficient (F : C2Immersion (M := M) I)
    (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E) (centre : M) :
    Fin 2 → Fin 2 → M → ℝ :=
  fun a c p ↦ coordinateChartRawSecond F i centre p (b a) (b c)

/-- The local corrected weak reading is exactly the genuine intrinsic coordinate Hessian. -/
theorem localCorrectedHessian_coordinate_eq
    (F : C2Immersion (M := M) I) (i : Fin 3)
    (b : Module.Basis (Fin 2) ℝ E) (centre p : M)
    (hp : p ∈ (extChartAt I centre).source) :
    localCorrectedHessian F b centre
      (coordinateWeakFirstCoefficient F i b centre)
      (coordinateWeakSecondCoefficient F i b centre) p =
        coordinateIntrinsicHessian F i p := by
  unfold localCorrectedHessian coordinateWeakFirstCoefficient
    coordinateWeakSecondCoefficient
  rw [basisCovector_readings_eq, basisBilinear_readings_eq]
  rw [coordinateChartRawSecond_corrected]
  exact chartCovariantTwoTensor_coordinateChartTensor F i centre p hp

/-- First-cover gluing of the canonical corrected readings over a countable honest chart cover. -/
noncomputable def coordinateChartwiseHessianField
    (F : C2Immersion (M := M) I) (nu : Measure M)
    (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M)
    (hU : ∀ n, MeasurableSet (U n))
    (hsource : ∀ n, U n ⊆ (extChartAt I (centres n)).source)
    (hcover : ∀ p, ∃ n, p ∈ U n) :
    ChartwiseAECovariantHessianField F nu b centres U := by
  let localF : ∀ (n : ℕ) (p : M),
      TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
    fun n p ↦ localCorrectedHessian F b (centres n)
      (coordinateWeakFirstCoefficient F i b (centres n))
      (coordinateWeakSecondCoefficient F i b (centres n)) p
  let glued := dependentFirstCoverGlue U localF hcover
  have hcompat : ∀ n m, ∀ᵐ p ∂nu.restrict (U n ∩ U m), localF n p = localF m p := by
    intro n m
    filter_upwards [ae_restrict_mem ((hU n).inter (hU m))] with p hp
    change localCorrectedHessian F b (centres n)
      (coordinateWeakFirstCoefficient F i b (centres n))
      (coordinateWeakSecondCoefficient F i b (centres n)) p =
      localCorrectedHessian F b (centres m)
        (coordinateWeakFirstCoefficient F i b (centres m))
        (coordinateWeakSecondCoefficient F i b (centres m)) p
    rw [localCorrectedHessian_coordinate_eq F i b (centres n) p (hsource n hp.1)]
    rw [localCorrectedHessian_coordinate_eq F i b (centres m) p (hsource m hp.2)]
  have hread : ∀ n, ∀ᵐ p ∂nu.restrict (U n), glued p = localF n p :=
    dependentFirstCoverGlue_ae_eq_restrict nu U localF hU hcover hcompat
  exact
    { field := glued
      firstCoeff := fun n ↦ coordinateWeakFirstCoefficient F i b (centres n)
      secondCoeff := fun n ↦ coordinateWeakSecondCoefficient F i b (centres n)
      chart_reading := hread }

/-- The first-cover glued field equals the genuine intrinsic Hessian at every point. -/
theorem coordinateChartwiseHessianField_field_eq
    (F : C2Immersion (M := M) I) (nu : Measure M)
    (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E)
    (centres : ℕ → M) (U : ℕ → Set M)
    (hU : ∀ n, MeasurableSet (U n))
    (hsource : ∀ n, U n ⊆ (extChartAt I (centres n)).source)
    (hcover : ∀ p, ∃ n, p ∈ U n) (p : M) :
    (coordinateChartwiseHessianField F nu i b centres U hU hsource hcover).field p =
      coordinateIntrinsicHessian F i p := by
  unfold coordinateChartwiseHessianField
  dsimp only
  unfold dependentFirstCoverGlue
  dsimp only
  rw [localCorrectedHessian_coordinate_eq F i b
    (centres (WeakRepresentativeGluing.firstCoverIndex U hcover p)) p]
  exact hsource _ (WeakRepresentativeGluing.firstCoverGlue_find_mem U hcover p)

/-- Semantic weak second-order package for one ambient coordinate. -/
structure CoordinateWeakD2Package
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (nu : Measure M)
    (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E)
    (hE : Module.finrank ℝ E = 2) (centres : ℕ → M)
    (V : ℕ → Set E) (U : ℕ → Set M) where
  glued : ChartwiseAECovariantHessianField F nu b centres U
  first_coeff_measurable : ∀ n a,
    AEStronglyMeasurable (glued.firstCoeff n a)
      (nu.restrict (U n))
  second_coeff_measurable : ∀ n a c,
    AEStronglyMeasurable (glued.secondCoeff n a c)
      (nu.restrict (U n))
  weak_reading : ∀ n a c,
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ glued.firstCoeff n a ((extChartAt I (centres n)).symm y))
      (fun y ↦ glued.secondCoeff n a c ((extChartAt I (centres n)).symm y))
      (b a) (b c) (V n)
  field_ae_eq_coordinateHessian : ∀ᵐ p ∂nu,
    glued.field p = coordinateIntrinsicHessian F i p
  field_ae_eq_gauss : ∀ᵐ p ∂nu, ∀ X Y,
    glued.field p X Y = inner ℝ (ambientStandardVector i)
      (pointwiseSecondFundamentalForm F p X Y : Ambient3)
  hessian_symmetric : ∀ p X Y, glued.field p X Y = glued.field p Y X
  weakNorm_memLp :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE glued.field) 2 nu
  actualNorm_memLp :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    MemLp (SecondOrderPre.hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (F.immersionCoordinate i)) 2 nu

/-- Assemble the semantic package from canonical weak readings and the actual invariant slot. -/
noncomputable def coordinateWeakD2PackageOfCanonicalCoefficients
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (nu : Measure M) (i : Fin 3) (b : Module.Basis (Fin 2) ℝ E)
    (hE : Module.finrank ℝ E = 2) (centres : ℕ → M)
    (V : ℕ → Set E) (U : ℕ → Set M)
    (hU : ∀ n, MeasurableSet (U n))
    (hsource : ∀ n, U n ⊆ (extChartAt I (centres n)).source)
    (hcover : ∀ p, ∃ n, p ∈ U n)
    (hfirstMeas : ∀ n a, AEStronglyMeasurable
      (coordinateWeakFirstCoefficient F i b (centres n) a) (nu.restrict (U n)))
    (hsecondMeas : ∀ n a c, AEStronglyMeasurable
      (coordinateWeakSecondCoefficient F i b (centres n) a c) (nu.restrict (U n)))
    (hweak : ∀ n a c, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ coordinateWeakFirstCoefficient F i b (centres n) a
        ((extChartAt I (centres n)).symm y))
      (fun y ↦ coordinateWeakSecondCoefficient F i b (centres n) a c
        ((extChartAt I (centres n)).symm y))
      (b a) (b c) (V n))
    (hactual :
      let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      MemLp (SecondOrderPre.hessianHilbertSchmidtNorm I hE
        (inducedLeviConnection F) (F.immersionCoordinate i)) 2 nu) :
    CoordinateWeakD2Package F mu nu i b hE centres V U := by
  let G := coordinateChartwiseHessianField F nu i b centres U hU hsource hcover
  have hfield (p : M) : G.field p = coordinateIntrinsicHessian F i p :=
    coordinateChartwiseHessianField_field_eq F nu i b centres U hU hsource hcover p
  have hgauss : ∀ᵐ p ∂nu, ∀ X Y, G.field p X Y =
      inner ℝ (ambientStandardVector i)
        (pointwiseSecondFundamentalForm F p X Y : Ambient3) := by
    filter_upwards [] with p
    intro X Y
    rw [hfield p]
    exact coordinateIntrinsicHessian_eq_gauss F i p X Y
  have hsymm : ∀ p X Y, G.field p X Y = G.field p Y X := by
    intro p X Y
    rw [hfield p]
    exact coordinateIntrinsicHessian_symm F i p X Y
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  have hnorm : intrinsicHessianHilbertSchmidtNorm (I := I) hE G.field =ᵐ[nu]
      SecondOrderPre.hessianHilbertSchmidtNorm I hE
        (inducedLeviConnection F) (F.immersionCoordinate i) := by
    filter_upwards [] with p
    unfold intrinsicHessianHilbertSchmidtNorm
    dsimp only
    rw [hfield p]
    exact intrinsicHessianHilbertSchmidtNorm_coordinate_eq F hE i p
  exact
    { glued := G
      first_coeff_measurable := hfirstMeas
      second_coeff_measurable := hsecondMeas
      weak_reading := hweak
      field_ae_eq_coordinateHessian := Filter.Eventually.of_forall hfield
      field_ae_eq_gauss := hgauss
      hessian_symmetric := hsymm
      weakNorm_memLp := (memLp_congr_ae hnorm).2 hactual
      actualNorm_memLp := hactual }

/-- Finite literal ends and the compact core imply the actual coordinate Hessian `L²` slot. -/
theorem immersionCoordinate_hessianHilbertSchmidtNorm_memLp_two_of_finiteLiteralGraphEnds
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    {kappa : Type*} [Fintype kappa]
    (D : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      kappa → RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum
        I mu b rho (inducedLeviConnection F) hE F)
    {K : Set M} (hK : IsCompact K)
    (hcover : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ∀ i : Fin 3, K ∪ ⋃ e : kappa, ((D e).transport i).endSet = Set.univ)
    (hdelta : delta ∈ Set.Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    MemLp (SecondOrderPre.hessianHilbertSchmidtNorm I hE
      (inducedLeviConnection F) (F.immersionCoordinate i)) 2
      (MS.mu2 I mu b rho delta) := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  obtain ⟨xcoT, hxcoT⟩ :=
    RegularEndCoordinateGlobalAssembly.exists_all_immersionCoordinates_strongW22T
      I mu b hrho hrhop (inducedLeviConnection F) hE
        (ImmersionLeviCivita.inducedLeviConnection_contMDiff_zero F)
        F D hK hcover hdelta
  have hslot := (SecondOrderPre.StrongW22T.data I mu b rho delta
    (inducedLeviConnection F) hE
    (ImmersionLeviCivita.inducedLeviConnection_contMDiff_zero F) (xcoT i)).data.memHessian
  rw [hxcoT i] at hslot
  exact (SecondOrderPre.memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I mu b rho delta hE (inducedLeviConnection F) (F.immersionCoordinate i)).mp hslot

/-- Paper-facing constructor: finite regular ends derive the final invariant weighted slot. -/
noncomputable def coordinateWeakD2PackageOfFiniteLiteralGraphEnds
    (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
    (rho : M → ℝ) (delta : ℝ) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2) (i : Fin 3)
    (centres : ℕ → M) (V : ℕ → Set E) (U : ℕ → Set M)
    (hU : ∀ n, MeasurableSet (U n))
    (hsource : ∀ n, U n ⊆ (extChartAt I (centres n)).source)
    (hchartCover : ∀ p, ∃ n, p ∈ U n)
    (hfirstMeas : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ∀ n a, AEStronglyMeasurable
        (coordinateWeakFirstCoefficient F i b (centres n) a)
        ((MS.mu2 I mu b rho delta).restrict (U n)))
    (hsecondMeas : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ∀ n a c, AEStronglyMeasurable
        (coordinateWeakSecondCoefficient F i b (centres n) a c)
        ((MS.mu2 I mu b rho delta).restrict (U n)))
    (hweak : ∀ n a c, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (centres n) (F.immersionCoordinate i))
      (fun y ↦ coordinateWeakFirstCoefficient F i b (centres n) a
        ((extChartAt I (centres n)).symm y))
      (fun y ↦ coordinateWeakSecondCoefficient F i b (centres n) a c
        ((extChartAt I (centres n)).symm y))
      (b a) (b c) (V n))
    {kappa : Type*} [Fintype kappa]
    (D : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      kappa → RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum
        I mu b rho (inducedLeviConnection F) hE F)
    {K : Set M} (hK : IsCompact K)
    (hendCover : let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
        ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      ∀ q : Fin 3, K ∪ ⋃ e : kappa, ((D e).transport q).endSet = Set.univ)
    (hdelta : delta ∈ Set.Ioo (-3 : ℝ) (-2 : ℝ)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    CoordinateWeakD2Package F mu (MS.mu2 I mu b rho delta) i b hE centres V U := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  exact coordinateWeakD2PackageOfCanonicalCoefficients F mu (MS.mu2 I mu b rho delta)
    i b hE centres V U hU hsource hchartCover hfirstMeas hsecondMeas hweak
    (immersionCoordinate_hessianHilbertSchmidtNorm_memLp_two_of_finiteLiteralGraphEnds
      (I := I) mu b rho delta hrho hrhop F hE D hK hendCover hdelta i)

end SteklovLean.CoordinateWeakD2

section AxiomCheck

/-- info: 'SteklovLean.CoordinateWeakD2.coordinateIntrinsicHessian_eq_gauss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.coordinateIntrinsicHessian_eq_gauss

/-- info: 'SteklovLean.CoordinateWeakD2.localCorrectedHessian_coordinate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.localCorrectedHessian_coordinate_eq

/-- info: 'SteklovLean.CoordinateWeakD2.coordinateChartwiseHessianField_field_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.coordinateChartwiseHessianField_field_eq

/-- info: 'SteklovLean.CoordinateWeakD2.coordinateWeakD2PackageOfCanonicalCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.coordinateWeakD2PackageOfCanonicalCoefficients

/-- info: 'SteklovLean.CoordinateWeakD2.immersionCoordinate_hessianHilbertSchmidtNorm_memLp_two_of_finiteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.immersionCoordinate_hessianHilbertSchmidtNorm_memLp_two_of_finiteLiteralGraphEnds

/-- info: 'SteklovLean.CoordinateWeakD2.coordinateWeakD2PackageOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CoordinateWeakD2.coordinateWeakD2PackageOfFiniteLiteralGraphEnds

end AxiomCheck
