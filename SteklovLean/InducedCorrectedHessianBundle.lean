module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InducedLeviChristoffelTransition
public import SteklovLean.WeakRepresentativeGluing

@[expose] public section

/-!
# Intrinsic fibre wrapping of the induced corrected Hessian

The corrected coordinate Hessian is pulled through the actual tangent-chart trivialization into
the intrinsic fibre `T_p M ->L T_p M ->L R`.  The actual Levi--Civita Christoffel transition and
the tangent-frame cocycle then prove that two smooth chart representatives agree pointwise on an
interior overlap.

This is the dependent bundle-valued pointwise layer needed before almost-everywhere gluing.  It
does not turn arbitrary weak coordinate representatives into classical derivatives and does not
perform measurable gluing.
-/

noncomputable section

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.InducedCorrectedHessianBundle

open CovariantHessianTransition
open ImmersionCoordinates ImmersionPullbackMetric
open InducedLeviChristoffelTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual induced Levi--Civita Christoffel coefficient is symmetric in its two tangent
inputs.  This is derived by subtracting the torsion identities for the induced connection and
the chart-flat connection. -/
theorem inducedLeviChristoffel_symm
    (F : C2Immersion (M := M) I) (x p : M) (hp : p ∈ (chartAt H x).source)
    (v w : E) :
    inducedLeviChristoffel F x p v w = inducedLeviChristoffel F x p w v := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let cov := ImmersionLeviCivita.inducedLeviConnection F
  let X := chartConstantField (I := I) x v
  let Y := chartConstantField (I := I) x w
  have hX := chartConstantField_mdifferentiableAt (I := I) x p v hp
  have hY := chartConstantField_mdifferentiableAt (I := I) x p w hp
  have ht : cov.torsion p (X p) (Y p) = 0 := by
    rw [ImmersionLeviCivita.inducedLeviConnection_torsion_eq_zero F]
    rfl
  rw [CovariantDerivative.torsion_apply cov hX hY] at ht
  have hflat := ChartConnection.flatOnTrivialization_torsion_eq_zero
    I x p X Y hX hY hp
  have hdiff :
      cov Y p (X p) - ChartConnection.flatOnTrivialization I x Y p (X p) =
        cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p) := by
    rw [← hflat] at ht
    calc
      cov Y p (X p) - ChartConnection.flatOnTrivialization I x Y p (X p) =
          (cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I x Y p (X p) -
              ChartConnection.flatOnTrivialization I x X p (Y p))) +
            (cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p)) := by
        abel
      _ = 0 + (cov X p (Y p) -
          ChartConnection.flatOnTrivialization I x X p (Y p)) := by
        rw [show cov Y p (X p) - cov X p (Y p) -
            (ChartConnection.flatOnTrivialization I x Y p (X p) -
              ChartConnection.flatOnTrivialization I x X p (Y p)) = 0 by
          simpa only [X, Y] using ht]
      _ = cov X p (Y p) - ChartConnection.flatOnTrivialization I x X p (Y p) :=
        zero_add _
  unfold inducedLeviChristoffel
  change chartChristoffel cov x p v w = chartChristoffel cov x p w v
  rw [chartChristoffel_apply, chartChristoffel_apply]
  have hsv : (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p v = X p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) v).symm
  have hsw : (trivializationAt E (TangentSpace I (M := M)) x).symmL ℝ p w = Y p := by
    exact (DFunLike.congr_fun (chartFrame_eq_symmL I hp) w).symm
  rw [hsv, hsw]
  unfold chartFlatDifference
  rw [IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp hY,
    IsCovariantDerivativeOn.difference_apply
      (cov.isCovariantDerivativeOn (s := (chartAt H x).source))
      (ChartConnection.flatOnTrivialization_isCovariantDerivativeOn I x) hp hX]
  exact congrArg
    ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p) hdiff

/-- Pull a model-space covariant two-tensor through the actual tangent-chart coordinates into
the intrinsic tangent fibre at `p`.  Unlike `inducedCorrectedHessianInChart`, this construction is
agnostic about how the coordinate representative was obtained, so it is also the pointwise
wrapper needed for weak local representatives. -/
def chartCovariantTwoTensor (F : C2Immersion (M := M) I)
    (x p : M) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let cx := (trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p
  B.bilinearComp cx cx

@[simp]
theorem chartCovariantTwoTensor_apply (F : C2Immersion (M := M) I)
    (x p : M) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (V W : TangentSpace I p) :
    chartCovariantTwoTensor (I := I) F x p B V W =
      B
        ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p V)
        ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p W) := by
  rfl

/-- A coordinate covariant two-tensor satisfying the genuine bilinear transition law has the
same intrinsic fibre reading in both charts. -/
theorem chartCovariantTwoTensor_eq_of_coordChange
    (F : C2Immersion (M := M) I) (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (B B' : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : B' = pullbackBilinear (extCoordChangeFirst (I := I) x x' y) B) :
    chartCovariantTwoTensor (I := I) F x' ((extChartAt I x').symm y) B' =
      chartCovariantTwoTensor (I := I) F x ((extChartAt I x').symm y) B := by
  let p := (extChartAt I x').symm y
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.ext
  intro V
  apply ContinuousLinearMap.ext
  intro W
  rw [chartCovariantTwoTensor_apply, chartCovariantTwoTensor_apply, hB]
  simp only [pullbackBilinear_apply]
  rw [extCoordChangeFirst_trivializationCoords (I := I) x x' hy V,
    extCoordChangeFirst_trivializationCoords (I := I) x x' hy W]

/-- Symmetry of a model representative is preserved by its intrinsic chart wrapping. -/
theorem chartCovariantTwoTensor_symm
    (F : C2Immersion (M := M) I) (x p : M) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v) (V W : TangentSpace I p) :
    chartCovariantTwoTensor (I := I) F x p B V W =
      chartCovariantTwoTensor (I := I) F x p B W V := by
  rw [chartCovariantTwoTensor_apply, chartCovariantTwoTensor_apply]
  exact hB _ _

section DependentAEGlue

variable {P : Type*} [MeasurableSpace P] {Fiber : P → Type*}

/-- First-patch selection for genuinely dependent bundle fibres.  The existing measurable gluer
has a fixed codomain; this is the fibre-correct selection operation needed for a tensor field. -/
def dependentFirstCoverGlue (U : ℕ → Set P) (f : ∀ (n : ℕ) (p : P), Fiber p)
    (hcover : ∀ p, ∃ n, p ∈ U n) : ∀ p, Fiber p :=
  fun p ↦ f (WeakRepresentativeGluing.firstCoverIndex U hcover p) p

/-- Dependent first-patch gluing agrees almost everywhere with every local fibre section.
This is the exact equality layer for intrinsic tensor fibres; measurability as a section of a
topological bundle is deliberately a separate obligation. -/
theorem dependentFirstCoverGlue_ae_eq_restrict (mu : Measure P) (U : ℕ → Set P)
    (f : ∀ (n : ℕ) (p : P), Fiber p) (hU : ∀ n, MeasurableSet (U n))
    (hcover : ∀ p, ∃ n, p ∈ U n)
    (hcompat : ∀ n m, ∀ᵐ p ∂mu.restrict (U n ∩ U m), f n p = f m p) (n : ℕ) :
    ∀ᵐ p ∂mu.restrict (U n), dependentFirstCoverGlue U f hcover p = f n p := by
  classical
  apply (ae_restrict_iff' (hU n)).2
  have hall : ∀ᵐ p ∂mu, ∀ m : ℕ, p ∈ U n ∩ U m → f m p = f n p := by
    apply ae_all_iff.2
    intro m
    have hm := hcompat m n
    have hm' : ∀ᵐ p ∂mu, p ∈ U m ∩ U n → f m p = f n p :=
      (ae_restrict_iff' ((hU m).inter (hU n))).1 hm
    filter_upwards [hm'] with p hp hpn
    exact hp ⟨hpn.2, hpn.1⟩
  filter_upwards [hall] with p hp hpn
  exact hp (WeakRepresentativeGluing.firstCoverIndex U hcover p)
    ⟨hpn, WeakRepresentativeGluing.firstCoverGlue_find_mem U hcover p⟩

end DependentAEGlue

/-- The smooth corrected Hessian read as an actual intrinsic bilinear form at `p`, using the
extended chart based at `x`. -/
def inducedCorrectedHessianInChart
    (F : C2Immersion (M := M) I) (u : M → ℝ) (x p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  chartCovariantTwoTensor F x p
    (correctedChartHessian
    (fderiv ℝ (ClosableManifold.chartRep I x u) (extChartAt I x p))
    (ChartLocalH2.chartSecondDerivative I x u (extChartAt I x p))
    (inducedLeviChristoffel F x p))

@[simp]
theorem inducedCorrectedHessianInChart_apply
    (F : C2Immersion (M := M) I) (u : M → ℝ) (x p : M)
    (V W : TangentSpace I p) :
    inducedCorrectedHessianInChart F u x p V W =
      correctedChartHessian
        (fderiv ℝ (ClosableManifold.chartRep I x u) (extChartAt I x p))
        (ChartLocalH2.chartSecondDerivative I x u (extChartAt I x p))
        (inducedLeviChristoffel F x p)
        ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p V)
        ((trivializationAt E (TangentSpace I (M := M)) x).continuousLinearMapAt ℝ p W) := by
  rw [inducedCorrectedHessianInChart, chartCovariantTwoTensor_apply]

/-- A smooth chart reading produces an intrinsic symmetric bilinear tangent tensor. -/
theorem inducedCorrectedHessianInChart_symm
    (F : C2Immersion (M := M) I) (u : M → ℝ) (x p : M)
    (hp : p ∈ (chartAt H x).source)
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u))
    (V W : TangentSpace I p) :
    inducedCorrectedHessianInChart F u x p V W =
      inducedCorrectedHessianInChart F u x p W V := by
  rw [inducedCorrectedHessianInChart_apply, inducedCorrectedHessianInChart_apply]
  rw [correctedChartHessian_apply, correctedChartHessian_apply]
  rw [ChartLocalH2.chartSecondDerivative_eq_swap_of_contDiff (I := I) x hchart]
  rw [inducedLeviChristoffel_symm (I := I) F x p hp]

/-- Two chart-wrapped corrected Hessians are the same intrinsic fibre bilinear form at an actual
interior overlap point.  No Christoffel transition law is supplied by the caller. -/
theorem inducedCorrectedHessianInChart_eq_of_mem_interior_overlap
    (F : C2Immersion (M := M) I) (u : M → ℝ) (x x' : M)
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u))
    (hchart' : ContDiff ℝ 2 (ClosableManifold.chartRep I x' u)) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (hyint : y ∈ interior (range I)) :
    inducedCorrectedHessianInChart F u x' ((extChartAt I x').symm y) =
      inducedCorrectedHessianInChart F u x ((extChartAt I x').symm y) := by
  let p := (extChartAt I x').symm y
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.ext
  intro V
  apply ContinuousLinearMap.ext
  intro W
  rw [inducedCorrectedHessianInChart_apply, inducedCorrectedHessianInChart_apply]
  have hH := correctedChartHessian_inducedLevi_ext_coord_change_of_mem_interior_source
    (I := I) F x x' hchart hchart' hy hyint
  have hVW := congrArg
    (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦
      B ((trivializationAt E (TangentSpace I (M := M)) x').continuousLinearMapAt ℝ p V)
        ((trivializationAt E (TangentSpace I (M := M)) x').continuousLinearMapAt ℝ p W)) hH
  simp only [pullbackBilinear_apply] at hVW
  have hV := extCoordChangeFirst_trivializationCoords (I := I) x x' hy V
  have hW := extCoordChangeFirst_trivializationCoords (I := I) x x' hy W
  have hyS := interior_subset hy
  have hycoord : extChartAt I x' p = y := by
    exact (extChartAt I x').right_inv (by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
      exact hyS.1)
  rw [hycoord]
  rw [hV, hW] at hVW
  simpa [p] using hVW

/-- Point-based form of chart independence.  Membership in both honest chart sources and
interiority of the `x'` coordinate are exactly the hypotheses needed to enter the smooth
extended-coordinate overlap theorem. -/
theorem inducedCorrectedHessianInChart_eq_of_mem_chart_sources
    (F : C2Immersion (M := M) I) (u : M → ℝ) (x x' p : M)
    (hchart : ContDiff ℝ 2 (ClosableManifold.chartRep I x u))
    (hchart' : ContDiff ℝ 2 (ClosableManifold.chartRep I x' u))
    (hp' : p ∈ (chartAt H x').source) (hp : p ∈ (chartAt H x).source)
    (hpint : extChartAt I x' p ∈ interior (range I)) :
    inducedCorrectedHessianInChart F u x' p =
      inducedCorrectedHessianInChart F u x p := by
  let y := extChartAt I x' p
  have hySource :
      y ∈ ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    mem_ext_coord_change_source (I := I) p hp' hp
  have hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x x' hySource hpint
  have hEq := inducedCorrectedHessianInChart_eq_of_mem_interior_overlap
    (I := I) F u x x' hchart hchart' hy hpint
  have hp'e : p ∈ (extChartAt I x').source := by
    rwa [extChartAt_source]
  have hyEq : (extChartAt I x').symm y = p := by
    dsimp only [y]
    exact (extChartAt I x').left_inv hp'e
  rw [hyEq] at hEq
  exact hEq

end SteklovLean.InducedCorrectedHessianBundle

section AxiomCheck

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.chartCovariantTwoTensor_eq_of_coordChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.chartCovariantTwoTensor_eq_of_coordChange

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.chartCovariantTwoTensor_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.chartCovariantTwoTensor_symm

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.dependentFirstCoverGlue_ae_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.dependentFirstCoverGlue_ae_eq_restrict

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_eq_of_mem_interior_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_eq_of_mem_interior_overlap

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_symm

/-- info: 'SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_eq_of_mem_chart_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.InducedCorrectedHessianBundle.inducedCorrectedHessianInChart_eq_of_mem_chart_sources

end AxiomCheck
