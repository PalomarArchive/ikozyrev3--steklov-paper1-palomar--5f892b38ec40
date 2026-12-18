module

public import SteklovLean.FullChartH32PoissonApproximation
public import SteklovLean.FullChartCompactPush
public import SteklovLean.FullChartBoundaryTransition
public import SteklovLean.HalfSpaceSmoothGreenWitness
public import SteklovLean.SmoothCompactInducedHessianFields
public import SteklovLean.BoundaryInverseParameter
public import SteklovLean.FinitePoissonClassicalJet

@[expose] public section

/-!
# Pushing the finite local Poisson fields through genuine boundary charts

The finite Poisson scalar is written in the centered Euclidean coordinates of
one physical boundary patch, multiplied by that patch's ambient cutoff, and
pushed through the full half-space chart.  The result is a globally defined
smooth compactly supported scalar on the original manifold.  On the patch
core its boundary reading is exactly the uncut finite Poisson boundary value.
-/

noncomputable section

open Manifold Set Function Filter
open scoped Manifold Topology ContDiff BigOperators

namespace SteklovLean.FullChartH32PoissonChartPush

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryParameter
open FullChartBoundaryTransition FullChartAffineWeakJet HalfSpaceW22SeamClosure
open FullChartH32PoissonApproximation FullChartCompactPush
open HalfSpaceSmoothGreenWitness
open AffineHaarWeakTransport FiniteCircleSobolevSynthesis
open BoundaryInverseParameter
open FinitePoissonClassicalJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

/-- The centered pair coordinates used by the product-collar Poisson formula. -/
def centeredPair (i : Fin r) (y : E) : ℝ × ℝ :=
  cle (affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) y)

theorem centeredPair_contDiff (i : Fin r) :
    ContDiff ℝ ∞ (centeredPair e C P i) := by
  exact cle.contDiff.comp ((coordinateFrame e).contDiff.add contDiff_const)

/-- Physical centered coordinates with the tangential line parameter converted to the circle
angle used by the prescribed localization scale. -/
def scaledCenteredPair (scale : ℝ) (i : Fin r) (y : E) : ℝ × ℝ :=
  let x := centeredPair e C P i y
  (x.1, x.2 / scale + Real.pi)

theorem scaledCenteredPair_contDiff (scale : ℝ) (i : Fin r) :
    ContDiff ℝ ∞ (scaledCenteredPair e C P scale i) := by
  have h := centeredPair_contDiff e C P i
  exact h.fst.prodMk ((h.snd.div_const scale).add contDiff_const)

/-- Ambient cutoff Poisson scalar belonging to one physical boundary patch. -/
def ambientLocalPoisson {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) (y : E) : ℝ :=
  (P i).cutoff y * localFinitePoissonField ha g N i (centeredPair e C P i y)

/-- Scale-correct ambient cutoff Poisson scalar.  Its tangential variable is the genuine circle
angle corresponding to the physical line coordinate. -/
def ambientScaledLocalPoisson {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (y : E) : ℝ :=
  (P i).cutoff y * localFinitePoissonField ha g N i (scaledCenteredPair e C P scale i y)

/-- In centered physical coordinates the actual ambient chart scalar is literally the patch
cutoff times the scale-correct finite Poisson scalar whose ordered jet is controlled. -/
theorem ambientScaledLocalPoisson_eq_cutoff_mul_scaledFinitePoisson
    {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) (y : E) :
    ambientScaledLocalPoisson e C P ha scale g N i y =
      (P i).cutoff y * scaledFinitePoisson ha scale g N i
        (cle.symm (centeredPair e C P i y)) := by
  simp [ambientScaledLocalPoisson, scaledFinitePoisson, scaledCenteredPair,
    cle_symm_apply_zero, cle_symm_apply_one]

theorem ambientScaledLocalPoisson_contDiff {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiff ℝ 2 (ambientScaledLocalPoisson e C P ha scale g N i) := by
  exact ((P i).smooth_cutoff.of_le (by norm_num)).mul
    (((localFinitePoissonField_contDiff ha g N i).of_le (by norm_num)).comp
      ((scaledCenteredPair_contDiff e C P scale i).of_le (by norm_num)))

/-- The finite Fourier formula and both geometric coordinate factors are in fact smooth. -/
theorem ambientScaledLocalPoisson_smooth {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiff ℝ ∞ (ambientScaledLocalPoisson e C P ha scale g N i) := by
  exact (P i).smooth_cutoff.mul
    ((localFinitePoissonField_contDiff ha g N i).comp
      (scaledCenteredPair_contDiff e C P scale i))

theorem ambientScaledLocalPoisson_support (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    tsupport (ambientScaledLocalPoisson e C P ha scale g N i) ∩
        Set.range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ (P i).buffer :=
  (inter_subset_inter_left _ tsupport_mul_subset_left).trans (P i).support_range

theorem ambientLocalPoisson_contDiff {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiff ℝ 2 (ambientLocalPoisson e C P ha g N i) := by
  exact ((P i).smooth_cutoff.of_le (by norm_num)).mul
    (((localFinitePoissonField_contDiff ha g N i).of_le (by norm_num)).comp
      ((centeredPair_contDiff e C P i).of_le (by norm_num)))

theorem ambientLocalPoisson_support (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) :
    tsupport (ambientLocalPoisson e C P ha g N i) ∩
        Set.range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ (P i).buffer :=
  (inter_subset_inter_left _ tsupport_mul_subset_left).trans (P i).support_range

/-- A genuine global compact C² scalar obtained from one finite Poisson field. -/
def surfaceLocalPoisson {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) : M → ℝ :=
  ChartPush.chartPush ((𝓡∂ 2).transContinuousLinearEquiv e)
    (C.centres (P i).chartIndex) (ambientLocalPoisson e C P ha g N i)

/-- The scale-correct genuine global compact C2 scalar for one local datum. -/
def surfaceScaledLocalPoisson {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) : M → ℝ :=
  ChartPush.chartPush ((𝓡∂ 2).transContinuousLinearEquiv e)
    (C.centres (P i).chartIndex) (ambientScaledLocalPoisson e C P ha scale g N i)

theorem surfaceScaledLocalPoisson_contMDiff {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
      (surfaceScaledLocalPoisson e C P ha scale g N i) :=
  smooth_push _ _ (P i).compact_buffer (P i).buffer_subset_target
    (ambientScaledLocalPoisson_support e C P ha scale g N i)
    (ambientScaledLocalPoisson_contDiff e C P ha scale g N i)

/-- The scale-correct global chart push retains the full smoothness of the finite Fourier field. -/
theorem surfaceScaledLocalPoisson_smooth {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
      (surfaceScaledLocalPoisson e C P ha scale g N i) :=
  smooth_push _ _ (P i).compact_buffer (P i).buffer_subset_target
    (ambientScaledLocalPoisson_support e C P ha scale g N i)
    (ambientScaledLocalPoisson_smooth e C P ha scale g N i)

theorem surfaceScaledLocalPoisson_compactSupport {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    HasCompactSupport (surfaceScaledLocalPoisson e C P ha scale g N i) :=
  compact_push _ _ (P i).compact_buffer (P i).buffer_subset_target
    (ambientScaledLocalPoisson_support e C P ha scale g N i)

theorem surfaceLocalPoisson_contMDiff {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
      (surfaceLocalPoisson e C P ha g N i) :=
  smooth_push _ _ (P i).compact_buffer (P i).buffer_subset_target
    (ambientLocalPoisson_support e C P ha g N i)
    (ambientLocalPoisson_contDiff e C P ha g N i)

theorem surfaceLocalPoisson_compactSupport {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    HasCompactSupport (surfaceLocalPoisson e C P ha g N i) :=
  compact_push _ _ (P i).compact_buffer (P i).buffer_subset_target
    (ambientLocalPoisson_support e C P ha g N i)

/-- The global finite sum of all pushed local Poisson scalars. -/
def surfacePoissonSum {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) : M → ℝ :=
  ∑ i, surfaceLocalPoisson e C P ha g N i

theorem surfacePoissonSum_contMDiff {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) :
    ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2
      (surfacePoissonSum e C P ha g N) := by
  classical
  unfold surfacePoissonSum
  have h := ContMDiff.sum (t := Finset.univ)
    (fun i _ ↦ surfaceLocalPoisson_contMDiff e C P ha g N i)
  have heq : (∑ i, surfaceLocalPoisson e C P ha g N i) =
      fun x ↦ ∑ i, surfaceLocalPoisson e C P ha g N i x := by
    funext x
    exact Finset.sum_apply x Finset.univ _
  rw [heq]
  exact h

theorem surfacePoissonSum_compactSupport {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) :
    HasCompactSupport (surfacePoissonSum e C P ha g N) := by
  classical
  unfold surfacePoissonSum
  exact HasCompactSupport.finset_sum (s := Finset.univ)
    (fun i _ ↦ surfaceLocalPoisson_compactSupport e C P ha g N i)

/-- On the physical patch core, the chart push has exactly the finite Poisson
boundary value at the genuine tangential boundary coordinate. -/
theorem surfaceLocalPoisson_on_core {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) {p : M}
    (hp : p ∈ (P i).core)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    surfaceLocalPoisson e C P ha g N i p =
      localFinitePoissonBoundaryField ha g N i
        (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p :
          AddCircle (2 * Real.pi)) := by
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let c := C.centres (P i).chartIndex
  let t := boundaryCoordinate e (P i).modelPoint c p
  have hs : p ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (P i).core_subset_source hp
  have hcoord : extChartAt I c p = linePoint e (P i).modelPoint t := by
    exact (linePoint_tangential_coordinate e (P i).modelPoint _
      (P i).modelPoint_mem_frontier
      (coordinates_mem_model_boundary e c hs hb)).symm
  rw [show surfaceLocalPoisson e C P ha g N i p =
      ambientLocalPoisson e C P ha g N i (extChartAt I c p) by
        exact ChartPush.chartPush_eq_of_mem I c _ hs]
  rw [hcoord]
  have hcut : (P i).cutoff (linePoint e (P i).modelPoint t) = 1 := by
    rw [← hcoord]
    exact ((P i).cutoff_one_on_core p hp).self_of_nhds
  rw [ambientLocalPoisson, hcut, one_mul]
  rw [show centeredPair e C P i (linePoint e (P i).modelPoint t) = (0, t) by
    unfold centeredPair
    rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]
    rfl]
  simpa only [t, c] using localFinitePoissonField_boundary_reading ha g N i t

/-- On the physical core, the corrected chart push reads the finite Poisson boundary field at the
circle angle belonging to the localization scale. -/
theorem surfaceScaledLocalPoisson_on_core {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) {p : M}
    (hp : p ∈ (P i).core)
    (hb : ((𝓡∂ 2).transContinuousLinearEquiv e).IsBoundaryPoint p) :
    surfaceScaledLocalPoisson e C P ha scale g N i p =
      localFinitePoissonBoundaryField ha g N i
        (angleParameter scale
          (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p)) := by
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let c := C.centres (P i).chartIndex
  let t := boundaryCoordinate e (P i).modelPoint c p
  have hs : p ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (P i).core_subset_source hp
  have hcoord : extChartAt I c p = linePoint e (P i).modelPoint t := by
    exact (linePoint_tangential_coordinate e (P i).modelPoint _
      (P i).modelPoint_mem_frontier
      (coordinates_mem_model_boundary e c hs hb)).symm
  rw [show surfaceScaledLocalPoisson e C P ha scale g N i p =
      ambientScaledLocalPoisson e C P ha scale g N i (extChartAt I c p) by
        exact ChartPush.chartPush_eq_of_mem I c _ hs]
  rw [hcoord]
  have hcut : (P i).cutoff (linePoint e (P i).modelPoint t) = 1 := by
    rw [← hcoord]
    exact ((P i).cutoff_one_on_core p hp).self_of_nhds
  rw [ambientScaledLocalPoisson, hcut, one_mul]
  rw [show scaledCenteredPair e C P scale i (linePoint e (P i).modelPoint t) =
      (0, t / scale + Real.pi) by
    unfold scaledCenteredPair
    rw [show centeredPair e C P i (linePoint e (P i).modelPoint t) = (0, t) by
      unfold centeredPair
      rw [linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply]
      rfl]]
  simpa only [angleParameter, t, c] using
    localFinitePoissonField_boundary_reading ha g N i (t / scale + Real.pi)

/-- In the actual circle parametrization used by the physical localization, the corrected chart
push has exactly the prescribed finite Poisson boundary field. -/
theorem surfaceScaledLocalPoisson_parameter {a : ℝ} (ha : 0 < a) {scale : ℝ}
    (hscale : 0 < scale) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (θ : AddCircle (2 * Real.pi))
    (ht : BoundaryLinePeriodization.parameter scale θ ∈
      parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex))
    (hp : physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
      (BoundaryLinePeriodization.parameter scale θ) ∈ (P i).core) :
    surfaceScaledLocalPoisson e C P ha scale g N i
        (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
          (BoundaryLinePeriodization.parameter scale θ)) =
      localFinitePoissonBoundaryField ha g N i θ := by
  rw [surfaceScaledLocalPoisson_on_core e C P ha scale g N i hp
    (physicalPoint_isBoundaryPoint e (P i).modelPoint (C.centres (P i).chartIndex)
      (P i).modelPoint_mem_frontier ht)]
  rw [boundaryCoordinate_physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) ht,
    angleParameter_parameter hscale]

section WeakCarrier

variable [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (mu : MeasureTheory.Measure E) [mu.IsAddHaarMeasure]
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (F : ImmersionCoordinates.C2Immersion (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (A : GenuineWeakW22.WeakW22Atlas (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The pushed finite Poisson sum is already an element of the genuine
Levi-compatible weak `W²,²` carrier, with its actual induced Hessian. -/
def weakSurfacePoisson {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) :=
  SmoothCompactInducedHessianFields.ofSmoothCompact
    ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) mu rho delta hE hrho hpos
    F A (surfacePoissonSum e C P ha g N)
      (surfacePoissonSum_contMDiff e C P ha g N)
      (surfacePoissonSum_compactSupport e C P ha g N)

end WeakCarrier

end SteklovLean.FullChartH32PoissonChartPush

section AxiomCheck

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.ambientScaledLocalPoisson_eq_cutoff_mul_scaledFinitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.ambientScaledLocalPoisson_eq_cutoff_mul_scaledFinitePoisson

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_smooth

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_contMDiff

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_compactSupport

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceScaledLocalPoisson_parameter

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_contMDiff

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_compactSupport

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_on_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfaceLocalPoisson_on_core

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfacePoissonSum_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfacePoissonSum_contMDiff

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.surfacePoissonSum_compactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.surfacePoissonSum_compactSupport

/-- info: 'SteklovLean.FullChartH32PoissonChartPush.weakSurfacePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartH32PoissonChartPush.weakSurfacePoisson

end AxiomCheck
