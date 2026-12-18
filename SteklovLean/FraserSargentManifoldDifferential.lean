module

public import SteklovLean.FraserSargentHalfCylinderCharts
public import SteklovLean.FraserSargentPunctureMetric
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

/-! # The actual manifold differential of the Fraser–Sargent position

The standard half-cylinder charts transport the ordinary derivative into
Mathlib's tangent-space derivative, including the boundary circle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.FraserSargentManifoldDifferential
open FraserSargentHalfCylinderCharts FraserSargentProperEmbedding FraserSargentParametrization

/-- The literal extended chart reading agrees with a smooth ordinary
extension on the whole range of the boundary model. -/
theorem writtenInExtChartAt_position (k l : ℕ) (s T : ℝ) (q : HalfCylinder T)
    (y : Model2) (hy : y ∈ Set.range (𝓡∂ 2)) :
    writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, Ambient) q (exteriorPosition k l s T) y =
      position (k : ℝ) (l : ℝ) s (T+y 0) (y 1) := by
  have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hy
  change exteriorPosition k l s T
    ((boundaryChart T (exists_boundaryChart T q).choose).symm ((𝓡∂ 2).symm y)) = _
  rw [exteriorPosition_boundaryChart_symm, hinv]

/-- The true manifold derivative is the derivative of the explicit smooth
reading, not a default zero derivative of an unchecked map. -/
theorem mfderiv_position_eq (k l : ℕ) (s T : ℝ) (q : HalfCylinder T) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (exteriorPosition k l s T) q =
      fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1))
        (extChartAt (𝓡∂ 2) q q) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨(exteriorPosition_continuous k l s T).continuousAt, ?_⟩
  have hpoint : extChartAt (𝓡∂ 2) q q ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) q q, rfl⟩
  exact ((positionReading_contDiff k l s T).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun y hy ↦ writtenInExtChartAt_position k l s T q y hy)
      (writtenInExtChartAt_position k l s T q _ hpoint)

/-- The actual ordinary derivative of the inverse-chart reading. -/
theorem fderiv_positionReading_apply (k l : ℕ) (s T : ℝ) (x v : Model2) :
    fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1)) x v =
      v 0 • timeVector (k : ℝ) (l : ℝ) s (T+x 0) (x 1) +
      v 1 • angleVector (k : ℝ) (l : ℝ) s (T+x 0) (x 1) := by
  let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hmap : HasFDerivAt (fun y : Model2 ↦ (T+y 0, y 1)) (p0.prod p1) x :=
    (p0.hasFDerivAt.const_add T).prodMk p1.hasFDerivAt
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ position (k : ℝ) (l : ℝ) s p.1 p.2)
      (T+x 0, x 1) := (position_contDiff (k : ℝ) (l : ℝ) s).contDiffAt.differentiableAt
        (by simp)
  have h := hf.hasFDerivAt.comp x hmap
  have heq : fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ position (k : ℝ) (l : ℝ) s p.1 p.2)
        (T+x 0, x 1)).comp (p0.prod p1) := h.fderiv
  rw [heq]
  exact FraserSargentPunctureMetric.fderiv_position_apply (k : ℝ) (l : ℝ) s
    (T+x 0, x 1) (v 0, v 1)

/-- Explicit tangent-space derivative at every point of the half-cylinder. -/
theorem mvfderiv_position_apply (k l : ℕ) (s T : ℝ) (q : HalfCylinder T)
    (v : Model2) :
    (mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q) v =
      v 0 • timeVector (k : ℝ) (l : ℝ) s (q.1 : ℝ) (extChartAt (𝓡∂ 2) q q 1) +
      v 1 • angleVector (k : ℝ) (l : ℝ) s (q.1 : ℝ) (extChartAt (𝓡∂ 2) q q 1) := by
  unfold mvfderiv
  rw [mfderiv_position_eq]
  change fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1))
    (extChartAt (𝓡∂ 2) q q) v = _
  rw [fderiv_positionReading_apply]
  have h0 : extChartAt (𝓡∂ 2) q q 0 = (q.1 : ℝ)-T := rfl
  rw [h0]
  simp only [add_sub_cancel]

/-- The full induced manifold Gram tensor of the actual position. -/
theorem inner_mvfderiv_position (k l : ℕ) (s T : ℝ) (q : HalfCylinder T)
    (v w : Model2) :
    inner ℝ ((mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q) v)
      ((mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q) w) =
      metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ) * (v 0*w 0 + v 1*w 1) := by
  rw [mvfderiv_position_apply, mvfderiv_position_apply]
  exact inner_tangentCombination (k : ℝ) (l : ℝ) s (q.1 : ℝ)
    (extChartAt (𝓡∂ 2) q q 1) (v 0, v 1) (w 0, w 1)

/-- Genuine tangent-space differential injection, including at the boundary.
No coprimality is needed for this local conclusion. -/
theorem mfderiv_position_injective (k l : ℕ) (s T : ℝ) (q : HalfCylinder T)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (exteriorPosition k l s T) q) := by
  intro v w hvw
  have hvw' : mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q v =
      mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q w :=
    congrArg (NormedSpace.fromTangentSpace (exteriorPosition k l s T q)) hvw
  change (mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q) (v : Model2) =
      (mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q) (w : Model2) at hvw'
  have hv := mvfderiv_position_apply k l s T q (show Model2 from v)
  have hw := mvfderiv_position_apply k l s T q (show Model2 from w)
  have hsum := hv.symm.trans (hvw'.trans hw)
  have h : ((show Model2 from v) 0, (show Model2 from v) 1) =
      ((show Model2 from w) 0, (show Model2 from w) 1) := tangentCombination_injective (k : ℝ) (l : ℝ) s (q.1 : ℝ)
    (extChartAt (𝓡∂ 2) q q 1) (by exact_mod_cast hk) (by exact_mod_cast hl) hs hsum
  change (v : Model2) = (w : Model2)
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- In the standard Euclidean tangent coordinates the full induced metric
is the conformal factor times the standard inner product. -/
theorem inner_mvfderiv_position_eq_metric (k l : ℕ) (s T : ℝ) (q : HalfCylinder T)
    (v w : Model2) :
    inner ℝ (mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q v)
      (mvfderiv (𝓡∂ 2) (exteriorPosition k l s T) q w) =
      metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ) * inner ℝ v w := by
  rw [inner_mvfderiv_position, PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

end SteklovLean.FraserSargentManifoldDifferential

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.writtenInExtChartAt_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.writtenInExtChartAt_position

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.mfderiv_position_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.mfderiv_position_eq

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.fderiv_positionReading_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.fderiv_positionReading_apply

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.mvfderiv_position_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.mvfderiv_position_apply

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.inner_mvfderiv_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.inner_mvfderiv_position

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.mfderiv_position_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.mfderiv_position_injective

/-- info: 'SteklovLean.FraserSargentManifoldDifferential.inner_mvfderiv_position_eq_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentManifoldDifferential.inner_mvfderiv_position_eq_metric
