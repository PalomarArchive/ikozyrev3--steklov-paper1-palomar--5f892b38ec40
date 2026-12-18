module

public import SteklovLean.FraserSargentFourierModes
public import SteklovLean.RiemannianSmoothLaplacian

@[expose] public section

/-! # Genuine conformal transfer between induced Fraser–Sargent metrics -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentConformalMetricTransfer
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts FraserSargentHarmonicCoordinates
open FraserSargentParametrization
open FinitePunctureConformalHarmonicity (metricAtOne)
open RiemannianCoordinateLaplacian ConformalSmoothHarmonicSpace
open HigherCodimensionStandardExteriorFBMS (standardBasis)

/-- The full actual smooth induced metric tensor in the standard tangent
coordinates, at every point including the original boundary. -/
theorem metric_inner_eq (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (q : HalfCylinder T) (v w : TangentSpace (𝓡∂ 2) q) :
    (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)).inner q v w =
      metricFactor k l s (q.1 : ℝ) * @inner ℝ Model2 inferInstance (show Model2 from v) (show Model2 from w) := by
  rw [metricAtOne_eq_pullback]
  exact FraserSargentImmersionBoundaryGeometry.pullbackInner_eq_metric k l s T hk hl hs q v w

/-- Intrinsic harmonicity transfers between any two of the constructed
conformal induced metrics on the same full half-cylinder. Boundary values
are included by continuity and density of the physical interior. -/
theorem harmonic_transfer (k l K L : ℕ) (s r T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hK : K ≠ 0) (hL : L ≠ 0)
    (hs : s ≠ 0) (hr : r ≠ 0) (f : HalfCylinder T → ℝ)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hH : ∀ q, intrinsicLaplacianOf (𝓡∂ 2)
      (metricAtOne (FraserSargentIntrinsicEnd.metric K L r T hK hL hr)) f q = 0) :
    ∀ q, intrinsicLaplacianOf (𝓡∂ 2)
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) f q = 0 := by
  let g := metricAtOne (FraserSargentIntrinsicEnd.metric K L r T hK hL hr)
  let gbar := metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)
  let phi : HalfCylinder T → ℝ := fun q =>
    metricFactor k l s (q.1 : ℝ) / metricFactor K L r (q.1 : ℝ)
  have ha (q : HalfCylinder T) : 0 < metricFactor K L r (q.1 : ℝ) :=
    metricFactor_pos K L r _ (Nat.cast_ne_zero.mpr hK) (Nat.cast_ne_zero.mpr hL) hr
  have hb (q : HalfCylinder T) : 0 < metricFactor k l s (q.1 : ℝ) :=
    metricFactor_pos k l s _ (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hl) hs
  have hphi : ∀ q, 0 < phi q := fun q => div_pos (hb q) (ha q)
  have hconf : ∀ q v w, gbar.inner q v w = phi q * g.inner q v w := by
    intro q v w
    rw [metric_inner_eq, metric_inner_eq]
    dsimp [phi]
    field_simp [(ha q).ne']
  have hi : EqOn (intrinsicLaplacianOf (𝓡∂ 2) gbar f) (fun _ => (0 : ℝ))
      ((𝓡∂ 2).interior (HalfCylinder T)) := by
    intro q hq
    rw [intrinsicLaplacianOf_conformal (𝓡∂ 2) g gbar phi hphi hconf standardBasis
      (hf.of_le (by simp)) hq, hH q, mul_zero]
  have hc : Continuous (intrinsicLaplacianOf (𝓡∂ 2) gbar f) := by
    unfold intrinsicLaplacianOf
    letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
      ⟨gbar.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
      ⟨gbar.inner, gbar.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
      ⟨gbar.inner, gbar.contMDiff, fun _ _ _ => rfl⟩
    exact CovariantHessian.laplacian_continuous (𝓡∂ 2) _
      (RiemannianLeviCivita.connection_contMDiff_zero (𝓡∂ 2))
      (ContGrad.contMDiff_grad_of_contMDiff_two (𝓡∂ 2) (hf.of_le (by simp)))
  letI : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨gbar.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨gbar.inner, gbar.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hd := BoundaryConstantNeighborhood.dense_interior
    (M := HalfCylinder T) (𝓡∂ 2) standardBasis.addHaar standardBasis
  intro q
  exact ((isClosed_eq hc continuous_const).closure_subset_iff.mpr hi) (hd q)

/-- Coordinates of every actual auxiliary minimal immersion are harmonic
for the original metric; no auxiliary harmonicity is a supplied input. -/
theorem auxiliary_coordinate_harmonic (k l n : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hn : n ≠ 0) (hs : s ≠ 0) (i : Fin 4) :
    ∀ q, intrinsicLaplacianOf (𝓡∂ 2)
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs))
      (coordinate n n 1 T i) q = 0 := by
  apply harmonic_transfer k l n n s 1 T hk hl hn hn hs one_ne_zero
  · rw [coordinate_eq_linearCoordinate n n 1 T hn hn one_ne_zero i]
    exact linearCoordinate_smooth n n 1 T hn hn one_ne_zero _
  · intro q
    rw [coordinate_eq_linearCoordinate n n 1 T hn hn one_ne_zero i]
    exact linearCoordinate_intrinsic_harmonic n n 1 T hn hn one_ne_zero _ q

end SteklovLean.FraserSargentConformalMetricTransfer

/-- info: 'SteklovLean.FraserSargentConformalMetricTransfer.metric_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentConformalMetricTransfer.metric_inner_eq

/-- info: 'SteklovLean.FraserSargentConformalMetricTransfer.harmonic_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentConformalMetricTransfer.harmonic_transfer

/-- info: 'SteklovLean.FraserSargentConformalMetricTransfer.auxiliary_coordinate_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentConformalMetricTransfer.auxiliary_coordinate_harmonic
