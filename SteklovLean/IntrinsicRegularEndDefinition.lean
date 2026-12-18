module

public import SteklovLean.IntrinsicRegularEnd
public import SteklovLean.FinitePunctureConformalMetricOverlap
public import SteklovLean.PolarTailDerivatives

@[expose] public section

/-!
# Intrinsic regular ends

This file gives a literal geometric encoding of Definition 9.1 in the pinned
conformal version of Paper 1.  An end chart is an actual smooth
`OpenPartialHomeomorph` from a subset of the Riemannian surface onto a punctured
disk.  Its missing centre is required to lie at infinity.  The physical metric
is conformal in that chart, and the induced cylindrical conformal factor has
the stated multiplicity asymptotic with uniform exponential bounds after every
mixed `(t, theta)` derivative.

The older `IntrinsicRegularEnd` module contains scalar consequences of a
supplied factor.  The structure below supplies the geometric object that was
deliberately absent there.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology

namespace SteklovLean.IntrinsicRegularEndDefinition

open HuberOssermanBridge PolarTailDerivatives

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

/-- The open real cylinder tail used by the lifted `(t, theta)` coordinate. -/
def cylinderTail (t₀ : ℝ) : Set (ℝ × ℝ) := {x | t₀ < x.1}

/-- The missing centre of one puncture chart lies at infinity: every physical
point has a neighbourhood staying a positive puncture-radius away from zero.
This is the one-end specialization of
`FinitePunctureHausdorff.PuncturesLieAtInfinity`. -/
def PunctureLiesAtInfinity {M : Type*} [TopologicalSpace M]
    (p : OpenPartialHomeomorph M ℂ) (R : ℝ) : Prop :=
  ∀ q, ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧
      ∀ q' ∈ U, q' ∈ p.source → δ ≤ ‖p q'‖

/-- A scalar error is `O(exp (-epsilon t))` after every mixed cylindrical
derivative.  The constants may depend on the two derivative orders, while the
decay rate is the single rate in the article.  Smoothness is stated separately
so that the default value of `iteratedDeriv` at a nonsmooth point cannot make
the estimates vacuous. -/
structure DerivativeControlledExponentialDecay
    (t₀ ε : ℝ) (error : ℝ → ℝ → ℝ) : Prop where
  rate_pos : 0 < ε
  smooth : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ error x.1 x.2) (cylinderTail t₀)
  bound : ∀ k l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, t₀ < t → ∀ θ : ℝ,
      |mixedPartial error k l t θ| ≤ C * Real.exp (-ε * t)

/-- The conformal factor on the cylinder obtained from a puncture-coordinate
factor `mu`: since `zeta = exp (-(t+i theta))`, the Euclidean factor contributes
`|d zeta|^2 = exp (-2t) (dt^2+dtheta^2)`. -/
def cylinderMetricFactor (μ : ℂ → ℝ) (t θ : ℝ) : ℝ :=
  μ (cylinderPunctureCoord t θ) * Real.exp (-2 * t)

/-- The lifted cylinder parametrization associated to a puncture chart. -/
def cylinderParam {M : Type*} [TopologicalSpace M]
    (p : OpenPartialHomeomorph M ℂ) (w : ℂ) : M :=
  p.symm (punctureExp w)

/-- Full geometric data asserting that `E` is an intrinsic regular end in the
sense of Definition 9.1 of the conformal paper.

The punctured-disk chart is a genuine smooth coordinate on `E`; `atInfinity`
prevents its missing centre from being a finite point of the original surface.
The field `metric_conformal` is the tensor identity `g = mu |d zeta|^2`.
Consequently `cylinderMetricFactor mu` is exactly the coefficient of
`dt^2+dtheta^2`.  The last two fields state the multiplicity asymptotic and its
preservation under every mixed derivative. -/
structure Data {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (E : Set M) where
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  t₀ : ℝ
  chart : OpenPartialHomeomorph M ℂ
  chart_source : chart.source = E
  chart_target : chart.target = ball (0 : ℂ) (Real.exp (-t₀)) \ {0}
  chart_smooth : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
    chart chart.source
  chart_symm_smooth : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
    chart.symm chart.target
  atInfinity : PunctureLiesAtInfinity chart (Real.exp (-t₀))
  punctureFactor : ℂ → ℝ
  punctureFactor_pos : ∀ z ∈ chart.target, 0 < punctureFactor z
  punctureFactor_smooth : ContDiffOn ℝ ∞ punctureFactor chart.target
  metric_conformal : ∀ q, q ∈ E → ∀ v w : TangentSpace (𝓡∂ 2) q,
    g.inner q v w = punctureFactor (chart q) *
      inner ℝ (mvfderiv (𝓡∂ 2) chart q v)
        (mvfderiv (𝓡∂ 2) chart q w)
  leadingConstant : ℝ
  leadingConstant_pos : 0 < leadingConstant
  decayRate : ℝ
  relativeError : ℝ → ℝ → ℝ
  factor_asymptotic : ∀ t, t₀ < t → ∀ θ,
    cylinderMetricFactor punctureFactor t θ =
      leadingConstant * Real.exp (2 * (multiplicity : ℝ) * t) *
        (1 + relativeError t θ)
  relativeError_decay :
    DerivativeControlledExponentialDecay t₀ decayRate relativeError

/-- The proposition corresponding literally to “`E` is an intrinsic regular
end of multiplicity `m`”. -/
def IsIntrinsicRegularEndOfMultiplicity {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (E : Set M) (m : ℕ) : Prop :=
  ∃ D : Data g E, D.multiplicity = m

namespace Data

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q)}
  {E : Set M} (D : Data g E)

/-- The puncture chart has a positive radius. -/
theorem radius_pos : 0 < Real.exp (-D.t₀) := Real.exp_pos _

/-- Every point of the lifted cylinder tail maps into the punctured-disk
target. -/
theorem punctureExp_mem_chart_target {w : ℂ} (hw : D.t₀ < w.re) :
    punctureExp w ∈ D.chart.target := by
  rw [D.chart_target]
  constructor
  · rw [mem_ball, dist_zero_right, HuberOssermanHarmonic.norm_punctureExp]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hw)
  · simpa only [mem_singleton_iff] using HuberOssermanHarmonic.punctureExp_ne_zero w

/-- The lifted cylinder parametrization lands in the actual physical end. -/
theorem cylinderParam_mem_end {w : ℂ} (hw : D.t₀ < w.re) :
    cylinderParam D.chart w ∈ E := by
  simpa only [D.chart_source, cylinderParam] using
    D.chart.map_target (D.punctureExp_mem_chart_target hw)

/-- Reading the physical end point in the puncture chart recovers the standard
cylinder puncture coordinate. -/
theorem chart_cylinderParam {w : ℂ} (hw : D.t₀ < w.re) :
    D.chart (cylinderParam D.chart w) = punctureExp w := by
  exact D.chart.right_inv (D.punctureExp_mem_chart_target hw)

/-- The cylindrical conformal factor is positive everywhere on the tail. -/
theorem cylinderMetricFactor_pos {t θ : ℝ} (ht : D.t₀ < t) :
    0 < cylinderMetricFactor D.punctureFactor t θ := by
  apply mul_pos
  · apply D.punctureFactor_pos
    have hre : (((t : ℂ) + Complex.I * (θ : ℂ))).re = t := by simp
    rw [cylinderPunctureCoord_eq_punctureExp, ← hre]
    exact D.punctureExp_mem_chart_target (by simpa using ht)
  · exact Real.exp_pos _

/-- The article's radial variable is exactly `r = exp t`. -/
def radialCoordinate (_D : Data g E) (t : ℝ) : ℝ := Real.exp t

theorem radialCoordinate_pos (t : ℝ) : 0 < D.radialCoordinate t := Real.exp_pos _

/-- The puncture radius is reciprocal to the article's radial coordinate. -/
theorem norm_cylinderPunctureCoord_mul_radialCoordinate (t θ : ℝ) :
    ‖cylinderPunctureCoord t θ‖ * D.radialCoordinate t = 1 := by
  rw [norm_cylinderPunctureCoord]
  simp [radialCoordinate, ← Real.exp_add]

/-- The relative error itself has the required uniform exponential bound; this
is the zero-derivative instance of the all-derivative hypothesis. -/
theorem exists_relativeError_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, D.t₀ < t → ∀ θ : ℝ,
      |D.relativeError t θ| ≤ C * Real.exp (-D.decayRate * t) := by
  obtain ⟨C, hC, hbound⟩ := D.relativeError_decay.bound 0 0
  refine ⟨C, hC, fun t ht θ ↦ ?_⟩
  simpa [mixedPartial] using hbound t ht θ

/-- The error is periodic in the angular lift.  This is forced by the exact
factor identity and the fact that the puncture coordinate descends to `S^1`;
it is not an additional assumption in `Data`. -/
theorem relativeError_add_two_pi (t θ : ℝ) (ht : D.t₀ < t) :
    D.relativeError t (θ + 2 * Real.pi) = D.relativeError t θ := by
  have hfac : cylinderMetricFactor D.punctureFactor t (θ + 2 * Real.pi) =
      cylinderMetricFactor D.punctureFactor t θ := by
    simp only [cylinderMetricFactor]
    rw [cylinderPunctureCoord_add_two_pi]
  rw [D.factor_asymptotic t ht (θ + 2 * Real.pi),
    D.factor_asymptotic t ht θ] at hfac
  have hnonzero : D.leadingConstant *
      Real.exp (2 * (D.multiplicity : ℝ) * t) ≠ 0 :=
    mul_ne_zero (ne_of_gt D.leadingConstant_pos) (ne_of_gt (Real.exp_pos _))
  have hsum : 1 + D.relativeError t (θ + 2 * Real.pi) =
      1 + D.relativeError t θ := by
    apply mul_left_cancel₀ hnonzero
    simpa only [mul_assoc] using hfac
  exact add_left_cancel hsum

end Data

end SteklovLean.IntrinsicRegularEndDefinition

section AxiomCheck

open SteklovLean.IntrinsicRegularEndDefinition

/-- info: 'SteklovLean.IntrinsicRegularEndDefinition.IsIntrinsicRegularEndOfMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsIntrinsicRegularEndOfMultiplicity

/-- info: 'SteklovLean.IntrinsicRegularEndDefinition.Data.cylinderParam_mem_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Data.cylinderParam_mem_end

/-- info: 'SteklovLean.IntrinsicRegularEndDefinition.Data.exists_relativeError_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Data.exists_relativeError_bound

/-- info: 'SteklovLean.IntrinsicRegularEndDefinition.Data.relativeError_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Data.relativeError_add_two_pi

end AxiomCheck
