module

public import SteklovLean.ConformalFermiInitialNormal
public import SteklovLean.ConformalSourceMetricExtension

@[expose] public section

/-! The original unit conormal in the reflected coordinates used by the
actual metric continuation. The normal sign is reversed, not the tangent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalReflectedInitialNormal
open ProductHalfPlaneC1Splice RiemannianChartConormal ConformalSourceMetricExtension
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

def normal (p : M) : Plane :=
  (-conormalCoeff I b c 0 p, conormalCoeff I b c 1 p)

theorem reflected_normal (p : M) :
    reflectedVector b (normal I b c p) = ConformalFermiInitialNormal.normal I b c p := by
  simp [normal, reflectedVector, ConformalFermiInitialNormal.normal]

theorem smooth_normal (p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, Plane) ∞ (normal I b c) p := by
  exact (RiemannianSmoothConormal.contMDiffAt_conormalCoeff I b c p hp 0).neg.prodMk_space
    (RiemannianSmoothConormal.contMDiffAt_conormalCoeff I b c p hp 1)

/-- Positive reflected normal coordinate points into the new side. -/
theorem normal_fst_pos (p : M) (hp : p ∈ (chartAt H c).source) :
    0 < (normal I b c p).1 := by
  simpa [normal, conormalCoeff] using normalScale_pos I b c p hp

theorem source_unit (p : M) (hp : p ∈ (chartAt H c).source) :
    chartMetric I c p (reflectedVector b (normal I b c p))
      (reflectedVector b (normal I b c p)) = 1 := by
  rw [reflected_normal]
  change inner ℝ (chartFrameFib I c p (ConformalFermiInitialNormal.normal I b c p))
    (chartFrameFib I c p (ConformalFermiInitialNormal.normal I b c p)) = 1
  rw [ConformalFermiInitialNormal.frame_normal I b c p hp]
  exact conormal_unit I b c p hp

theorem source_orthogonal (p : M) (hp : p ∈ (chartAt H c).source) (a : ℝ) :
    chartMetric I c p (reflectedVector b (normal I b c p))
      (reflectedVector b (0, a)) = 0 := by
  rw [reflected_normal]
  change inner ℝ (chartFrameFib I c p (ConformalFermiInitialNormal.normal I b c p))
    (chartFrameFib I c p (reflectedVector b (0, a))) = 0
  rw [ConformalFermiInitialNormal.frame_normal I b c p hp]
  apply conormal_orthogonal_tangent I b c p hp
  simp [reflectedVector]

theorem normal_tangent_independent (p : M) (hp : p ∈ (chartAt H c).source) :
    LinearIndependent ℝ ![normal I b c p, ((0, 1) : Plane)] := by
  rw [linearIndependent_fin2]
  refine ⟨by simp, ?_⟩
  intro a he
  have he0 := congrArg Prod.fst he
  have hn := normal_fst_pos I b c p hp
  simp only [Prod.smul_fst, smul_eq_mul, mul_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at he0
  linarith

/-- The two initial directions as an actual continuous linear map. -/
def normalFrame (p : M) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (normal I b c p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0, 1) : Plane)

theorem normalFrame_apply (p : M) (v : Plane) :
    normalFrame I b c p v = (v.1 * (normal I b c p).1,
      v.1 * (normal I b c p).2 + v.2) := by
  ext <;> simp [normalFrame, smul_eq_mul]

/-- Transversality makes the initial normal/tangent linear map invertible. -/
theorem normalFrame_bijective (p : M) (hp : p ∈ (chartAt H c).source) :
    Function.Bijective (normalFrame I b c p) := by
  have hn := normal_fst_pos I b c p hp
  constructor
  · intro v w he
    rw [normalFrame_apply, normalFrame_apply] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    have hv : v.1 = w.1 := by nlinarith
    apply Prod.ext hv
    rw [hv] at h2
    linarith
  · intro w
    refine ⟨(w.1 / (normal I b c p).1,
      w.2 - (w.1 / (normal I b c p).1) * (normal I b c p).2), ?_⟩
    rw [normalFrame_apply]
    apply Prod.ext
    · dsimp only
      exact div_mul_cancel₀ w.1 (ne_of_gt hn)
    · dsimp only
      ring

/-- The exact normal/tangent linear equivalence at the seam. -/
def normalFrameEquiv (p : M) (hp : p ∈ (chartAt H c).source) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (normalFrame I b c p)
    (LinearMap.ker_eq_bot.mpr (normalFrame_bijective I b c p hp).1)
    (LinearMap.range_eq_top.mpr (normalFrame_bijective I b c p hp).2)

end SteklovLean.ConformalReflectedInitialNormal

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.reflected_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.reflected_normal

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.smooth_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.smooth_normal

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.normal_fst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.normal_fst_pos

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.source_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.source_unit

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.source_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.source_orthogonal

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.normal_tangent_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.normal_tangent_independent

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.normalFrame_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.normalFrame_bijective

/-- info: 'SteklovLean.ConformalReflectedInitialNormal.normalFrameEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReflectedInitialNormal.normalFrameEquiv
