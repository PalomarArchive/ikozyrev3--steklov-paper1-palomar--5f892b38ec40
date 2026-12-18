module

public import SteklovLean.OriginalCompactEnergy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergySeminorm
open SteklovLean.Pointwise MS
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (μ ν : Measure M)

/-- Compact C2 scalar tests with unrestricted boundary values. -/
def tests : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℝ) 2 f ∧ HasCompactSupport f}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun _ _ hf ↦ ⟨contMDiff_const.mul hf.1, hf.2.smul_left⟩

/-- A separate type prevents the function-space uniformity on the test
submodule from being mistaken for the Robin energy uniformity. -/
def Test (_μ _ν : Measure M) : Type _ := ↥(tests (M := M) I)

instance instAddCommGroup : AddCommGroup (Test I μ ν) :=
  inferInstanceAs (AddCommGroup ↥(tests (M := M) I))
instance instModule : Module ℝ (Test I μ ν) :=
  inferInstanceAs (Module ℝ ↥(tests (M := M) I))

def fn (u : Test I μ ν) : M → ℝ := (show ↥(tests I) from u).val

theorem regular (u : Test I μ ν) : ContMDiff I 𝓘(ℝ, ℝ) 2 (fn I μ ν u) :=
  (show ↥(tests I) from u).property.1

theorem compact (u : Test I μ ν) : HasCompactSupport (fn I μ ν u) :=
  (show ↥(tests I) from u).property.2

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology M] [BorelSpace M]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem memLp_df (u : Test I μ ν) : MemLp (dfNorm I (fn I μ ν u)) 2 μ :=
  (ContGrad.continuous_dfNorm_of_contMDiff I ((regular I μ ν u).of_le (by norm_num))).memLp_of_hasCompactSupport
    (ContGrad.hasCompactSupport_dfNorm I (compact I μ ν u))

/-- The gradient part is independent of the boundary value. -/
public def gradientSeminorm : AddGroupSeminorm (Test I μ ν) where
  toFun u := (eLpNorm (dfNorm I (fn I μ ν u)) 2 μ).toReal
  map_zero' := by
    change (eLpNorm (dfNorm I (fun _ : M ↦ (0 : ℝ))) 2 μ).toReal = 0
    rw [dfNorm_const]
    simp
  add_le' := by
    intro u v
    have hu := memLp_df I μ ν u
    have hv := memLp_df I μ ν v
    have hd (w : Test I μ ν) (x : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ ν w) x :=
      ((regular I μ ν w).mdifferentiable (by norm_num)) x
    have H : eLpNorm (dfNorm I (fn I μ ν (u+v))) 2 μ ≤
        eLpNorm (dfNorm I (fn I μ ν u)) 2 μ + eLpNorm (dfNorm I (fn I μ ν v)) 2 μ := by
      apply le_trans (eLpNorm_mono_real (memLp_df I μ ν (u+v)).aestronglyMeasurable (fun x ↦ ?_)) (eLpNorm_add_le (by norm_num))
      rw [Real.norm_of_nonneg (dfNorm_nonneg I _ x)]
      exact dfNorm_add_le I (hd u x) (hd v x)
    have hfin := ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top,hv.eLpNorm_ne_top⟩
    exact (ENNReal.toReal_mono hfin H).trans_eq (ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
  neg' := by
    intro u
    change (eLpNorm (dfNorm I (-(fn I μ ν u))) 2 μ).toReal = _
    rw [dfNorm_neg]

private theorem gradient_smul (c : ℝ) (u : Test I μ ν) : gradientSeminorm I μ ν (c • u) = |c| * gradientSeminorm I μ ν u := by
  have hd : dfNorm I (fn I μ ν (c • u)) = |c| • dfNorm I (fn I μ ν u) := by
    funext x
    exact MS.dfNorm_smul I c (((regular I μ ν u).mdifferentiable (by norm_num)) x)
  change (eLpNorm (dfNorm I (fn I μ ν (c • u))) 2 μ).toReal = _
  rw [hd,eLpNorm_const_smul,ENNReal.toReal_mul,Real.enorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_abs]
  rfl


/-- The same compact scalar gives an actual L2 class for the second measure. -/
theorem memLp_trace (u : Test I μ ν) : MemLp (fn I μ ν u) 2 ν :=
  (regular I μ ν u).continuous.memLp_of_hasCompactSupport (compact I μ ν u)

/-- The physical boundary reading, before energy completion. -/
def trace : Test I μ ν →ₗ[ℝ] Lp ℝ 2 ν where
  toFun u := (memLp_trace I μ ν u).toLp (fn I μ ν u)
  map_add' u v := MemLp.toLp_add (memLp_trace I μ ν u) (memLp_trace I μ ν v)
  map_smul' c u := MemLp.toLp_const_smul c (memLp_trace I μ ν u)

theorem trace_ae (u : Test I μ ν) : trace I μ ν u =ᵐ[ν] fn I μ ν u :=
  (memLp_trace I μ ν u).coeFn_toLp

public def traceSeminorm : AddGroupSeminorm (Test I μ ν) :=
  (normAddGroupSeminorm (Lp ℝ 2 ν)).comp (trace I μ ν).toAddMonoidHom

/-- The Robin energy seminorm combines gradient energy and the boundary mass
in Euclidean square sum. The two measures are allowed to be mutually singular. -/
def seminorm : AddGroupSeminorm (Test I μ ν) where
  toFun u := Real.sqrt (gradientSeminorm I μ ν u * gradientSeminorm I μ ν u +
    traceSeminorm I μ ν u * traceSeminorm I μ ν u)
  map_zero' := by simp
  add_le' u v :=
    (MS.l2pair_mono (apply_nonneg (gradientSeminorm I μ ν) _) (apply_nonneg (traceSeminorm I μ ν) _)
      (map_add_le_add (gradientSeminorm I μ ν) u v)
      (map_add_le_add (traceSeminorm I μ ν) u v)).trans (MS.l2pair_triangle _ _ _ _)
  neg' u := by simp

theorem smul (c : ℝ) (u : Test I μ ν) : seminorm I μ ν (c • u) = |c| * seminorm I μ ν u := by
  have ht : traceSeminorm I μ ν (c • u) = |c| * traceSeminorm I μ ν u := by
    change ‖trace I μ ν (c • u)‖ = |c| * ‖trace I μ ν u‖
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  change Real.sqrt (_ * _ + _ * _) = _
  rw [gradient_smul, ht]
  exact MS.l2pair_smul _ _ _

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (Test I μ ν) :=
  (seminorm I μ ν).toSeminormedAddCommGroup
instance instNormedSpace : NormedSpace ℝ (Test I μ ν) where
  norm_smul_le c u := by
    change seminorm I μ ν (c • u) ≤ ‖c‖ * seminorm I μ ν u
    rw [Real.norm_eq_abs]
    exact (smul I μ ν c u).le

private theorem norm_sq_parts (u : Test I μ ν) :
    ‖u‖^2 = (eLpNorm (dfNorm I (fn I μ ν u)) 2 μ).toReal^2 + ‖trace I μ ν u‖^2 := by
  change (Real.sqrt (_ * _ + _ * _))^2 = _
  rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
  simp only [pow_two]
  rfl

/-- The squared norm is exactly total gradient energy plus actual boundary mass. -/
theorem norm_sq (u : Test I μ ν) : ‖u‖^2 =
    (∫ x, ‖ContGrad.grad I (fn I μ ν u) x‖^2 ∂μ) + ∫ x, (fn I μ ν u x)^2 ∂ν := by
  rw [norm_sq_parts, MS.eLpNorm_toReal_sq (memLp_df I μ ν u)]
  change _ + ‖(memLp_trace I μ ν u).toLp (fn I μ ν u)‖^2 = _
  rw [Lp.norm_toLp, MS.eLpNorm_toReal_sq (memLp_trace I μ ν u)]
  simp only [ContGrad.norm_grad]

theorem norm_trace_le (u : Test I μ ν) : ‖trace I μ ν u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_parts]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem parallelogram (u v : Test I μ ν) :
    ‖u+v‖*‖u+v‖ + ‖u-v‖*‖u-v‖ = 2*(‖u‖*‖u‖ + ‖v‖*‖v‖) := by
  have hdf := MS.parallelogram_of_pointwise
    (memLp_df I μ ν (u+v)) (memLp_df I μ ν (u-v))
    (memLp_df I μ ν u) (memLp_df I μ ν v) (fun x ↦ by
      change (dfNorm I (fn I μ ν u + fn I μ ν v) x)^2 +
        (dfNorm I (fn I μ ν u - fn I μ ν v) x)^2 = _
      simpa only [pow_two] using MS.dfNorm_parallelogram I
        (((regular I μ ν u).mdifferentiable (by norm_num)) x)
        (((regular I μ ν v).mdifferentiable (by norm_num)) x))
  have ht := parallelogram_law_with_norm ℝ (trace I μ ν u) (trace I μ ν v)
  simp only [← map_add, ← map_sub] at ht
  simp only [← pow_two, norm_sq_parts]
  nlinarith only [hdf, ht]

end SteklovLean.RobinEnergySeminorm

/-- info: 'SteklovLean.RobinEnergySeminorm.tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.tests

/-- info: 'SteklovLean.RobinEnergySeminorm.Test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.Test

/-- info: 'SteklovLean.RobinEnergySeminorm.instAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.instAddCommGroup

/-- info: 'SteklovLean.RobinEnergySeminorm.instModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.instModule

/-- info: 'SteklovLean.RobinEnergySeminorm.fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.fn

/-- info: 'SteklovLean.RobinEnergySeminorm.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.regular

/-- info: 'SteklovLean.RobinEnergySeminorm.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.compact

/-- info: 'SteklovLean.RobinEnergySeminorm.memLp_df' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.memLp_df

/-- info: 'SteklovLean.RobinEnergySeminorm.memLp_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.memLp_trace

/-- info: 'SteklovLean.RobinEnergySeminorm.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.trace

/-- info: 'SteklovLean.RobinEnergySeminorm.trace_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.trace_ae

/-- info: 'SteklovLean.RobinEnergySeminorm.seminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.seminorm

/-- info: 'SteklovLean.RobinEnergySeminorm.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.smul

/-- info: 'SteklovLean.RobinEnergySeminorm.instSeminormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.instSeminormedAddCommGroup

/-- info: 'SteklovLean.RobinEnergySeminorm.instNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.instNormedSpace

/-- info: 'SteklovLean.RobinEnergySeminorm.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.norm_sq

/-- info: 'SteklovLean.RobinEnergySeminorm.norm_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.norm_trace_le

/-- info: 'SteklovLean.RobinEnergySeminorm.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergySeminorm.parallelogram
