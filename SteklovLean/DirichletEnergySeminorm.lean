module

public import SteklovLean.DirichletEnergyTests
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.DirichletEnergySeminorm
open Pointwise MS
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (μ : Measure M)

/-- A separate type prevents the function-space uniformity on the test
submodule from being mistaken for the homogeneous energy uniformity. -/
def Test (_μ : Measure M) : Type _ := ↥(DirichletEnergyTests.tests (M := M) I)

instance instAddCommGroup : AddCommGroup (Test I μ) :=
  inferInstanceAs (AddCommGroup ↥(DirichletEnergyTests.tests (M := M) I))
instance instModule : Module ℝ (Test I μ) :=
  inferInstanceAs (Module ℝ ↥(DirichletEnergyTests.tests (M := M) I))

def fn (u : Test I μ) : M → ℝ := (show ↥(DirichletEnergyTests.tests I) from u).val

variable [IsManifold I 1 M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [BorelSpace M] [IsFiniteMeasureOnCompacts μ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem regular (u : Test I μ) : ContMDiff I 𝓘(ℝ, ℝ) 2 (fn I μ u) :=
  (show ↥(DirichletEnergyTests.tests I) from u).property.1

theorem compact (u : Test I μ) : HasCompactSupport (fn I μ u) :=
  (show ↥(DirichletEnergyTests.tests I) from u).property.2.1

theorem memLp_df (u : Test I μ) : MemLp (dfNorm I (fn I μ u)) 2 μ :=
  (ContGrad.continuous_dfNorm_of_contMDiff I ((regular I μ u).of_le (by norm_num))).memLp_of_hasCompactSupport
    (ContGrad.hasCompactSupport_dfNorm I (compact I μ u))

/-- The homogeneous energy seminorm uses only the original differential slot. -/
def seminorm : AddGroupSeminorm (Test I μ) where
  toFun u := (eLpNorm (dfNorm I (fn I μ u)) 2 μ).toReal
  map_zero' := by
    change (eLpNorm (dfNorm I (fun _ : M ↦ (0 : ℝ))) 2 μ).toReal = 0
    rw [dfNorm_const]
    simp
  add_le' := by
    intro u v
    have hu := memLp_df I μ u
    have hv := memLp_df I μ v
    have hd (w : Test I μ) (x : M) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fn I μ w) x :=
      ((regular I μ w).mdifferentiable (by norm_num)) x
    have H : eLpNorm (dfNorm I (fn I μ (u+v))) 2 μ ≤
        eLpNorm (dfNorm I (fn I μ u)) 2 μ + eLpNorm (dfNorm I (fn I μ v)) 2 μ := by
      apply le_trans (eLpNorm_mono_real (memLp_df I μ (u+v)).aestronglyMeasurable (fun x ↦ ?_)) (eLpNorm_add_le (by norm_num))
      rw [Real.norm_of_nonneg (dfNorm_nonneg I _ x)]
      exact dfNorm_add_le I (hd u x) (hd v x)
    have hfin := ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top,hv.eLpNorm_ne_top⟩
    exact (ENNReal.toReal_mono hfin H).trans_eq (ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
  neg' := by
    intro u
    change (eLpNorm (dfNorm I (-(fn I μ u))) 2 μ).toReal = _
    rw [dfNorm_neg]

theorem smul (c : ℝ) (u : Test I μ) : seminorm I μ (c • u) = |c| * seminorm I μ u := by
  have hd : dfNorm I (fn I μ (c • u)) = |c| • dfNorm I (fn I μ u) := by
    funext x
    exact MS.dfNorm_smul I c (((regular I μ u).mdifferentiable (by norm_num)) x)
  change (eLpNorm (dfNorm I (fn I μ (c • u))) 2 μ).toReal = _
  rw [hd,eLpNorm_const_smul,ENNReal.toReal_mul,Real.enorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_abs]
  rfl

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (Test I μ) := (seminorm I μ).toSeminormedAddCommGroup
instance instNormedSpace : NormedSpace ℝ (Test I μ) where
  norm_smul_le c u := by
    change seminorm I μ (c • u) ≤ ‖c‖ * seminorm I μ u
    rw [Real.norm_eq_abs]
    exact (smul I μ c u).le

/-- The squared norm is exactly total original gradient energy. -/
theorem norm_sq (u : Test I μ) : ‖u‖^2 = ∫ x, ‖ContGrad.grad I (fn I μ u) x‖^2 ∂μ := by
  change (eLpNorm (dfNorm I (fn I μ u)) 2 μ).toReal ^ 2 = _
  rw [MS.eLpNorm_toReal_sq (memLp_df I μ u)]
  simp only [ContGrad.norm_grad]

theorem parallelogram (u v : Test I μ) :
    ‖u+v‖*‖u+v‖ + ‖u-v‖*‖u-v‖ = 2*(‖u‖*‖u‖ + ‖v‖*‖v‖) := by
  have hn (w : Test I μ) : ‖w‖ = (eLpNorm (dfNorm I (fn I μ w)) 2 μ).toReal := rfl
  simp only [hn, ← pow_two]
  apply MS.parallelogram_of_pointwise (memLp_df I μ (u+v)) (memLp_df I μ (u-v))
    (memLp_df I μ u) (memLp_df I μ v)
  intro x
  change (dfNorm I (fn I μ u + fn I μ v) x)^2 +
    (dfNorm I (fn I μ u - fn I μ v) x)^2 = _
  simpa only [pow_two] using MS.dfNorm_parallelogram I
    (((regular I μ u).mdifferentiable (by norm_num)) x)
    (((regular I μ v).mdifferentiable (by norm_num)) x)

end SteklovLean.DirichletEnergySeminorm

/-- info: 'SteklovLean.DirichletEnergySeminorm.Test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.Test

/-- info: 'SteklovLean.DirichletEnergySeminorm.instAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.instAddCommGroup

/-- info: 'SteklovLean.DirichletEnergySeminorm.instModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.instModule

/-- info: 'SteklovLean.DirichletEnergySeminorm.fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.fn

/-- info: 'SteklovLean.DirichletEnergySeminorm.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.regular

/-- info: 'SteklovLean.DirichletEnergySeminorm.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.compact

/-- info: 'SteklovLean.DirichletEnergySeminorm.memLp_df' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.memLp_df

/-- info: 'SteklovLean.DirichletEnergySeminorm.seminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.seminorm

/-- info: 'SteklovLean.DirichletEnergySeminorm.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.smul

/-- info: 'SteklovLean.DirichletEnergySeminorm.instSeminormedAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.instSeminormedAddCommGroup

/-- info: 'SteklovLean.DirichletEnergySeminorm.instNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.instNormedSpace

/-- info: 'SteklovLean.DirichletEnergySeminorm.norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.norm_sq

/-- info: 'SteklovLean.DirichletEnergySeminorm.parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DirichletEnergySeminorm.parallelogram
