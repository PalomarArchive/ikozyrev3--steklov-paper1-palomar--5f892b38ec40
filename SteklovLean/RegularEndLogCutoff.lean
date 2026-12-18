module

public import SteklovLean.ImmersionLogCutoff
public import SteklovLean.RegularEndWeightGrowth

@[expose] public section

/-! # Concrete geometric exhaustion for the original regular-end weight
The functions are ambient logarithmic cutoffs of the original proper immersion.
The actual induced metric and the literal finite-end weight are retained.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold
namespace SteklovLean.RegularEndLogCutoff
open ImmersionCoordinates ImmersionPullbackMetric
open RegularEndCompactCore (ExteriorRegularGraphEnd)
open RegularEndCutoffWeight RegularEndWeightGrowth CutoffInfinity

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I)

/-- Finite independent end frames give an actual exhaustion without any
assumed cutoff, density, compact-core estimate or analytic package. -/
def exhaustion {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hR₀ : ∀ e, 1 ≤ R₀ e) (hproper : IsProperMap F.toFun) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    CutoffExhaustion I (globalWeight D R₀) :=
  ImmersionLogCutoff.exhaustion F hproper (zero_le_one.trans (one_le_frameGrowthConstant D))
    (fun p ↦ zero_le_one.trans (one_le_globalWeight D R₀ hR₀ p))
    (globalWeight_le_ambient D R₀ hdisj)

/-- The one-end specialization uses exactly the previously defined endWeight. -/
def endExhaustion (D : ExteriorRegularGraphEnd F) {R₀ : ℝ}
    (hR₀ : 1 ≤ R₀) (hproper : IsProperMap F.toFun) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    CutoffExhaustion I (endWeight D R₀) := by
  have hw : globalWeight (fun _ : Unit ↦ D) (fun _ ↦ R₀) = endWeight D R₀ := by
    funext p
    simp [globalWeight]
  simpa only [hw] using
    exhaustion F (fun _ : Unit ↦ D) (fun _ ↦ R₀)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hR₀) hproper

end SteklovLean.RegularEndLogCutoff

/-- info: 'SteklovLean.RegularEndLogCutoff.exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndLogCutoff.exhaustion

/-- info: 'SteklovLean.RegularEndLogCutoff.endExhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndLogCutoff.endExhaustion
