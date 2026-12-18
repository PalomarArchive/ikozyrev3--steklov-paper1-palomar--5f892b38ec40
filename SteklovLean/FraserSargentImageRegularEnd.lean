module

public import SteklovLean.FraserSargentImageExteriorFBMS
public import SteklovLean.FraserSargentIntrinsicEnd

@[expose] public section

/-! # Genuine regular ends and normalized geometry of the ambient image

The entire derivative-controlled regular-end package uses the image's actual
induced tensor and puncture chart. The positive boundary root is constructed,
so the final existence result assumes neither geometric nor analytic conclusions.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
open Set Bundle Manifold
open scoped Manifold ContDiff
namespace SteklovLean.FraserSargentImageRegularEnd
open FraserSargentImageManifold FraserSargentImageGeometry
open FraserSargentProperEmbedding FraserSargentPunctureParametrization
open FraserSargentParametrization
variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]

/-- The literal open tail of the actual ambient image. -/
def tail (t₀ : ℝ) : Set (Surface k l s T) :=
  (homeomorph k l s T).symm ⁻¹' FraserSargentEndChart.tail T t₀

/-- Genuine image chart, true tensor and all mixed derivative bounds, at multiplicity k. -/
def data (t₀ : ℝ) (hkl : l < k) (hT : T ≤ t₀) (ht₀ : 0 ≤ t₀) :
    IntrinsicRegularEndDefinition.Data (metric k l s T) (tail k l s T t₀) where
  multiplicity := k
  multiplicity_pos := Fact.out
  t₀ := t₀
  chart := chart k l s T t₀ hT
  chart_source := chart_source k l s T t₀ hT
  chart_target := chart_target k l s T t₀ hT
  chart_smooth := chart_smooth k l s T t₀ hT
  chart_symm_smooth := chart_inverse_smooth k l s T t₀ hT
  atInfinity := fun y => chart_atInfinity k l s T t₀ hT y ()
  punctureFactor := punctureFactor k l s
  punctureFactor_pos := by
    intro z hz
    rw [chart_target] at hz
    exact punctureFactor_pos k l s Fact.out Fact.out Fact.out z hz.2
  punctureFactor_smooth := by
    intro z hz
    rw [chart_target] at hz
    exact (punctureFactor_contDiffAt k l s z hz.2).contDiffWithinAt
  metric_conformal := by
    intro q hq v w
    apply metric_conformal k l s T t₀ hT q
    · simpa only [chart_source, tail] using hq
  leadingConstant := (s * (k : ℝ) * (l : ℝ))^2 / 4
  leadingConstant_pos :=
    (FraserSargentIntrinsicEnd.data k l s T t₀ hkl Fact.out Fact.out hT ht₀).leadingConstant_pos
  decayRate := 2 * ((k : ℝ) - (l : ℝ))
  relativeError := fun t _ => metricRelativeError (k : ℝ) (l : ℝ) t
  factor_asymptotic :=
    (FraserSargentIntrinsicEnd.data k l s T t₀ hkl Fact.out Fact.out hT ht₀).factor_asymptotic
  relativeError_decay :=
    (FraserSargentIntrinsicEnd.data k l s T t₀ hkl Fact.out Fact.out hT ht₀).relativeError_decay

/-- Actual image tail satisfies the exact intrinsic end definition. -/
theorem isIntrinsicRegularEndOfMultiplicity (t₀ : ℝ) (hkl : l < k)
    (hT : T ≤ t₀) (ht₀ : 0 ≤ t₀) :
    IntrinsicRegularEndDefinition.IsIntrinsicRegularEndOfMultiplicity
      (metric k l s T) (tail k l s T t₀) k :=
  ⟨data k l s T t₀ hkl hT ht₀, rfl⟩

end SteklovLean.FraserSargentImageRegularEnd

namespace SteklovLean.FraserSargentImageRegularEnd
open FraserSargentImageManifold FraserSargentParametrization

/-- For every relatively prime k>l>=1, the numerical root constructs the actual normalized
embedded exterior minimal surface and its genuine regular end of multiplicity k together. -/
theorem exists_normalized_geometry (k l : ℕ) (hkl : l < k) (hl : 0 < l)
    (hcop : k.Coprime l) :
    ∃ T : ℝ, ∃ hT : 0 < T,
      letI : Fact (0 < k) := ⟨hl.trans hkl⟩
      letI : Fact (0 < l) := ⟨hl⟩
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (k.Coprime l) := ⟨hcop⟩
      let s := boundaryScale (k : ℝ) (l : ℝ) T
      letI : Fact (s ≠ 0) :=
        ⟨(boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'⟩
      (k : ℝ) * Real.tanh ((l : ℝ) * T) * Real.tanh ((k : ℝ) * T) = (l : ℝ) ∧
      HigherCodimensionStandardExteriorFBMS.ExteriorFBMS (inclusionC2Immersion k l s T) ∧
      IntrinsicRegularEndDefinition.IsIntrinsicRegularEndOfMultiplicity
        (metric k l s T) (tail k l s T T) k := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ :=
    FraserSargentBoundaryRoot.existsUnique_positive_boundary_root (k : ℝ) (l : ℝ)
      (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl)
  refine ⟨T, hT, ?_⟩
  letI : Fact (0 < k) := ⟨hl.trans hkl⟩
  letI : Fact (0 < l) := ⟨hl⟩
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (k.Coprime l) := ⟨hcop⟩
  let s := boundaryScale (k : ℝ) (l : ℝ) T
  letI : Fact (s ≠ 0) :=
    ⟨(boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'⟩
  exact ⟨hroot, FraserSargentImageExteriorFBMS.exteriorFBMS k l s T rfl hroot,
    isIntrinsicRegularEndOfMultiplicity k l s T T hkl le_rfl hT.le⟩

end SteklovLean.FraserSargentImageRegularEnd

/-- info: 'SteklovLean.FraserSargentImageRegularEnd.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageRegularEnd.tail

/-- info: 'SteklovLean.FraserSargentImageRegularEnd.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageRegularEnd.data

/-- info: 'SteklovLean.FraserSargentImageRegularEnd.isIntrinsicRegularEndOfMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageRegularEnd.isIntrinsicRegularEndOfMultiplicity

/-- info: 'SteklovLean.FraserSargentImageRegularEnd.exists_normalized_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageRegularEnd.exists_normalized_geometry
