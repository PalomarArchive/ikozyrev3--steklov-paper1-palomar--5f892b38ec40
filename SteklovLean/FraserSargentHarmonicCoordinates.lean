module

public import SteklovLean.FraserSargentPrincipalParts
public import SteklovLean.HigherCodimensionCoordinateIntrinsicHarmonic

@[expose] public section

/-! # Actual Fraser–Sargent coordinates in the literal harmonic space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentHarmonicCoordinates
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts FraserSargentLocalThickening
open FraserSargentEndChart FraserSargentPrincipalParts
open HigherCodimensionImmersionPullbackMetric HigherCodimensionConformalCoordinateHarmonic
open HigherCodimensionCoordinateIntrinsicHarmonic
open ConformalSmoothHarmonicSpace ConformalGlobalAdmissibleSpace FinitePunctureConformalHarmonicity

/-- The literal actual coordinate function on the full source. -/
def coordinate (k l : ℕ) (s T : ℝ) (i : Fin 4) : HalfCylinder T → ℝ :=
  fun q => WithLp.ofLp (exteriorPosition k l s T q) i

theorem coordinate_eq_linearCoordinate (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (i : Fin 4) :
    coordinate k l s T i =
      linearCoordinate (exteriorC2Immersion k l s T hk hl hs) (EuclideanSpace.single i 1) := by
  funext q
  simp [coordinate, linearCoordinate_apply, exteriorC2Immersion_toFun,
    EuclideanSpace.inner_single_left]

/-- The smooth metric used by the end has exactly the original induced C1
metric when regularity is forgotten. -/
theorem metricAtOne_eq_pullback (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs) =
      pullbackContMDiffRiemannianMetric (exteriorC2Immersion k l s T hk hl hs) :=
  smoothPullbackContMDiffRiemannianMetric_to_one _ (exteriorPosition_contMDiff k l s T)

/-- Harmonicity is for the canonical intrinsic Riemannian Laplacian of the
actual metric, obtained from the proved minimal immersion. -/
theorem linearCoordinate_intrinsic_harmonic (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (a : FraserSargentParametrization.Ambient) (q : HalfCylinder T) :
    RiemannianCoordinateLaplacian.intrinsicLaplacianOf (𝓡∂ 2)
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs))
      (linearCoordinate (exteriorC2Immersion k l s T hk hl hs) a) q = 0 := by
  rw [metricAtOne_eq_pullback]
  exact intrinsicLaplacianOf_linearCoordinate_eq_zero (by simp)
    (FraserSargentMinimality.isMinimalImmersion k l s T hk hl hs (by simp)) a q

theorem linearCoordinate_smooth (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (a : FraserSargentParametrization.Ambient) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (linearCoordinate (exteriorC2Immersion k l s T hk hl hs) a) :=
  linearCoordinate_contMDiff_top (exteriorPosition_contMDiff k l s T) a

/-- For every ambient direction, only the growth condition remains to
decide membership: smoothness and actual intrinsic harmonicity are derived. -/
theorem linearCoordinate_mem_paperHarmonicSpace_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : FraserSargentParametrization.Ambient) :
    linearCoordinate (exteriorC2Immersion k l s T hk hl hs) a ∈
        paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
          (fun _ => chart T t₀ hT)
          (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) ↔
      linearCoordinate (exteriorC2Immersion k l s T hk hl hs) a ∈
        globalAdmissibleSubmodule (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
          (fun _ => chart T t₀ hT) := by
  rw [mem_paperHarmonicSpace_iff, mem_globalAdmissibleSubmodule_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨linearCoordinate_smooth k l s T hk hl hs a,
    linearCoordinate_intrinsic_harmonic k l s T hk hl hs a, h⟩⟩

theorem coordinate_mem_paperHarmonicSpace_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) (i : Fin 4) :
    coordinate k l s T i ∈
        paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
          (fun _ => chart T t₀ hT)
          (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) ↔
      coordinate k l s T i ∈
        globalAdmissibleSubmodule (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
          (fun _ => chart T t₀ hT) := by
  rw [coordinate_eq_linearCoordinate k l s T hk hl hs i]
  exact linearCoordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk hl hs hT _

/-- The low coordinates belong to the literal article H at every N ≥ l. -/
theorem low_mem_paperHarmonicSpace (k l N : ℕ) (s T t₀ : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) (hlN : l ≤ N) (i : Fin 2) :
    coordinate k l s T (i.castAdd 2) ∈
      paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT)
        (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl.ne' hs)) := by
  apply (coordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk hl.ne' hs hT _).mpr
  exact physical_low_mem_globalAdmissibleSubmodule k l N s T t₀ hT hl hlN i

/-- The high coordinates belong to the literal article H at every N ≥ k. -/
theorem high_mem_paperHarmonicSpace (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : l ≠ 0) (hs : s ≠ 0) (hT : T ≤ t₀) (hkN : k ≤ N) (i : Fin 2) :
    coordinate k l s T (Fin.natAdd 2 i) ∈
      paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT)
        (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk.ne' hl hs)) := by
  apply (coordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk.ne' hl hs hT _).mpr
  exact physical_high_mem_globalAdmissibleSubmodule k l N s T t₀ hT hk hkN i

end SteklovLean.FraserSargentHarmonicCoordinates

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.coordinate_eq_linearCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.coordinate_eq_linearCoordinate

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.metricAtOne_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.metricAtOne_eq_pullback

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_intrinsic_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_intrinsic_harmonic

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_smooth

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_mem_paperHarmonicSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.linearCoordinate_mem_paperHarmonicSpace_iff

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.coordinate_mem_paperHarmonicSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.coordinate_mem_paperHarmonicSpace_iff

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.low_mem_paperHarmonicSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.low_mem_paperHarmonicSpace

/-- info: 'SteklovLean.FraserSargentHarmonicCoordinates.high_mem_paperHarmonicSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentHarmonicCoordinates.high_mem_paperHarmonicSpace
