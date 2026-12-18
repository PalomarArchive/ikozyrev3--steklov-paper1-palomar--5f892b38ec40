module

public import SteklovLean.FraserSargentStandingGeometry
public import SteklovLean.HigherCodimensionCoordinateTransversality

@[expose] public section

/-! # Rank of the full physical coordinate asymptotic-data space -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentCoordinateDataRank
open FraserSargentStandingGeometry FraserSargentAdmissibleDirections
open FraserSargentPhysicalBoundaryL2 FraserSargentFullTraceRank FraserSargentHarmonicCoordinates
open FraserSargentProperEmbedding FraserSargentLocalThickening FraserSargentParametrization
open HigherCodimensionConformalCoordinateHarmonic ConformalArticleAsymptoticExtraction

/-- Actual coordinate functions in the full article space, using the
constructed geometry and the already literal X. -/
def coordinateMap (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) :
    admissibleDirections k l N s T t₀ hk hl hs hT →ₗ[ℝ]
      HarmonicSpace (fun _ : Unit => N) (geometry k l s T t₀ hk.ne' hl.ne' hs hT) :=
  HigherCodimensionAdmissibleCoordinates.coordinate
    (exteriorC2Immersion k l s T hk.ne' hl.ne' hs) (fun _ : Unit => N)
    (geometry k l s T t₀ hk.ne' hl.ne' hs hT)

theorem coordinateMap_injective (k l N : ℕ) (s T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀) (hTp : 0 < T) :
    Function.Injective (coordinateMap k l N s T t₀ (hl.trans hkl) hl hs hT) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have hfun := congrArg (fun u : HarmonicSpace (fun _ : Unit => N)
    (geometry k l s T t₀ (hl.trans hkl).ne' hl.ne' hs hT) => (u : HalfCylinder T → ℝ)) ha
  change linearCoordinate (exteriorC2Immersion k l s T (hl.trans hkl).ne' hl.ne' hs) a.val = 0 at hfun
  have hdir : direction k l s T a.val.ofLp = 0 := by
    have he := direction_eq_linearCoordinate k l s T (hl.trans hkl).ne' hl.ne' hs a.val.ofLp
    rw [WithLp.toLp_ofLp] at he
    exact he.trans hfun
  have ht : directionL2 k l s T (hl.trans hkl).ne' hl.ne' hs a.val.ofLp = 0 := by
    apply Lp.ext
    filter_upwards [(direction_memLp k l s T (hl.trans hkl).ne' hl.ne' hs a.val.ofLp).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (boundaryMeasure k l s T (hl.trans hkl).ne' hl.ne' hs)] with q hu hz
    change directionL2 k l s T (hl.trans hkl).ne' hl.ne' hs a.val.ofLp q = _ at hu
    rw [hdir] at hu
    exact hu.trans hz.symm
  have hcomp : a.val.ofLp = 0 := (traceMap_injective k l s T hl hkl hs hTp)
    (ht.trans (map_zero (traceMap k l s T (hl.trans hkl).ne' hl.ne' hs)).symm)
  apply Subtype.ext
  exact WithLp.ofLp_injective 2 hcomp

/-- The literal data space V of the article, with both c and d blocks. -/
def coordinateDataSpace (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) :=
  HigherCodimensionAdmissibleCoordinates.CoordinateDataSpace
    (exteriorC2Immersion k l s T hk.ne' hl.ne' hs) (fun _ : Unit => N)
    (geometry k l s T t₀ hk.ne' hl.ne' hs hT)

/-- The paper's rank formula is instantiated on the actual normalized
free-boundary surface, not on a supplied coordinate package. -/
theorem finrank_coordinateDataSpace (k l N : ℕ) (T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hT : T ≤ t₀) (hTp : 0 < T) (hN : 1 ≤ N)
    (hroot : (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ)) :
    let s := boundaryScale (k : ℝ) (l : ℝ) T
    let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
    Module.finrank ℝ (coordinateDataSpace k l N s T t₀ (hl.trans hkl) hl hs hT) =
      if N < l then 0 else if N < k then 2 else 4 := by
  dsimp only
  let s := boundaryScale (k : ℝ) (l : ℝ) T
  have hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
  let F := exteriorC2Immersion k l s T (hl.trans hkl).ne' hl.ne' hs
  let G := geometry k l s T t₀ (hl.trans hkl).ne' hl.ne' hs hT
  have hfb := FraserSargentMinimality.normalizedExteriorFBMS k l T (hl.trans hkl) hl hTp hroot
  have hmetric : FinitePunctureConformalHarmonicity.metricAtOne G.metric =
      HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F :=
    metricAtOne_eq_pullback k l s T (hl.trans hkl).ne' hl.ne' hs
  have hdim := HigherCodimensionCoordinateTransversality.finrank_coordinateDataSpace
    F (fun _ : Unit => N) G hmetric
    (fun q hq => hfb.boundaryPointData q hq)
    (fun q hq => hfb.boundaryPointData_outwardConormal q hq)
    hfb.boundary_on_component (fun _ => hN)
  have hker : HigherCodimensionAdmissibleCoordinates.VanishingDirections F
      (fun _ : Unit => N) G = ⊥ :=
    LinearMap.ker_eq_bot.mpr (coordinateMap_injective k l N s T t₀ hl hkl hs hT hTp)
  rw [hker] at hdim
  simp only [finrank_bot, Nat.sub_zero] at hdim
  change Module.finrank ℝ (coordinateDataSpace k l N s T t₀ (hl.trans hkl) hl hs hT) = _ at hdim
  rw [hdim]
  by_cases hNl : N < l
  · rw [ite_eq_left hNl]
    exact finrank_admissibleDirections_low k l N s T t₀ (hl.trans hkl) hl hkl hs hT hNl
  · rw [ite_eq_right hNl]
    by_cases hNk : N < k
    · rw [ite_eq_left hNk]
      exact finrank_admissibleDirections_mid k l N s T t₀ (hl.trans hkl) hl hkl hs hT (by omega) hNk
    · rw [ite_eq_right hNk]
      exact finrank_admissibleDirections_high k l N s T t₀ (hl.trans hkl) hl hkl hs hT (by omega)



/-- At order zero no actual coordinate direction is admissible, so the
full asymptotic-data image is zero as well. -/
theorem finrank_coordinateDataSpace_zero (k l : ℕ) (s T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀) :
    Module.finrank ℝ (coordinateDataSpace k l 0 s T t₀ (hl.trans hkl) hl hs hT) = 0 := by
  let Q := (fullDataMap k l 0 s T t₀ (hl.trans hkl).ne' hl.ne' hs hT).comp
    (coordinateMap k l 0 s T t₀ (hl.trans hkl) hl hs hT)
  have hle := Q.finrank_range_le
  change Module.finrank ℝ (coordinateDataSpace k l 0 s T t₀ (hl.trans hkl) hl hs hT) ≤
    Module.finrank ℝ (admissibleDirections k l 0 s T t₀ (hl.trans hkl) hl hs hT) at hle
  rw [finrank_admissibleDirections_low k l 0 s T t₀ (hl.trans hkl) hl hkl hs hT hl] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Exact rank of the full q image at every natural order, including zero. -/
theorem finrank_coordinateDataSpace_allOrders (k l N : ℕ) (T t₀ : ℝ)
    (hl : 0 < l) (hkl : l < k) (hT : T ≤ t₀) (hTp : 0 < T)
    (hroot : (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ)) :
    let s := boundaryScale (k : ℝ) (l : ℝ) T
    let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
    Module.finrank ℝ (coordinateDataSpace k l N s T t₀ (hl.trans hkl) hl hs hT) =
      if N < l then 0 else if N < k then 2 else 4 := by
  cases N with
  | zero =>
    dsimp only
    rw [ite_eq_left hl]
    exact finrank_coordinateDataSpace_zero k l _ T t₀ hl hkl _ hT
  | succ N =>
    exact finrank_coordinateDataSpace k l (N+1) T t₀ hl hkl hT hTp (by omega) hroot

/-- The boundary root and every rank are outputs for each actual frequency
pair. No ready free-boundary or asymptotic-data package is an input. -/
theorem exists_normalized_coordinateDataRanks (k l : ℕ) (hl : 0 < l) (hkl : l < k) :
    ∃ T : ℝ, 0 < T ∧
      (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ) ∧
      let s := boundaryScale (k : ℝ) (l : ℝ) T
      let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
      ∀ N : ℕ,
        Module.finrank ℝ (coordinateDataSpace k l N s T T (hl.trans hkl) hl hs le_rfl) =
          if N < l then 0 else if N < k then 2 else 4 := by
  obtain ⟨T, hT, hroot, _⟩ := FraserSargentMinimality.exists_normalizedExteriorFBMS k l hkl hl
  exact ⟨T, hT, hroot, fun N => finrank_coordinateDataSpace_allOrders k l N T T hl hkl le_rfl hT hroot⟩

end SteklovLean.FraserSargentCoordinateDataRank

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.coordinateMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.coordinateMap_injective

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace_zero

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace_allOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.finrank_coordinateDataSpace_allOrders

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.exists_normalized_coordinateDataRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.exists_normalized_coordinateDataRanks

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.coordinateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.coordinateMap

/-- info: 'SteklovLean.FraserSargentCoordinateDataRank.coordinateDataSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentCoordinateDataRank.coordinateDataSpace
