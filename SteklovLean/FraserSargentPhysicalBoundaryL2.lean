module

public import SteklovLean.FraserSargentAdmissibleDirections
public import SteklovLean.ConformalSmoothBoundaryL2

@[expose] public section

/-! # Actual finite boundary length and physical coordinate L2 traces -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentPhysicalBoundaryL2
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentHarmonicCoordinates FraserSargentAdmissibleDirections
open FinitePunctureConformalHarmonicity

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The original boundary circle, retained in the actual source. -/
def boundaryInclusion (T : ℝ) (θ : AddCircle (2*Real.pi)) : HalfCylinder T :=
  (⟨T, by change T ≤ T; exact le_rfl⟩, θ)

theorem boundaryInclusion_continuous (T : ℝ) : Continuous (boundaryInclusion T) :=
  continuous_const.prodMk continuous_id

theorem range_boundaryInclusion (T : ℝ) :
    range (boundaryInclusion T) = (𝓡∂ 2).boundary (HalfCylinder T) := by
  ext q
  change (∃ θ, boundaryInclusion T θ = q) ↔ (𝓡∂ 2).IsBoundaryPoint q
  rw [isBoundaryPoint_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    rfl
  · intro h
    refine ⟨q.2, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact h.symm
    · rfl

theorem isCompact_boundary (T : ℝ) : IsCompact ((𝓡∂ 2).boundary (HalfCylinder T)) := by
  rw [← range_boundaryInclusion]
  exact isCompact_range (boundaryInclusion_continuous T)

/-- Canonical length from the actual smooth induced metric. Compactness and
all chart-cover inputs are constructed, rather than supplied. -/
def boundaryMeasure (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Measure (HalfCylinder T) :=
  ConformalBoundaryMeasure.measure
    (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs)) (isCompact_boundary T)

instance boundaryMeasure_finite (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    IsFiniteMeasure (boundaryMeasure k l s T hk hl hs) :=
  ConformalBoundaryMeasure.measure_finite _ _

theorem boundaryMeasure_ae_mem (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    ∀ᵐ q ∂boundaryMeasure k l s T hk hl hs, q ∈ (𝓡∂ 2).boundary (HalfCylinder T) :=
  ConformalBoundaryMeasure.ae_mem_boundary _ _

theorem coordinate_continuous (k l : ℕ) (s T : ℝ) (i : Fin 4) :
    Continuous (coordinate k l s T i) := by
  exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
    (exteriorPosition_continuous k l s T)

theorem direction_continuous (k l : ℕ) (s T : ℝ) (a : Fin 4 → ℝ) :
    Continuous (direction k l s T a) := by
  exact (((coordinate_continuous k l s T 0).const_smul (a 0)).add
    ((coordinate_continuous k l s T 1).const_smul (a 1))).add
      ((coordinate_continuous k l s T 2).const_smul (a 2)) |>.add
      ((coordinate_continuous k l s T 3).const_smul (a 3))

theorem coordinate_memLp (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (i : Fin 4) :
    MemLp (coordinate k l s T i) 2 (boundaryMeasure k l s T hk hl hs) :=
  ConformalSmoothBoundaryL2.memLp_of_continuous _ _ (coordinate_continuous k l s T i)

theorem direction_memLp (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (a : Fin 4 → ℝ) :
    MemLp (direction k l s T a) 2 (boundaryMeasure k l s T hk hl hs) :=
  ConformalSmoothBoundaryL2.memLp_of_continuous _ _ (direction_continuous k l s T a)

def coordinateL2 (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (i : Fin 4) :
    Lp ℝ 2 (boundaryMeasure k l s T hk hl hs) :=
  (coordinate_memLp k l s T hk hl hs i).toLp (coordinate k l s T i)

def directionL2 (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (a : Fin 4 → ℝ) :
    Lp ℝ 2 (boundaryMeasure k l s T hk hl hs) :=
  (direction_memLp k l s T hk hl hs a).toLp (direction k l s T a)

/-- An L2 relation among the actual coordinates is equivalent to a literal
pointwise relation on the original compact boundary, by metric measure faithfulness. -/
theorem directionL2_eq_zero_iff (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (a : Fin 4 → ℝ) :
    directionL2 k l s T hk hl hs a = 0 ↔
      ∀ θ : AddCircle (2*Real.pi), direction k l s T a (boundaryInclusion T θ) = 0 := by
  constructor
  · intro h
    have hae : direction k l s T a =ᵐ[boundaryMeasure k l s T hk hl hs] 0 := by
      have he := (direction_memLp k l s T hk hl hs a).coeFn_toLp
      change (directionL2 k l s T hk hl hs a : HalfCylinder T → ℝ) =ᵐ[_] _ at he
      rw [h] at he
      exact he.symm.trans (Lp.coeFn_zero ℝ 2 (boundaryMeasure k l s T hk hl hs))
    have hb := ConformalBoundaryMeasure.eqOn_of_ae_eq
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk hl hs))
      (isCompact_boundary T) (direction_continuous k l s T a) continuous_zero hae
    intro θ
    exact hb (by rw [← range_boundaryInclusion]; exact mem_range_self θ)
  · intro hb
    apply Lp.ext
    filter_upwards [(direction_memLp k l s T hk hl hs a).coeFn_toLp,
      boundaryMeasure_ae_mem k l s T hk hl hs, Lp.coeFn_zero ℝ 2 (boundaryMeasure k l s T hk hl hs)] with q hq hboundary hzero
    rw [← range_boundaryInclusion] at hboundary
    obtain ⟨θ, rfl⟩ := hboundary
    exact hq.trans ((hb θ).trans hzero.symm)



/-- Actual low coordinate traces as a linear map into physical L2. -/
def lowTraceMap (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    (Fin 2 → ℝ) →ₗ[ℝ] Lp ℝ 2 (boundaryMeasure k l s T hk hl hs) where
  toFun b := b 0 • coordinateL2 k l s T hk hl hs 0 + b 1 • coordinateL2 k l s T hk hl hs 1
  map_add' b c := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r b := by
    simp [smul_add, smul_smul]

theorem lowTraceMap_eq_directionL2 (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (b : Fin 2 → ℝ) :
    lowTraceMap k l s T hk hl hs b = directionL2 k l s T hk hl hs ![b 0, b 1, 0, 0] := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (b 0 • coordinateL2 k l s T hk hl hs 0)
      (b 1 • coordinateL2 k l s T hk hl hs 1),
    Lp.coeFn_smul (b 0) (coordinateL2 k l s T hk hl hs 0),
    Lp.coeFn_smul (b 1) (coordinateL2 k l s T hk hl hs 1),
    (coordinate_memLp k l s T hk hl hs 0).coeFn_toLp,
    (coordinate_memLp k l s T hk hl hs 1).coeFn_toLp,
    (direction_memLp k l s T hk hl hs ![b 0, b 1, 0, 0]).coeFn_toLp]
    with q hadd hs0 hs1 h0 h1 hd
  change directionL2 k l s T hk hl hs ![b 0, b 1, 0, 0] q = _ at hd
  change coordinateL2 k l s T hk hl hs 0 q = _ at h0
  change coordinateL2 k l s T hk hl hs 1 q = _ at h1
  change (b 0 • coordinateL2 k l s T hk hl hs 0 + b 1 • coordinateL2 k l s T hk hl hs 1) q = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hs0, hs1]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h0, h1, hd]
  simp [direction]

theorem boundary_low_reading (k l : ℕ) (s T θ : ℝ) (b : Fin 2 → ℝ) :
    direction k l s T ![b 0, b 1, 0, 0]
      (boundaryInclusion T (θ : AddCircle (2*Real.pi))) =
      b 0 * (s*(k : ℝ)*Real.sinh ((l : ℝ)*T)*Real.cos ((l : ℝ)*θ)) +
      b 1 * (s*(k : ℝ)*Real.sinh ((l : ℝ)*T)*Real.sin ((l : ℝ)*θ)) := by
  simp [direction, coordinate, exteriorPosition, boundaryInclusion,
    FraserSargentPunctureParametrization.circlePosition_coe,
    FraserSargentParametrization.position, FraserSargentParametrization.coordinates]

theorem lowTraceMap_injective (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 < T) :
    Function.Injective (lowTraceMap k l s T hk hl.ne' hs) := by
  intro b c hbc
  have hzero : lowTraceMap k l s T hk hl.ne' hs (b-c) = 0 := by
    rw [map_sub, hbc]
    simp
  rw [lowTraceMap_eq_directionL2] at hzero
  have hb := (directionL2_eq_zero_iff k l s T hk hl.ne' hs ![(b-c) 0, (b-c) 1, 0, 0]).mp hzero
  have hamp : s*(k : ℝ)*Real.sinh ((l : ℝ)*T) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs (Nat.cast_ne_zero.mpr hk))
      (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hl) hT)).ne'
  have h0 := hb ((0 : ℝ) : AddCircle (2*Real.pi))
  rw [boundary_low_reading] at h0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h0
  have hz0 := (mul_eq_zero.mp h0).resolve_right hamp
  have hθ : (l : ℝ)*(Real.pi/(2*(l : ℝ))) = Real.pi/2 := by
    field_simp
  have h1 := hb ((Real.pi/(2*(l : ℝ)) : ℝ) : AddCircle (2*Real.pi))
  rw [boundary_low_reading, hθ] at h1
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at h1
  have hz1 := (mul_eq_zero.mp h1).resolve_right hamp
  funext i
  fin_cases i
  · exact sub_eq_zero.mp hz0
  · exact sub_eq_zero.mp hz1

theorem finrank_lowTraceMap_range (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 < T) :
    Module.finrank ℝ (LinearMap.range (lowTraceMap k l s T hk hl.ne' hs)) = 2 := by
  rw [LinearMap.finrank_range_of_inj (lowTraceMap_injective k l s T hk hl hs hT)]
  simp

end SteklovLean.FraserSargentPhysicalBoundaryL2

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryInclusion_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryInclusion_continuous

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.range_boundaryInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.range_boundaryInclusion

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.isCompact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.isCompact_boundary

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryMeasure_ae_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryMeasure_ae_mem

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.coordinate_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.coordinate_continuous

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.direction_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.direction_continuous

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.coordinate_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.coordinate_memLp

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.direction_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.direction_memLp

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.directionL2_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.directionL2_eq_zero_iff

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.lowTraceMap_eq_directionL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.lowTraceMap_eq_directionL2

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.boundary_low_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.boundary_low_reading

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.lowTraceMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.lowTraceMap_injective

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.finrank_lowTraceMap_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.finrank_lowTraceMap_range

/-- info: 'SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryMeasure_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentPhysicalBoundaryL2.boundaryMeasure_finite
