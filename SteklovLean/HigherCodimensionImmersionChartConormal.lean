module

public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.RiemannianGradient
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Algebra.Structures

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# The induced metric conormal in an arbitrary two-dimensional chart

The chart's first axis points inward and its second axis is tangent to the
model boundary. They need not be orthogonal for the induced metric. The
coefficients below are constructed from the actual differential of the C²
immersion. Their positivity and C¹ regularity are proved on the chart source.
No orthogonality, metric regularity, or conormal data is assumed.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.HigherCodimensionImmersionChartConormal

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The actual tangent vector corresponding to an axis of a fixed chart. -/
def axis (b : Basis (Fin 2) ℝ E) (c : M) (i : Fin 2) (p : M) : TangentSpace I p :=
  (trivializationAt E (TangentSpace I) c).symmL ℝ p (b i)

/-- The induced Gram coefficients of the actual chart axes. -/
def metricCoeff (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c : M) (i j : Fin 2) (p : M) : ℝ :=
  firstFundamentalForm F p (axis b c i p) (axis b c j p)

theorem axis_coordinates (b : Basis (Fin 2) ℝ E) (c p : M)
    (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (axis b c i p) = b i := by
  exact (trivializationAt E (TangentSpace I) c).continuousLinearMapAt_symmL hp (b i)

theorem axis_ne_zero (b : Basis (Fin 2) ℝ E) (c p : M)
    (hp : p ∈ (chartAt H c).source) (i : Fin 2) : axis (I := I) b c i p ≠ 0 := by
  intro hz
  have h := axis_coordinates (I := I) b c p hp i
  rw [hz, map_zero] at h
  exact b.ne_zero i h.symm

theorem metricCoeff_symm (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) (i j : Fin 2) : metricCoeff F b c i j p = metricCoeff F b c j i p :=
  real_inner_comm _ _

theorem metricCoeff_diag_pos (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    0 < metricCoeff F b c i i p := by
  exact pullbackInner_pos F p _ (axis_ne_zero b c p hp i)

/-- Every Gram coefficient is C¹ throughout the fixed chart source,
as a consequence of the C² immersion and the actual smooth chart frame. -/
theorem contMDiffAt_metricCoeff [IsManifold I 2 M] (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source)
    (i j : Fin 2) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (metricCoeff F b c i j) p := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let τ := trivializationAt E (TangentSpace I) c
  have hi := RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := 1) hp i
  have hj := RiemannianGradient.contMDiffAt_frame_of_mem τ b I (n := 1) hp j
  have h := RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame τ b I i j hi hj
  change ContMDiffAt I 𝓘(ℝ, ℝ) 1
    (fun q ↦ pullbackInner F q (axis b c i q) (axis b c j q)) p at h
  simp only [pullbackInner_apply] at h
  exact h

/-- Tangential correction to the negative first axis in the induced metric. -/
def correction (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ := metricCoeff F b c 0 1 p / metricCoeff F b c 1 1 p

/-- The outward, not yet normalized, metric-orthogonal vector. -/
def rawConormal (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : TangentSpace I p :=
  -axis b c 0 p + correction F b c p • axis b c 1 p

theorem rawConormal_coordinates (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (rawConormal F b c p) = -b 0 + correction F b c p • b 1 := by
  simp only [rawConormal, map_add, map_neg, map_smul, axis_coordinates b c p hp]

theorem rawConormal_ne_zero (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    rawConormal F b c p ≠ 0 := by
  intro hz
  have h := rawConormal_coordinates F b c p hp
  rw [hz, map_zero] at h
  have h0 := congrArg (fun v ↦ b.repr v 0) h
  simp at h0

theorem rawConormal_orthogonal (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (rawConormal F b c p) (axis b c 1 p) = 0 := by
  have hc := (metricCoeff_diag_pos F b c p hp 1).ne'
  simp only [rawConormal, firstFundamentalForm, map_add, map_neg, map_smul,
    inner_add_left, inner_neg_left, real_inner_smul_left]
  change -metricCoeff F b c 0 1 p +
    correction F b c p * metricCoeff F b c 1 1 p = 0
  simp [correction, hc]

/-- The squared induced length of the unnormalized metric conormal. -/
def normalEnergy (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ :=
  metricCoeff F b c 0 0 p - metricCoeff F b c 0 1 p ^ 2 / metricCoeff F b c 1 1 p

theorem rawConormal_energy (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (rawConormal F b c p) (rawConormal F b c p) =
      normalEnergy F b c p := by
  have hc := (metricCoeff_diag_pos F b c p hp 1).ne'
  simp only [rawConormal, firstFundamentalForm, map_add, map_neg, map_smul,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  change -(-metricCoeff F b c 0 0 p +
    correction F b c p * metricCoeff F b c 1 0 p) +
    (-(correction F b c p * metricCoeff F b c 0 1 p) +
      correction F b c p * (correction F b c p * metricCoeff F b c 1 1 p)) = _
  rw [metricCoeff_symm F b c p 1 0]
  unfold correction normalEnergy
  field_simp
  ring

theorem normalEnergy_pos (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalEnergy F b c p := by
  rw [← rawConormal_energy F b c p hp]
  exact pullbackInner_pos F p _ (rawConormal_ne_zero F b c p hp)

/-- Normalization supplied by the strictly positive induced normal energy. -/
def normalScale (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ := (Real.sqrt (normalEnergy F b c p))⁻¹

theorem normalScale_pos (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalScale F b c p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (normalEnergy_pos F b c p hp))

/-- The actual unit metric conormal, directed toward decreasing first coordinate. -/
def conormal (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : TangentSpace I p := normalScale F b c p • rawConormal F b c p

/-- The two coefficients to be used with the actual coordinate derivative traces. -/
def conormalCoeff (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c : M) (i : Fin 2) (p : M) : ℝ :=
  if i = 0 then -normalScale F b c p else normalScale F b c p * correction F b c p

theorem conormal_eq_coefficients (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) :
    conormal F b c p = conormalCoeff F b c 0 p • axis b c 0 p +
      conormalCoeff F b c 1 p • axis b c 1 p := by
  simp [conormal, rawConormal, conormalCoeff, smul_add, mul_smul]

theorem conormal_coordinates (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (conormal F b c p)) i = conormalCoeff F b c i p := by
  rw [conormal_eq_coefficients]
  simp only [map_add, map_smul, axis_coordinates b c p hp]
  fin_cases i <;> simp

theorem conormal_outward (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    b.repr ((trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (conormal F b c p)) 0 < 0 := by
  rw [conormal_coordinates F b c p hp]
  simpa [conormalCoeff] using normalScale_pos F b c p hp

theorem conormal_unit (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (conormal F b c p) (conormal F b c p) = 1 := by
  have hE := normalEnergy_pos F b c p hp
  have hs := (Real.sqrt_pos.mpr hE).ne'
  simp only [conormal, firstFundamentalForm, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  change normalScale F b c p * (normalScale F b c p *
    firstFundamentalForm F p (rawConormal F b c p) (rawConormal F b c p)) = 1
  rw [rawConormal_energy F b c p hp, normalScale]
  field_simp
  exact (Real.sq_sqrt hE.le).symm

theorem conormal_orthogonal (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (conormal F b c p) (axis b c 1 p) = 0 := by
  change inner ℝ (ambientDifferential F p (normalScale F b c p • rawConormal F b c p))
    (ambientDifferential F p (axis b c 1 p)) = 0
  rw [map_smul, real_inner_smul_left]
  change normalScale F b c p *
    firstFundamentalForm F p (rawConormal F b c p) (axis b c 1 p) = 0
  rw [rawConormal_orthogonal F b c p hp, mul_zero]

/-- Orthogonality holds for every vector in the model boundary hyperplane,
not just the chosen tangential basis vector. -/
theorem conormal_orthogonal_tangent (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source)
    (v : E) (hv : b.repr v 0 = 0) :
    firstFundamentalForm F p (conormal F b c p)
      ((trivializationAt E (TangentSpace I) c).symmL ℝ p v) = 0 := by
  have he : v = b.repr v 1 • b 1 := by
    simpa only [Fin.sum_univ_two, hv, zero_smul, zero_add] using (b.sum_repr v).symm
  rw [he, map_smul]
  change inner ℝ (ambientDifferential F p (conormal F b c p))
    (ambientDifferential F p (b.repr v 1 • axis b c 1 p)) = 0
  rw [map_smul, real_inner_smul_right]
  change b.repr v 1 * firstFundamentalForm F p (conormal F b c p) (axis b c 1 p) = 0
  rw [conormal_orthogonal F b c p hp, mul_zero]

/-- Evaluation of an actual covector on the constructed unit conormal.
This identifies which coefficients multiply the two coordinate derivative readings. -/
theorem covector_conormal (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (ℓ : TangentSpace I p →ₗ[ℝ] ℝ) :
    ℓ (conormal F b c p) = conormalCoeff F b c 0 p * ℓ (axis b c 0 p) +
      conormalCoeff F b c 1 p * ℓ (axis b c 1 p) := by
  rw [conormal_eq_coefficients, map_add, map_smul, map_smul]
  rfl

variable [IsManifold I 2 M]

theorem contMDiffAt_correction (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (correction F b c) p :=
  (contMDiffAt_metricCoeff F b c p hp 0 1).div₀
    (contMDiffAt_metricCoeff F b c p hp 1 1) (metricCoeff_diag_pos F b c p hp 1).ne'

theorem contMDiffAt_normalEnergy (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (normalEnergy F b c) p := by
  have h01 := contMDiffAt_metricCoeff F b c p hp 0 1
  have h11 := contMDiffAt_metricCoeff F b c p hp 1 1
  have h := (contMDiffAt_metricCoeff F b c p hp 0 0).sub
    ((h01.mul h01).div₀ h11 (metricCoeff_diag_pos F b c p hp 1).ne')
  simp only [Pi.div_apply, Pi.mul_apply] at h
  unfold normalEnergy
  simp only [pow_two]
  exact h

theorem contMDiffAt_normalScale (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (normalScale F b c) p := by
  have hE := normalEnergy_pos F b c p hp
  have hs := (Real.contDiffAt_sqrt (n := 1) hE.ne').contMDiffAt.comp p
    (contMDiffAt_normalEnergy F b c p hp)
  exact hs.inv₀ (Real.sqrt_pos.mpr hE).ne'

/-- The two metric conormal coefficients are C¹ from the original C² immersion,
with no C³ immersion or separate coefficient regularity assumption. -/
theorem contMDiffAt_conormalCoeff (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (conormalCoeff F b c i) p := by
  fin_cases i
  · change ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun q ↦ -normalScale F b c q) p
    exact (contMDiffAt_normalScale F b c p hp).neg
  · change ContMDiffAt I 𝓘(ℝ, ℝ) 1
      (fun q ↦ normalScale F b c q * correction F b c q) p
    exact (contMDiffAt_normalScale F b c p hp).mul (contMDiffAt_correction F b c p hp)

/-- A common coefficient bound on any compact part of the physical chart source.
The bound is selected from the geometry, before any input scalar or trace. -/
theorem exists_bound_conormalCoeff (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c : M) {S : Set M} (hS : IsCompact S)
    (hSsource : S ⊆ (chartAt H c).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ S, ∀ i : Fin 2, ‖conormalCoeff F b c i p‖ ≤ B := by
  have hc (i : Fin 2) : ContinuousOn (conormalCoeff F b c i) S :=
    fun p hp ↦ (contMDiffAt_conormalCoeff F b c p (hSsource hp) i).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn (hc 0)
  obtain ⟨B1, hB1⟩ := hS.exists_bound_of_continuousOn (hc 1)
  refine ⟨max 0 (max B0 B1), le_max_left _ _, ?_⟩
  intro p hp i
  fin_cases i
  · exact (hB0 p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB1 p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

end SteklovLean.HigherCodimensionImmersionChartConormal

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.axis

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.axis_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.axis_coordinates

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.axis_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.axis_ne_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff_symm

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff_diag_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.metricCoeff_diag_pos

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_metricCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_metricCoeff

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.correction

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_coordinates

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_ne_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_orthogonal

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.normalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.normalEnergy

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.rawConormal_energy

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.normalEnergy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.normalEnergy_pos

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.normalScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.normalScale

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.normalScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.normalScale_pos

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormalCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormalCoeff

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_eq_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_eq_coefficients

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_coordinates

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_outward

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_unit

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_orthogonal

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.conormal_orthogonal_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.conormal_orthogonal_tangent

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.covector_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.covector_conormal

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_correction

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_normalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_normalEnergy

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_normalScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_normalScale

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_conormalCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.contMDiffAt_conormalCoeff

/-- info: 'SteklovLean.HigherCodimensionImmersionChartConormal.exists_bound_conormalCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionChartConormal.exists_bound_conormalCoeff

end AxiomCheck
