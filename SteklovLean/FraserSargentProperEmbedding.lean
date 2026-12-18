module

public import SteklovLean.FraserSargentPunctureParametrization
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

/-! # The entire Fraser–Sargent exterior half-cylinder is properly embedded

Compact preimages are proved from the actual ambient radius, rather than
supplied as geometric hypotheses. The initial circle is retained in the domain.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology
open scoped RealInnerProductSpace
namespace SteklovLean.FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentPunctureParametrization

/-- An explicit coercive bound from the actual radius formula. -/
theorem time_le_norm_position (k l s t θ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (ht : 0 ≤ t) :
    t ≤ ‖position k l s t θ‖ / (|s*k| *l) := by
  have hsinh : 0 ≤ Real.sinh (l*t) := Real.sinh_nonneg_iff.mpr (mul_nonneg hl.le ht)
  have hformula := position_squared_norm k l s t θ
  rw [real_inner_self_eq_norm_sq] at hformula
  have hrest : 0 ≤ s^2 * (l^2 * Real.cosh (k*t)^2) := by positivity
  have hsquared : (|s*k| *Real.sinh (l*t))^2 ≤ ‖position k l s t θ‖^2 := by
    rw [mul_pow, sq_abs]
    nlinarith
  have hrad : |s*k| *Real.sinh (l*t) ≤ ‖position k l s t θ‖ := by
    have hnonneg := mul_nonneg (abs_nonneg (s*k)) hsinh
    nlinarith [norm_nonneg (position k l s t θ)]
  have hlinear : |s*k| *l*t ≤ ‖position k l s t θ‖ := by
    have h := mul_le_mul_of_nonneg_left
      (Real.self_le_sinh_iff.mpr (mul_nonneg hl.le ht)) (abs_nonneg (s*k))
    nlinarith
  have hden : 0 < |s*k| *l := mul_pos (abs_pos.mpr (mul_ne_zero hs hk.ne')) hl
  apply (le_div_iff₀ hden).mpr
  nlinarith

abbrev HalfCylinder (T : ℝ) := Set.Ici T × AddCircle (2*Real.pi)

/-- The source includes the article's initial boundary circle t=T. -/
def exteriorPosition (k l : ℕ) (s T : ℝ) (q : HalfCylinder T) : Ambient :=
  circlePosition k l s q.1.1 q.2

theorem exteriorPosition_continuous (k l : ℕ) (s T : ℝ) :
    Continuous (exteriorPosition k l s T) := by
  have hcoord : Continuous (fun q : HalfCylinder T ↦ ((q.1 : ℝ), q.2)) :=
    (continuous_subtype_val.comp (continuous_fst : Continuous
      (fun q : HalfCylinder T ↦ q.1))).prodMk continuous_snd
  change Continuous ((fun q : ℝ × AddCircle (2*Real.pi) ↦ circlePosition k l s q.1 q.2) ∘
    (fun q : HalfCylinder T ↦ ((q.1 : ℝ), q.2)))
  exact (circlePosition_continuous k l s).comp hcoord

/-- All bounded time segments of the quotient half-cylinder are compact. -/
theorem isCompact_time_truncation (T U : ℝ) :
    IsCompact {q : HalfCylinder T | (q.1 : ℝ) ≤ U} := by
  have he : IsClosedEmbedding
      (fun q : HalfCylinder T ↦ ((q.1 : ℝ), q.2)) :=
    (isClosed_Ici.isClosedEmbedding_subtypeVal).prodMap
      (Homeomorph.refl (AddCircle (2*Real.pi))).isClosedEmbedding
  have hc := he.isProperMap.isCompact_preimage
    ((isCompact_Icc (a := T) (b := U)).prod (isCompact_univ :
      IsCompact (Set.univ : Set (AddCircle (2*Real.pi)))))
  convert hc using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  exact ⟨fun h ↦ ⟨q.1.2, h⟩, fun h ↦ h.2⟩

/-- Literal compact-preimage theorem for the entire half-cylinder position. -/
theorem isCompact_preimage_exteriorPosition (k l : ℕ) (s T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 ≤ T)
    (K : Set Ambient) (hK : IsCompact K) :
    IsCompact (exteriorPosition k l s T ⁻¹' K) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hbound : exteriorPosition k l s T ⁻¹' K ⊆
      {q : HalfCylinder T | (q.1 : ℝ) ≤ B / (|s*(k : ℝ)| *(l : ℝ))} := by
    intro q hq
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective
      (AddSubgroup.zmultiples (2*Real.pi)) q.2
    have hpos : exteriorPosition k l s T q = position (k : ℝ) (l : ℝ) s q.1.1 θ := by
      unfold exteriorPosition
      rw [← hθ]
      exact circlePosition_coe k l s _ θ
    have ht := time_le_norm_position (k : ℝ) (l : ℝ) s q.1.1 θ
      (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hl) hs (hT.trans q.1.2)
    have hnorm := hB _ hq
    rw [hpos] at hnorm
    exact ht.trans (div_le_div_of_nonneg_right hnorm (by positivity))
  exact (isCompact_time_truncation T _).of_isClosed_subset
    (hK.isClosed.preimage (exteriorPosition_continuous k l s T)) hbound

/-- Properness requires no coprimality; a multiple cover is still proper. -/
theorem exteriorPosition_isProperMap (k l : ℕ) (s T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 ≤ T) :
    IsProperMap (exteriorPosition k l s T) := by
  exact isProperMap_iff_isCompact_preimage.mpr
    ⟨exteriorPosition_continuous k l s T,
      fun {_} hK ↦ isCompact_preimage_exteriorPosition k l s T hk hl hs hT _ hK⟩

/-- Coprimality yields actual closed topological embedding, including the
boundary, once the independently proved properness is combined with injectivity. -/
theorem exteriorPosition_isClosedEmbedding (k l : ℕ) (s T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 < T) (hcop : k.Coprime l) :
    IsClosedEmbedding (exteriorPosition k l s T) := by
  have hproper := exteriorPosition_isProperMap k l s T hk hl hs hT.le
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    hproper.continuous ?_ hproper.isClosedMap
  intro q r hqr
  have hq : ((q.1 : ℝ), q.2) ∈ {q : ℝ × AddCircle (2*Real.pi) | 0 < q.1} :=
    hT.trans_le q.1.2
  have hr : ((r.1 : ℝ), r.2) ∈ {q : ℝ × AddCircle (2*Real.pi) | 0 < q.1} :=
    hT.trans_le r.1.2
  have hpair : ((q.1 : ℝ), q.2) = ((r.1 : ℝ), r.2) :=
    circlePosition_injective_positive k l s hk hl hs hcop hq hr hqr
  have hfirst : q.1 = r.1 := Subtype.ext (congrArg (fun x : ℝ × AddCircle (2*Real.pi) ↦ x.1) hpair)
  have hsecond : q.2 = r.2 := congrArg (fun x : ℝ × AddCircle (2*Real.pi) ↦ x.2) hpair
  exact Prod.ext hfirst hsecond

/-- The proper embedded source is genuinely homeomorphic to its literal
ambient image, with the subspace topology inherited from Euclidean four-space. -/
def exteriorHomeomorph (k l : ℕ) (s T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 < T) (hcop : k.Coprime l) :
    HalfCylinder T ≃ₜ Set.range (exteriorPosition k l s T) :=
  (exteriorPosition_isClosedEmbedding k l s T hk hl hs hT hcop).isEmbedding.toHomeomorph

theorem exteriorHomeomorph_apply (k l : ℕ) (s T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : 0 < T) (hcop : k.Coprime l)
    (q : HalfCylinder T) :
    (exteriorHomeomorph k l s T hk hl hs hT hcop q : Ambient) =
      exteriorPosition k l s T q := rfl

/-- The entire normalized quotient source lies outside the sphere and its
sphere preimage is exactly the original initial circle. -/
theorem exteriorPosition_exterior_sphere (k l : ℕ) (T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T) (q : HalfCylinder T) :
    1 ≤ ‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ ∧
      (‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ = 1 ↔
        (q.1 : ℝ) = T) := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk'_surjective
    (AddSubgroup.zmultiples (2*Real.pi)) q.2
  have hpos : exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q =
      position (k : ℝ) (l : ℝ) (boundaryScale (k : ℝ) (l : ℝ) T) q.1.1 θ := by
    unfold exteriorPosition
    rw [← hθ]
    exact circlePosition_coe k l _ _ θ
  rw [hpos]
  exact FraserSargentBoundaryRoot.exterior_position_and_sphere_iff
    (k : ℝ) (l : ℝ) T q.1.1 θ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hl) hT q.1.2

/-- The article's normalized exterior half-annulus has a constructed
boundary height, properness and genuine global embedding. No geometric
conclusion or ready root is supplied as an input. Smooth manifold/tensor
assembly remains a separate obligation. -/
theorem exists_normalized_proper_exterior_embedding (k l : ℕ)
    (hkl : l < k) (hl : 0 < l) (hcop : k.Coprime l) :
    ∃ T : ℝ, 0 < T ∧ (k : ℝ) * Real.tanh ((l : ℝ)*T) * Real.tanh ((k : ℝ)*T) = (l : ℝ) ∧
      IsProperMap (exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T) ∧
      IsClosedEmbedding (exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T) ∧
      ∀ q : HalfCylinder T,
        1 ≤ ‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ ∧
          (‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ = 1 ↔
            (q.1 : ℝ) = T) := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ :=
    FraserSargentBoundaryRoot.existsUnique_positive_boundary_root (k : ℝ) (l : ℝ)
      (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl)
  have hs := (boundaryScale_pos (k : ℝ) (l : ℝ) T (Nat.cast_ne_zero.mpr hl.ne')).ne'
  have hk := hl.trans hkl
  exact ⟨T, hT, hroot,
    exteriorPosition_isProperMap k l _ T hk hl hs hT.le,
    exteriorPosition_isClosedEmbedding k l _ T hk hl hs hT hcop,
    exteriorPosition_exterior_sphere k l T hk hl hT⟩

end SteklovLean.FraserSargentProperEmbedding

/-- info: 'SteklovLean.FraserSargentProperEmbedding.time_le_norm_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.time_le_norm_position

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorPosition_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorPosition_continuous

/-- info: 'SteklovLean.FraserSargentProperEmbedding.isCompact_time_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.isCompact_time_truncation

/-- info: 'SteklovLean.FraserSargentProperEmbedding.isCompact_preimage_exteriorPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.isCompact_preimage_exteriorPosition

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorPosition_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorPosition_isProperMap

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorPosition_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorPosition_isClosedEmbedding

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorHomeomorph

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorHomeomorph_apply

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exteriorPosition_exterior_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exteriorPosition_exterior_sphere

/-- info: 'SteklovLean.FraserSargentProperEmbedding.exists_normalized_proper_exterior_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentProperEmbedding.exists_normalized_proper_exterior_embedding
