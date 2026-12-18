module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! Compactness tools for intrinsic collars. Time is restricted to the original
side before applying compactness, so no compatibility of metric continuations
on positive times is needed. These results do not construct the collar map. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace SteklovLean.CompactOneSidedCollar

abbrev OldTime := Iic (0 : ℝ)
def zeroTime : OldTime := ⟨0, by simp⟩
def strip (r : ℝ) : Set OldTime := {t | -r < (t : ℝ)}

variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M]

/-- An open neighborhood of a compact seam contains a uniform one-sided
strip, including an open neighborhood of its boundary parameters. -/
theorem exists_uniform_strip {K : Set B} (hK : IsCompact K)
    {W : Set (B × OldTime)} (hW : IsOpen W)
    (hseam : K ×ˢ {zeroTime} ⊆ W) :
    ∃ (r : ℝ) (U : Set B), 0 < r ∧ IsOpen U ∧ K ⊆ U ∧ U ×ˢ strip r ⊆ W := by
  obtain ⟨U,V,hU,hV,hKU,h0V,hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hseam
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV zeroTime (h0V (by simp))
  refine ⟨r,U,hr,hU,hKU,?_⟩
  intro p hp
  apply hUV
  refine ⟨hp.1,hrV ?_⟩
  have ht : (p.2 : ℝ) ≤ 0 := p.2.property
  have hlo : -r < (p.2 : ℝ) := hp.2
  change dist p.2 zeroTime < r
  rw [Subtype.dist_eq]
  change dist (p.2 : ℝ) 0 < r
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hlo,lt_of_le_of_lt ht hr⟩

/-- Local injectivity at the seam becomes uniform near a compact set of
boundary parameters. The only global injectivity input is at time zero. -/
theorem exists_uniform_injective_strip [T2Space M]
    {K : Set B} (hK : IsCompact K) {F : B × OldTime → M}
    (hseam : InjOn (fun x => F (x,zeroTime)) K)
    (hcont : ∀ x ∈ K, ContinuousAt F (x,zeroTime))
    (hlocal : ∀ x ∈ K, ∃ W ∈ 𝓝 (x,zeroTime), InjOn F W) :
    ∃ (r : ℝ) (U : Set B), 0 < r ∧ IsOpen U ∧ K ⊆ U ∧ InjOn F (U ×ˢ strip r) := by
  have hinj : InjOn F (K ×ˢ {zeroTime}) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩ heq
    have ht' : t = zeroTime := ht
    have hs' : s = zeroTime := hs
    subst t
    subst s
    exact Prod.ext (hseam hx hy heq) rfl
  obtain ⟨W,hW,hKW,hFW⟩ := hinj.exists_isOpen_superset
    (hK.prod isCompact_singleton)
    (by rintro ⟨x,t⟩ ⟨hx,ht⟩; have ht' : t = zeroTime := ht; subst t; exact hcont x hx)
    (by rintro ⟨x,t⟩ ⟨hx,ht⟩; have ht' : t = zeroTime := ht; subst t; exact hlocal x hx)
  obtain ⟨r,U,hr,hU,hKU,hUW⟩ := exists_uniform_strip hK hW hKW
  exact ⟨r,U,hr,hU,hKU,hFW.mono hUW⟩

omit [TopologicalSpace M] in
/-- Equality of one-sided germs along a compact seam yields one common
radius of equality. This can be used on compact overlaps of collar patches. -/
theorem exists_uniform_eq_strip {K : Set B} (hK : IsCompact K)
    {F G : B × OldTime → M}
    (hloc : ∀ x ∈ K, F =ᶠ[𝓝 (x,zeroTime)] G) :
    ∃ (r : ℝ) (U : Set B), 0 < r ∧ IsOpen U ∧ K ⊆ U ∧ EqOn F G (U ×ˢ strip r) := by
  let W : Set (B × OldTime) := interior {p | F p = G p}
  have hseam : K ×ˢ {zeroTime} ⊆ W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht' : t = zeroTime := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (hloc x hx)
  obtain ⟨r,U,hr,hU,hKU,hUW⟩ := exists_uniform_strip hK isOpen_interior hseam
  refine ⟨r,U,hr,hU,hKU,?_⟩
  intro p hp
  have he : p ∈ {q | F q = G q} := interior_subset (hUW hp)
  exact he

end SteklovLean.CompactOneSidedCollar

/-- info: 'SteklovLean.CompactOneSidedCollar.exists_uniform_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactOneSidedCollar.exists_uniform_strip

/-- info: 'SteklovLean.CompactOneSidedCollar.exists_uniform_injective_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactOneSidedCollar.exists_uniform_injective_strip

/-- info: 'SteklovLean.CompactOneSidedCollar.exists_uniform_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactOneSidedCollar.exists_uniform_eq_strip
