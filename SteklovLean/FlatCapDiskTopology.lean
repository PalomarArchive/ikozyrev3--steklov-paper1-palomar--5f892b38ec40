module

public import SteklovLean.FlatCapAngularQuotient

@[expose] public section

/-!
# The flat cap as a genuine compact quotient disk

The bounded polar cylinder is quotiented by the exact fibers of its polar
map. The resulting topological disk is canonically homeomorphic to the
Euclidean closed disk, so its centre is a real chart point rather than a
formal polar-coordinate boundary circle.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace SteklovLean.FlatCapDiskTopology

open FlatCapAngularQuotient

variable (c : ℝ) [Fact (0 < c)]

abbrev PolarAnnulus := Set.Icc (0 : ℝ) c × AddCircle (2 * Real.pi)
abbrev EuclideanDisk := Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) c

def polarDiskMap : PolarAnnulus c → EuclideanDisk c := fun p =>
  ⟨polarCylinderMap (p.1.1, p.2), by
    change polarCylinderMap (p.1.1, p.2) ∈
      Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) c
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖polarCircle p.1.1 p.2‖ ≤ c
    rw [polarCircle_norm_nonnegative p.1.2.1]
    exact p.1.2.2⟩

omit [Fact (0 < c)] in
theorem continuous_polarDiskMap : Continuous (polarDiskMap c) := by
  apply Continuous.subtype_mk
  exact continuous_polarCylinderMap.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

omit [Fact (0 < c)] in
theorem polarDiskMap_surjective : Function.Surjective (polarDiskMap c) := by
  intro x
  obtain ⟨r, hr, θ, hθ⟩ := polarCylinderMap_surjective_nonnegative x.1
  refine ⟨(⟨r, ⟨hr, ?_⟩⟩, θ), ?_⟩
  · have hn := polarCircle_norm_nonnegative hr θ
    change polarCircle r θ = x.1 at hθ
    rw [hθ] at hn
    rw [← hn]
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  · apply Subtype.ext
    exact hθ

omit [Fact (0 < c)] in
/-- The bounded cap identifies only the angles over radius zero. -/
theorem polarDiskMap_eq_iff (p q : PolarAnnulus c) :
    polarDiskMap c p = polarDiskMap c q ↔
      (p.1.1 = 0 ∧ q.1.1 = 0) ∨ (p.1.1 = q.1.1 ∧ p.2 = q.2) := by
  rw [Subtype.ext_iff]
  exact polarCylinderMap_eq_iff p.1.2.1 q.1.2.1 p.2 q.2

instance : CompactSpace (PolarAnnulus c) := inferInstance

omit [Fact (0 < c)] in
theorem polarDiskMap_isClosedMap : IsClosedMap (polarDiskMap c) := by
  intro s hs
  exact ((hs.isCompact.image (continuous_polarDiskMap c)).isClosed)

omit [Fact (0 < c)] in
theorem polarDiskMap_isQuotientMap : Topology.IsQuotientMap (polarDiskMap c) :=
  (polarDiskMap_isClosedMap c).isQuotientMap
    (continuous_polarDiskMap c) (polarDiskMap_surjective c)

/-- The polar cap with the zero-radius angular circle collapsed. -/
abbrev CapDisk := Quotient (Setoid.ker (polarDiskMap c))

def polarDiskContinuousMap : C(PolarAnnulus c, EuclideanDisk c) :=
  ⟨polarDiskMap c, continuous_polarDiskMap c⟩

/-- Every angular representative over the origin is the same point of the cap. -/
theorem capDisk_zero_eq (θ φ : AddCircle (2 * Real.pi)) :
    (Quotient.mk (Setoid.ker (polarDiskMap c))
      (⟨0, ⟨le_rfl, le_of_lt (Fact.out)⟩⟩, θ) : CapDisk c) =
    Quotient.mk (Setoid.ker (polarDiskMap c))
      (⟨0, ⟨le_rfl, le_of_lt (Fact.out)⟩⟩, φ) := by
  apply Quotient.sound
  exact (polarDiskMap_eq_iff c _ _).2 (Or.inl ⟨rfl, rfl⟩)

/-- The bounded polar quotient is the actual Euclidean closed disk. -/
def capDiskHomeomorph : CapDisk c ≃ₜ EuclideanDisk c :=
  Topology.IsQuotientMap.homeomorph (f := polarDiskContinuousMap c)
    (polarDiskMap_isQuotientMap c)

omit [Fact (0 < c)] in
@[simp] theorem capDiskHomeomorph_mk (p : PolarAnnulus c) :
    capDiskHomeomorph c (Quotient.mk (Setoid.ker (polarDiskMap c)) p) =
      polarDiskMap c p := rfl

end SteklovLean.FlatCapDiskTopology

/-- info: 'SteklovLean.FlatCapDiskTopology.polarDiskMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapDiskTopology.polarDiskMap_eq_iff

/-- info: 'SteklovLean.FlatCapDiskTopology.polarDiskMap_isQuotientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapDiskTopology.polarDiskMap_isQuotientMap

/-- info: 'SteklovLean.FlatCapDiskTopology.capDiskHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapDiskTopology.capDiskHomeomorph
