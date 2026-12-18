module

public import SteklovLean.PhysicalCapSeamInjectivity

@[expose] public section

/-! # Compact two-sided seam rectangles are genuinely embedded -/
noncomputable section
set_option autoImplicit false
open Set
namespace SteklovLean.PhysicalCapSeamClosedEmbedding
open PhysicalCapSeamMap

abbrev Window (r ε s : ℝ) := Icc (-r/2) (ε/2) × Icc (s-Real.pi/2) (s+Real.pi/2)

def windowInclusion {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (s : ℝ)
    (p : Window r ε s) : Domain r ε :=
  ⟨(p.1.val,p.2.val),⟨⟨by linarith [p.1.property.1],by linarith [p.1.property.2]⟩,mem_univ _⟩⟩

theorem continuous_windowInclusion {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (s : ℝ) :
    Continuous (windowInclusion hr hε s) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- A continuous seam map, proved injective on each short angular window,
embeds a compact rectangle crossing the seam as a closed subspace. Thus its
inverse on this exact image is continuous, not merely a set-theoretic inverse. -/
theorem closedEmbedding_window {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (s : ℝ)
    (Φ : C(Domain r ε,Z))
    (hi : InjOn Φ {q | q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi)}) :
    Topology.IsClosedEmbedding (fun p : Window r ε s => Φ (windowInclusion hr hε s p)) := by
  apply (Φ.continuous.comp (continuous_windowInclusion hr hε s)).isClosedEmbedding
  have hm (p : Window r ε s) : (windowInclusion hr hε s p).val.2 ∈
      Ioo (s-Real.pi) (s+Real.pi) := by
    change p.2.val ∈ Ioo (s-Real.pi) (s+Real.pi)
    constructor <;> linarith [p.2.property.1,p.2.property.2,Real.pi_pos]
  intro p q hpq
  have h := congrArg Subtype.val (hi (hm p) (hm q) hpq)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
end SteklovLean.PhysicalCapSeamClosedEmbedding

/-- info: 'SteklovLean.PhysicalCapSeamClosedEmbedding.closedEmbedding_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapSeamClosedEmbedding.closedEmbedding_window
