module

public import SteklovLean.PlanarInteriorUniqueContinuation

@[expose] public section

/-! # Topological support under a genuine local coordinate inverse -/

noncomputable section
open Set Filter
open scoped Topology

namespace SteklovLean.LocalChartSupport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The zero-germ characterization of support transfers through continuous
local inverse maps. No global homeomorphism is required. -/
theorem mem_tsupport_iff {F : X → Y} {G : Y → X} {f : X → ℝ} {p : X}
    (hF : ContinuousAt F p) (hG : ContinuousAt G (F p))
    (hinv : (fun x ↦ G (F x)) =ᶠ[𝓝 p] id) :
    p ∈ tsupport f ↔ F p ∈ tsupport (f ∘ G) := by
  have hzero : (f =ᶠ[𝓝 p] 0) ↔ (f ∘ G =ᶠ[𝓝 (F p)] 0) := by
    constructor
    · intro hf
      have hGp : G (F p) = p := hinv.eq_of_nhds
      have hGt : Tendsto G (𝓝 (F p)) (𝓝 p) := by simpa only [hGp] using hG.tendsto
      exact hGt.eventually hf
    · intro hg
      have h := hF.tendsto.eventually hg
      filter_upwards [h, hinv] with x hx hxi
      simpa only [Function.comp_apply, hxi, id_eq, Pi.zero_apply] using hx
  have hnot : p ∉ tsupport f ↔ F p ∉ tsupport (f ∘ G) := by
    rw [notMem_tsupport_iff_eventuallyEq, notMem_tsupport_iff_eventuallyEq]
    exact hzero
  exact not_iff_not.mp hnot

/-- Openness of coordinate support gives a neighborhood in the original
support, with all coordinate maps tied to one local inverse pair. -/
theorem support_mem_nhds {S : Set X} (hS : IsOpen S) {U : Set Y} (hU : IsOpen U)
    {F : X → Y} {G : Y → X} {f : X → ℝ}
    (hF : ContinuousOn F S) (hG : ContinuousOn G U)
    (hinv : ∀ x ∈ S, G (F x) = x)
    (hopen : IsOpen (U ∩ tsupport (f ∘ G))) {p : X}
    (hp : p ∈ S) (hpU : F p ∈ U) (hps : p ∈ tsupport f) : tsupport f ∈ 𝓝 p := by
  have heq {x : X} (hx : x ∈ S) (hxU : F x ∈ U) :
      x ∈ tsupport f ↔ F x ∈ tsupport (f ∘ G) := by
    apply mem_tsupport_iff (hF.continuousAt (hS.mem_nhds hx))
      (hG.continuousAt (hU.mem_nhds hxU))
    filter_upwards [hS.mem_nhds hx] with y hy
    exact hinv y hy
  have hn := (hF.continuousAt (hS.mem_nhds hp)).preimage_mem_nhds
    (hopen.mem_nhds ⟨hpU, (heq hp hpU).mp hps⟩)
  filter_upwards [hS.mem_nhds hp, hn] with x hx hxU
  exact (heq hx hxU.1).mpr hxU.2

end SteklovLean.LocalChartSupport

/-- info: 'SteklovLean.LocalChartSupport.support_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalChartSupport.support_mem_nhds
