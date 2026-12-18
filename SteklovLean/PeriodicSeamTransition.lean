module

public import SteklovLean.PhysicalCapSeamFibers
public import SteklovLean.PhysicalCapSeamOpenChart
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-! Smoothness of chart transitions forced by the exact periodic seam fibers. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.PeriodicSeamTransition
open PhysicalCapSeamMap PhysicalCapSeamInjectivity

/-- A continuous local lift preserving time and angle modulo 2*pi is locally
an angular translation. The translation is derived, not supplied. -/
theorem eventually_translation {f : Plane → Plane} {p : Plane}
    (hc : ContinuousAt f p)
    (hf : ∀ᶠ q in nhds p, (f q).1 = q.1 ∧
      ((f q).2 : AddCircle (2*Real.pi)) = q.2) :
    f =ᶠ[nhds p] (fun q => (q.1, q.2 + ((f p).2-p.2))) := by
  let δ := (f p).2-p.2
  have hp := hf.self_of_nhds
  have hd : (δ : AddCircle (2*Real.pi)) = 0 := by
    simp only [δ, AddCircle.coe_sub, hp.2, sub_self]
  have h1 : ∀ᶠ q in nhds p, (f q).2 ∈ Ioo ((f p).2-Real.pi) ((f p).2+Real.pi) :=
    (continuousAt_snd.comp hc).eventually (Ioo_mem_nhds (by dsimp only [Function.comp_def]; linarith [Real.pi_pos])
      (by dsimp only [Function.comp_def]; linarith [Real.pi_pos]))
  have h2 : ∀ᶠ q in nhds p, q.2+δ ∈ Ioo ((f p).2-Real.pi) ((f p).2+Real.pi) := by
    apply (continuousAt_snd.add_const δ).eventually
    apply Ioo_mem_nhds <;> dsimp [δ] <;> linarith [Real.pi_pos]
  filter_upwards [hf,h1,h2] with q hq hq1 hq2
  refine Prod.ext (show (f q).1 = q.1 from hq.1) ?_
  change (f q).2 = q.2+δ
  apply angle_injOn ((f p).2) hq1 hq2
  simpa only [AddCircle.coe_add, hd, add_zero] using hq.2

theorem contDiffAt_of_periodic_fibers {f : Plane → Plane} {p : Plane}
    (hc : ContinuousAt f p)
    (hf : ∀ᶠ q in nhds p, (f q).1 = q.1 ∧
      ((f q).2 : AddCircle (2*Real.pi)) = q.2) : ContDiffAt ℝ ∞ f p := by
  apply (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
  exact eventually_translation hc hf

/-- Any two actual open charts reading the same seam map have smooth transition
on their full overlap, including points on the seam and angular period changes. -/
theorem contDiffOn_transition {Z : Type*} [TopologicalSpace Z]
    {r ε : ℝ} (Φ : Domain r ε → Z)
    (hf : ∀ p q : Domain r ε, Φ p = Φ q →
      p.val.1 = q.val.1 ∧ (p.val.2 : AddCircle (2*Real.pi)) = q.val.2)
    (e f : OpenPartialHomeomorph Plane Z)
    (heD : e.source ⊆ Domain r ε) (hfD : f.source ⊆ Domain r ε)
    (he : ∀ q : Domain r ε, q.val ∈ e.source → e q.val = Φ q)
    (hg : ∀ q : Domain r ε, q.val ∈ f.source → f q.val = Φ q) :
    ContDiffOn ℝ ∞ (fun q => f.symm (e q)) (e.trans f.symm).source := by
  intro p hp
  have hcont : ContinuousAt (fun q => f.symm (e q)) p :=
    (e.trans f.symm).continuousAt hp
  apply (contDiffAt_of_periodic_fibers hcont ?_).contDiffWithinAt
  filter_upwards [(e.trans f.symm).open_source.mem_nhds hp] with q hq
  have hqe : q ∈ e.source := hq.1
  have hqf : e q ∈ f.target := hq.2
  have ht : f.symm (e q) ∈ f.source := f.mapsTo_symm hqf
  have heq : Φ ⟨f.symm (e q), hfD ht⟩ = Φ ⟨q, heD hqe⟩ := by
    rw [← hg _ ht, ← he _ hqe]
    exact f.right_inv hqf
  exact hf _ _ heq

end SteklovLean.PeriodicSeamTransition

/-- info: 'SteklovLean.PeriodicSeamTransition.contDiffOn_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PeriodicSeamTransition.contDiffOn_transition
