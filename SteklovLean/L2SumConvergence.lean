module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.L2SumConvergence
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem toLp_tendsto {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply ht.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change f n x - g x = ((hf n).toLp (f n) : X → ℝ) x - (hg.toLp g : X → ℝ) x
  rw [hx, hy]

/-- Actual scalar L2 convergence is preserved by addition; both finite input
classes are used, so no infinite extended norm is treated as a real norm. -/
theorem tendsto {f g : ℕ → X → ℝ} {a b : X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (ha : MemLp a 2 μ)
    (hg : ∀ n, MemLp (g n) 2 μ) (hb : MemLp b 2 μ)
    (htf : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - a x) 2 μ).toReal) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ (eLpNorm (fun x ↦ g n x - b x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ (f n x + g n x) - (a x + b x)) 2 μ).toReal)
      atTop (𝓝 0) := by
  have h := (toLp_tendsto μ hf ha htf).add (toLp_tendsto μ hg hb htg)
  have hd := tendsto_iff_dist_tendsto_zero.mp h
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_add ((hf n).toLp (f n)) ((hg n).toLp (g n)),
    Lp.coeFn_add (ha.toLp a) (hb.toLp b), (hf n).coeFn_toLp, (hg n).coeFn_toLp,
    ha.coeFn_toLp, hb.coeFn_toLp] with x hs ht hfx hgx hax hbx
  change (((hf n).toLp (f n) + (hg n).toLp (g n) : Lp ℝ 2 μ) : X → ℝ) x -
    ((ha.toLp a + hb.toLp b : Lp ℝ 2 μ) : X → ℝ) x = _
  rw [hs, ht]
  change (((hf n).toLp (f n) : X → ℝ) x + ((hg n).toLp (g n) : X → ℝ) x) -
    ((ha.toLp a : X → ℝ) x + (hb.toLp b : X → ℝ) x) = _
  rw [hfx, hgx, hax, hbx]

end SteklovLean.L2SumConvergence

/-- info: 'SteklovLean.L2SumConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2SumConvergence.tendsto
