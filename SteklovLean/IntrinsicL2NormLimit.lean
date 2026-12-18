module

public import SteklovLean.WeakW12FieldLimits

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.IntrinsicL2NormLimit
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {F : X → Type*} [∀ x, NormedAddCommGroup (F x)]

/-- L2 convergence in varying fibres implies convergence of the intrinsic L2
norms, using only measurable scalar norms and errors. -/
theorem tendsto (f : ℕ → ∀ x, F x) (g : ∀ x, F x)
    (hf : ∀ n, MemLp (fun x ↦ ‖f n x‖) 2 μ)
    (hg : MemLp (fun x ↦ ‖g x‖) 2 μ)
    (hd : ∀ n, MemLp (fun x ↦ ‖f n x - g x‖) 2 μ)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖f n x - g x‖) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ ‖f n x‖) 2 μ).toReal)
      atTop (𝓝 (eLpNorm (fun x ↦ ‖g x‖) 2 μ).toReal) := by
  let A (n : ℕ) := (hf n).toLp (fun x ↦ ‖f n x‖)
  let B := hg.toLp (fun x ↦ ‖g x‖)
  have hb (n : ℕ) : dist (A n) B ≤ (eLpNorm (fun x ↦ ‖f n x - g x‖) 2 μ).toReal := by
    rw [Lp.dist_def]
    apply ENNReal.toReal_mono (hd n).eLpNorm_ne_top
    apply eLpNorm_mono_ae_real ((Lp.memLp (A n)).sub (Lp.memLp B)).aestronglyMeasurable
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change ‖(A n : X → ℝ) x - (B : X → ℝ) x‖ ≤ _
    rw [hx, hy]
    exact abs_norm_sub_norm_le _ _
  have hAB : Tendsto A atTop (𝓝 B) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hb ht)
  simpa only [A, B, Lp.norm_toLp] using hAB.norm

end SteklovLean.IntrinsicL2NormLimit

/-- info: 'SteklovLean.IntrinsicL2NormLimit.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IntrinsicL2NormLimit.tendsto
