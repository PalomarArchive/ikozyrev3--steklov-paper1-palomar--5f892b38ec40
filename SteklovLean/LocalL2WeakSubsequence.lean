module

public import SteklovLean.HilbertWeakSubsequence
public import SteklovLean.SobolevW12
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.LocalL2WeakSubsequence

/-- The Hilbert pairing of the actual L2 classes is the integral of the
specified scalar representatives, with no pointwise identification of classes. -/
theorem pairing {X : Type*} [MeasurableSpace X] (μ : Measure X) {u v : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x*v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]

/-- Bounded squared integrals on a fixed pair region give one actual L2
weak limit and one subsequence for all L2 test functions simultaneously.
Separability is derived for restricted pair volume, not added as a hypothesis. -/
theorem on_region (V : Set (ℝ × ℝ)) (u : ℕ → ℝ × ℝ → ℝ)
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict V)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, (∫ x in V, (u n x)^2) ≤ C) :
    ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict V) ∧ (∫ x in V, (g x)^2) ≤ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v : ℝ × ℝ → ℝ, MemLp v 2 (volume.restrict V) →
        Tendsto (fun n ↦ ∫ x in V, u (φ n) x*v x) atTop (𝓝 (∫ x in V, g x*v x)) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let U := fun n ↦ (hu n).toLp (u n)
  have hnorm (n : ℕ) : ‖U n‖ ≤ Real.sqrt C := by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    simpa only [U, Lp.norm_toLp, MS.eLpNorm_toReal_sq (hu n)] using hb n
  obtain ⟨g, hg, φ, hφ, ht⟩ := HilbertWeakSubsequence.exists_limit U (Real.sqrt C) hnorm
  have hgsq : (∫ x in V, (g x)^2) ≤ C := by
    have hs := pow_le_pow_left₀ (norm_nonneg g) hg 2
    rw [Real.sq_sqrt hC, Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp g)] at hs
    exact hs
  refine ⟨g, Lp.memLp g, hgsq, φ, hφ, ?_⟩
  intro v hv
  have he := ht (hv.toLp v)
  have hleft (n : ℕ) : inner ℝ (U (φ n)) (hv.toLp v) = ∫ x in V, u (φ n) x*v x :=
    pairing (volume.restrict V) (hu (φ n)) hv
  have hright : inner ℝ g (hv.toLp v) = ∫ x in V, g x*v x := by
    simpa only [Lp.toLp_coeFn] using pairing (volume.restrict V) (Lp.memLp g) hv
  simp_rw [hleft, hright] at he
  exact he

end SteklovLean.LocalL2WeakSubsequence

/-- info: 'SteklovLean.LocalL2WeakSubsequence.pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalL2WeakSubsequence.pairing

/-- info: 'SteklovLean.LocalL2WeakSubsequence.on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalL2WeakSubsequence.on_region
