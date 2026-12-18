module

public import SteklovLean.WeakLineCompactChain
public import SteklovLean.WeakOpenCover

@[expose] public section

/-! Genuine physical weak derivatives and the forward intrinsic atlas H1 inclusion.
The reverse intrinsic H1 inclusion and the GPPS operator identification remain open. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ENNReal ContDiff Topology BigOperators

namespace SteklovLean.CompactWeakLineGluing
open WeakDeriv

theorem exists_cutoff_weak {f χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hl : ∀ x ∈ tsupport χ,∃ W : Set ℝ,IsOpen W ∧ x ∈ W ∧
      ∃ q : ℝ → ℝ,HasWeakLineDerivAtOnLocallyL2 volume f q 1 W) :
    ∃ v : ℝ → ℝ,MemLp (fun x ↦ χ x*f x) 2 volume ∧ MemLp v 2 volume ∧
      HasWeakLineDerivAt volume (fun x ↦ χ x*f x) v 1 ∧ tsupport v ⊆ tsupport χ := by
  classical
  have hl' : ∀ x : tsupport χ,∃ W : Set ℝ,IsOpen W ∧ x.val ∈ W ∧
      ∃ q : ℝ → ℝ,HasWeakLineDerivAtOnLocallyL2 volume f q 1 W :=
    fun x ↦ hl x.val x.property
  choose U hU hxU q hq using hl'
  obtain ⟨s,hs⟩ := hχc.elim_finite_subcover U hU (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,ℝ)
    (isClosed_tsupport χ) (fun a : s ↦ U a.val) (fun a ↦ hU a.val) (by
      intro x hx
      obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,hxa⟩)
  let σ (a : s) (x : ℝ) := ρ a x*χ x
  have hσ (a : s) : ContDiff ℝ ∞ (σ a) :=
    (contMDiff_iff_contDiff.mp (ρ a).contMDiff).mul hχ
  have hσc (a : s) : HasCompactSupport (σ a) := hχc.mul_left
  have hσU (a : s) : tsupport (σ a) ⊆ U a.val :=
    (tsupport_mul_subset_left (f := fun x ↦ ρ a x) (g := χ)).trans (hρ a)
  have hσK (a : s) : tsupport (σ a) ⊆ tsupport χ := tsupport_mul_subset_right
  let u (a : s) (x : ℝ) := σ a x*f x
  let v (a : s) (x : ℝ) := deriv (σ a) x*f x+σ a x*q a.val x
  have H (a : s) : MemLp (u a) 2 volume ∧ MemLp (v a) 2 volume ∧
      HasWeakLineDerivAt volume (u a) (v a) 1 ∧
      tsupport (u a) ∪ tsupport (v a) ⊆ tsupport (σ a) :=
    WeakLineCompactChain.localized_weak_global (hU a.val) (hq a.val) (hσ a) (hσc a) (hσU a)
  have hsum : (fun x ↦ ∑ a : s,u a x)=(fun x ↦ χ x*f x) := by
    funext x
    change (∑ a : s,(ρ a x*χ x)*f x)=χ x*f x
    rw [←Finset.sum_mul,←Finset.sum_mul]
    by_cases hx : x ∈ tsupport χ
    · have hone : (∑ a : s,ρ a x)=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [hone,one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx,mul_zero,zero_mul]
  have Hu (a : s) : HasWeakLineDerivAtOnLocallyL2 volume (u a) (v a) 1 univ :=
    ⟨fun φ hφ hφc _ ↦ (H a).2.2.1 φ hφ hφc,
      fun K _ _ ↦ ⟨(H a).1.restrict K,(H a).2.1.restrict K⟩⟩
  have Hall := HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ Hu
  have hweak : HasWeakLineDerivAt volume (fun x ↦ χ x*f x) (fun x ↦ ∑ a : s,v a x) 1 := by
    rw [hsum] at Hall
    exact fun φ hφ hφc ↦ Hall.1 φ hφ hφc (subset_univ _)
  have hvs : tsupport (fun x ↦ ∑ a : s,v a x) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hxc
    apply hx
    apply Finset.sum_eq_zero
    intro a _
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hxc (hσK a ((H a).2.2.2 (Or.inr h))))
  refine ⟨(fun x ↦ ∑ a : s,v a x),?_,?_,hweak,hvs⟩
  · rw [←hsum]
    exact memLp_finsetSum Finset.univ (fun a _ ↦ (H a).1)
  · exact memLp_finsetSum Finset.univ (fun a _ ↦ (H a).2.1)
end SteklovLean.CompactWeakLineGluing

/-- info: 'SteklovLean.CompactWeakLineGluing.exists_cutoff_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactWeakLineGluing.exists_cutoff_weak
