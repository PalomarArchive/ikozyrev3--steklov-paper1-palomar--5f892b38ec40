module

public import SteklovLean.WeakDeriv

@[expose] public section

/-!
# Extending cutoff weak identities to a larger test domain

Only the support of the cutoff intersected with the larger test domain must lie
in the original domain. Applying the original identity to cutoff times test
therefore permits localization near a physical boundary, without requiring the
cutoff to vanish on that boundary. All pairings below are genuinely integrable.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal

namespace SteklovLean.WeakCutoffDomainExtension

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasureOnCompacts ν]

/-- A cutoff extends a local first weak identity to a larger test domain
when its support meets that domain only inside the original one. The global
L² assumptions refer to the same measure as both weak identities. -/
theorem weakLine_mul_on_of_support {f g ψ : E → ℝ} {v : E} {V U : Set E}
    (H : HasWeakLineDerivAtOn ν f g v V) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ∩ U ⊆ V) :
    HasWeakLineDerivAtOnLocallyL2 ν (fun x ↦ ψ x * f x)
      (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) v U := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    have htest : tsupport (fun x ↦ ψ x * φ x) ⊆ V := by
      intro x hx
      exact hs ⟨tsupport_mul_subset_left hx, hφU (tsupport_mul_subset_right hx)⟩
    have hderψ := EuclideanClosable.contDiff_fderiv_apply hψ v
    have hderφ := EuclideanClosable.contDiff_fderiv_apply hφ v
    have hint1 : Integrable (fun x ↦ ψ x * f x * fderiv ℝ φ x v) ν := by
      have h := MemLp.integrable_mul (p := 2) (q := 2) hf
        ((hψ.continuous.mul hderφ.continuous).memLp_of_hasCompactSupport
          (EuclideanClosable.hasCompactSupport_fderiv_apply hφc v).mul_left)
      convert h using 1
      funext x
      simp only [Pi.mul_apply]
      ring
    have hint2 : Integrable (fun x ↦ f x * fderiv ℝ ψ x v * φ x) ν := by
      have h := MemLp.integrable_mul (p := 2) (q := 2) hf
        ((hderψ.continuous.mul hφ.continuous).memLp_of_hasCompactSupport hφc.mul_left)
      convert h using 1
      funext x
      simp only [Pi.mul_apply]
      ring
    have hint3 : Integrable (fun x ↦ ψ x * g x * φ x) ν := by
      have h := MemLp.integrable_mul (p := 2) (q := 2) hg
        ((hψ.continuous.mul hφ.continuous).memLp_of_hasCompactSupport hφc.mul_left)
      convert h using 1
      funext x
      simp only [Pi.mul_apply]
      ring
    have hprod (x : E) : fderiv ℝ (fun y ↦ ψ y * φ y) x v =
        ψ x * fderiv ℝ φ x v + fderiv ℝ ψ x v * φ x := by
      have h := ((hψ.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (ψ * φ) x v = _
      simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) h
    have hleft : (∫ x, f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v ∂ν) =
        (∫ x, ψ x * f x * fderiv ℝ φ x v ∂ν) +
          ∫ x, f x * fderiv ℝ ψ x v * φ x ∂ν := by
      rw [← integral_add hint1 hint2]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by dsimp only; rw [hprod]; ring
    have hright : (∫ x, (ψ x * g x + f x * fderiv ℝ ψ x v) * φ x ∂ν) =
        (∫ x, ψ x * g x * φ x ∂ν) + ∫ x, f x * fderiv ℝ ψ x v * φ x ∂ν := by
      rw [← integral_add hint3 hint2]
      apply integral_congr_ae
      exact .of_forall fun _ ↦ by ring
    have hweak := H (fun x ↦ ψ x * φ x) (hψ.mul hφ) hφc.mul_left htest
    rw [hleft] at hweak
    have hr : (∫ x, g x * (ψ x * φ x) ∂ν) = ∫ x, ψ x * g x * φ x ∂ν := by
      apply integral_congr_ae
      exact .of_forall fun _ ↦ by ring
    rw [hr] at hweak
    rw [hright]
    linarith
  · intro K hK _
    have h0 := memLp_mul_continuous_restrict_compact (hf.restrict K) hK hψ.continuous
    have h1 := memLp_mul_continuous_restrict_compact (hg.restrict K) hK hψ.continuous
    have h2 := memLp_mul_continuous_restrict_compact (hf.restrict K) hK
      (EuclideanClosable.contDiff_fderiv_apply hψ v).continuous
    refine ⟨h0, h1.add ?_⟩
    simpa only [mul_comm] using h2

/-- Local-`L²` version of `weakLine_mul_on_of_support`.  The cutoff may meet
the boundary of the larger test domain; only its support inside that domain
must stay where the original weak graph is known. -/
theorem weakLine_mul_on_of_support_locallyL2
    {f g ψ : E → ℝ} {v : E} {V U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 ν f g v V)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ∩ U ⊆ V) :
    HasWeakLineDerivAtOnLocallyL2 ν (fun x ↦ ψ x * f x)
      (fun x ↦ ψ x * g x + f x * fderiv ℝ ψ x v) v U := by
  have hsupport_deriv : tsupport (fun x ↦ fderiv ℝ ψ x v) ⊆ tsupport ψ :=
    EuclideanClosable.tsupport_fderiv_apply_subset v
  have hmul_mem (a q : E → ℝ) (ha : Continuous a)
      (haψ : tsupport a ⊆ tsupport ψ)
      (hq : ∀ (K : Set E), IsCompact K → K ⊆ V → MemLp q 2 (ν.restrict K)) :
      ∀ (K : Set E), IsCompact K → K ⊆ U →
        MemLp (fun x ↦ a x * q x) 2 (ν.restrict K) := by
    intro K hK hKU
    let S := K ∩ tsupport ψ
    have hS : IsCompact S := hK.inter_right hψc.isClosed
    have hSV : S ⊆ V := fun x hx ↦ hs ⟨hx.2, hKU hx.1⟩
    have hlocal : MemLp (fun x ↦ a x * q x) 2 (ν.restrict S) :=
      memLp_mul_continuous_restrict_compact (hq S hS hSV) hS ha
    have hind : MemLp (S.indicator (fun x ↦ a x * q x)) 2 ν :=
      (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr hlocal
    apply (memLp_congr_ae ?_).mp (hind.restrict K)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS]
      have hxψ : x ∉ tsupport ψ := fun hx ↦ hxS ⟨hxK, hx⟩
      have hxa : x ∉ tsupport a := fun hxa ↦ hxψ (haψ hxa)
      rw [image_eq_zero_of_notMem_tsupport hxa, zero_mul]
  have hfLocal (K : Set E) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp f 2 (ν.restrict K) := (H.2 K hK hKV).1
  have hgLocal (K : Set E) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp g 2 (ν.restrict K) := (H.2 K hK hKV).2
  have hbase (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (fun x ↦ ψ x * f x) 2 (ν.restrict K) :=
    hmul_mem ψ f hψ.continuous Subset.rfl hfLocal K hK hKU
  have hmain (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (fun x ↦ ψ x * g x) 2 (ν.restrict K) :=
    hmul_mem ψ g hψ.continuous Subset.rfl hgLocal K hK hKU
  have hcross (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp (fun x ↦ f x * fderiv ℝ ψ x v) 2 (ν.restrict K) := by
    have h := hmul_mem (fun x ↦ fderiv ℝ ψ x v) f
      (EuclideanClosable.contDiff_fderiv_apply hψ v).continuous
      hsupport_deriv hfLocal K hK hKU
    simpa only [mul_comm] using h
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφU
    have htest : tsupport (fun x ↦ ψ x * φ x) ⊆ V := by
      intro x hx
      exact hs ⟨tsupport_mul_subset_left hx, hφU (tsupport_mul_subset_right hx)⟩
    have hA := integrable_mul_fderiv_test_of_memLp_restrict v
      (hbase (tsupport φ) hφc hφU) hφ hφc Subset.rfl
    have hB := integrable_mul_test_of_memLp_restrict
      (hcross (tsupport φ) hφc hφU) hφ.continuous hφc Subset.rfl
    have hC := integrable_mul_test_of_memLp_restrict
      (hmain (tsupport φ) hφc hφU) hφ.continuous hφc Subset.rfl
    have hprod (x : E) : fderiv ℝ (fun y ↦ ψ y * φ y) x v =
        ψ x * fderiv ℝ φ x v + fderiv ℝ ψ x v * φ x := by
      have h := ((hψ.differentiable (by simp) x).hasFDerivAt.mul
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv
      change fderiv ℝ (ψ * φ) x v = _
      simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) h
    have hweak := H.1 (fun x ↦ ψ x * φ x) (hψ.mul hφ) hφc.mul_left htest
    rw [show (∫ x, f x * fderiv ℝ (fun y ↦ ψ y * φ y) x v ∂ν) =
        (∫ x, (ψ x * f x) * fderiv ℝ φ x v ∂ν) +
          ∫ x, (f x * fderiv ℝ ψ x v) * φ x ∂ν by
      rw [← integral_add hA hB]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only
        rw [hprod]
        ring)] at hweak
    rw [show (∫ x, g x * (ψ x * φ x) ∂ν) =
        ∫ x, (ψ x * g x) * φ x ∂ν by
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)] at hweak
    rw [show (∫ x, (ψ x * g x + f x * fderiv ℝ ψ x v) * φ x ∂ν) =
        (∫ x, (ψ x * g x) * φ x ∂ν) +
          ∫ x, (f x * fderiv ℝ ψ x v) * φ x ∂ν by
      rw [← integral_add hC hB]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)]
    linarith
  · intro K hK hKU
    exact ⟨hbase K hK hKU, (hmain K hK hKU).add (hcross K hK hKU)⟩

/-- Both ordered weak derivatives extend to the larger test domain, with
all four second-order Leibniz terms. No mixed-derivative symmetry is assumed. -/
theorem weakSecond_mul_on_of_support {f gv gw h ψ : E → ℝ} {v w : E} {V U : Set E}
    (Hvw : HasWeakSecondLineDerivAtOn ν f gv h v w V)
    (Hw : HasWeakLineDerivAtOn ν f gw w V)
    (hf : MemLp f 2 ν) (hgv : MemLp gv 2 ν) (hgw : MemLp gw 2 ν) (hh : MemLp h 2 ν)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ∩ U ⊆ V) :
    HasWeakSecondLineDerivAtOnLocallyL2 ν (fun x ↦ ψ x * f x)
      (fun x ↦ ψ x * gv x + f x * fderiv ℝ ψ x v)
      (fun x ↦ ψ x * h x + gv x * fderiv ℝ ψ x w + gw x * fderiv ℝ ψ x v +
        f x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x w) v w U := by
  have hDψ := EuclideanClosable.contDiff_fderiv_apply hψ v
  have hDs : tsupport (fun x ↦ fderiv ℝ ψ x v) ∩ U ⊆ V := by
    intro x hx
    exact hs ⟨EuclideanClosable.tsupport_fderiv_apply_subset v hx.1, hx.2⟩
  have Hfirst := weakLine_mul_on_of_support Hvw.1 hf hgv hψ hs
  have Hleft := weakLine_mul_on_of_support Hvw.2 hgv hh hψ hs
  have Hright := weakLine_mul_on_of_support Hw hf hgw hDψ hDs
  have Hsecond := Hleft.add Hright
  refine ⟨⟨Hfirst.1, ?_⟩, ?_⟩
  · simpa only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
      using Hsecond.1
  · intro K hK hKU
    refine ⟨(Hfirst.2 K hK hKU).1, (Hfirst.2 K hK hKU).2, ?_⟩
    simpa only [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
      using (Hsecond.2 K hK hKU).2

/-- info: 'SteklovLean.WeakCutoffDomainExtension.weakLine_mul_on_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakLine_mul_on_of_support

/-- info: 'SteklovLean.WeakCutoffDomainExtension.weakLine_mul_on_of_support_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakLine_mul_on_of_support_locallyL2

/-- info: 'SteklovLean.WeakCutoffDomainExtension.weakSecond_mul_on_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakSecond_mul_on_of_support

end SteklovLean.WeakCutoffDomainExtension
