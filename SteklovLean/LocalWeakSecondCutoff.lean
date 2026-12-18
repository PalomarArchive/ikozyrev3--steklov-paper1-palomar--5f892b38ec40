module

public import SteklovLean.ChartLocalH2
public import SteklovLean.WeakDerivChangeOfVariables

@[expose] public section

/-!
# Global L² jets from compactly localized weak second derivatives

The source is only weak on an open set. A smooth cutoff supported inside that
set yields genuine global weak derivatives and all global L² slots needed by
the existing nonlinear chart-change theorem.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal

namespace SteklovLean.LocalWeakSecondCutoff

open WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The actual first Leibniz reading. -/
def first (ψ f g : E → ℝ) (v : E) (x : E) : ℝ :=
  ψ x * g x + f x * fderiv ℝ ψ x v

/-- The actual ordered second reading, including both first-derivative terms. -/
def second (ψ f gv gw h : E → ℝ) (v w : E) (x : E) : ℝ :=
  ψ x * h x + gv x * fderiv ℝ ψ x w + gw x * fderiv ℝ ψ x v +
    f x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x w

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem support_of_zero_outside {f ψ : E → ℝ}
    (h : ∀ x ∉ tsupport ψ, f x = 0) : tsupport f ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro x hx
  by_contra hn
  exact hx (h x hn)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Localization confines the first reading to the cutoff support. -/
theorem tsupport_first (ψ f g : E → ℝ) (v : E) :
    tsupport (first ψ f g v) ⊆ tsupport ψ := by
  apply support_of_zero_outside
  intro x hx
  have h0 := image_eq_zero_of_notMem_tsupport hx
  have h1 : fderiv ℝ ψ x v = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ ψ y v)
    (fun h ↦ hx (EuclideanClosable.tsupport_fderiv_apply_subset v h))
  simp only [first, h0, h1, zero_mul, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The ordered second reading has the same compact support bound. -/
theorem tsupport_second (ψ f gv gw h : E → ℝ) (v w : E) :
    tsupport (second ψ f gv gw h v w) ⊆ tsupport ψ := by
  apply support_of_zero_outside
  intro x hx
  have h0 := image_eq_zero_of_notMem_tsupport hx
  have hv : fderiv ℝ ψ x v = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ ψ y v)
    (fun h ↦ hx (EuclideanClosable.tsupport_fderiv_apply_subset v h))
  have hw : fderiv ℝ ψ x w = 0 := image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ ψ y w)
    (fun h ↦ hx (EuclideanClosable.tsupport_fderiv_apply_subset w h))
  have hvw : fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x w = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) z w) (fun h ↦ hx
      (EuclideanClosable.tsupport_fderiv_apply_subset v
        (EuclideanClosable.tsupport_fderiv_apply_subset w h)))
  simp only [second, h0, hv, hw, hvw, zero_mul, mul_zero, add_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem memLp_of_supported_restrict {f : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hf : MemLp f 2 (μ.restrict K)) (hs : tsupport f ⊆ K) :
    MemLp f 2 μ := by
  have h := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hf
  have he : K.indicator f = f := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx f]
      exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))).symm
  rwa [he] at h

/-- Compact localization constructs global weak derivatives and global L²
memberships from the original compact-local weak assumptions alone. -/
theorem global_jet {f gv gw h ψ : E → ℝ} {v w : E} {U : Set E}
    (hU : IsOpen U) (H : HasWeakSecondLineDerivAtOnLocallyL2 μ f gv h v w U)
    (Hw : HasWeakLineDerivAtOnLocallyL2 μ f gw w U)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    HasWeakSecondLineDerivAt μ (fun x ↦ ψ x * f x) (first ψ f gv v)
      (second ψ f gv gw h v w) v w ∧
      MemLp (fun x ↦ ψ x * f x) 2 μ ∧ MemLp (first ψ f gv v) 2 μ ∧
        MemLp (second ψ f gv gw h v w) 2 μ := by
  have Hloc := H.mul_smooth_locallyL2 Hw hψ
  have h0 : tsupport (fun x ↦ ψ x * f x) ⊆ tsupport ψ := tsupport_mul_subset_left
  have h1 := tsupport_first ψ f gv v
  have h2 := tsupport_second ψ f gv gw h v w
  have hc0 := hψc.of_isClosed_subset (isClosed_tsupport _) h0
  have hc1 := hψc.of_isClosed_subset (isClosed_tsupport _) h1
  have hc2 := hψc.of_isClosed_subset (isClosed_tsupport _) h2
  have hglob1 := WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp
    hU (h0.trans hs) (h1.trans hs) (hc0.union hc1) Hloc.1.1
  have hglob2 := WeakDerivChangeOfVariables.HasWeakLineDerivAtOn.toGlobal_of_compact_supp
    hU (h1.trans hs) (h2.trans hs) (hc1.union hc2) Hloc.1.2
  obtain ⟨hf, hg, hh⟩ := Hloc.2 (tsupport ψ) hψc hs
  exact ⟨⟨hglob1, hglob2⟩, memLp_of_supported_restrict hψc hf h0,
    memLp_of_supported_restrict hψc hg h1, memLp_of_supported_restrict hψc hh h2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where the cutoff equals one on a neighbourhood, its first reading
retains the original weak first coefficient exactly. -/
theorem first_eq_of_eventually_one {ψ : E → ℝ} (f g : E → ℝ) (v : E) {x : E}
    (hψ : ψ =ᶠ[𝓝 x] 1) : first ψ f g v x = g x := by
  have hd : fderiv ℝ ψ x = 0 := by simpa using hψ.fderiv_eq
  simp only [first, hψ.eq_of_nhds, Pi.one_apply, hd, zero_apply,
    one_mul, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where the cutoff equals one on a neighbourhood, the second reading
retains the original ordered weak coefficient exactly. -/
theorem second_eq_of_eventually_one {ψ : E → ℝ} (f gv gw h : E → ℝ)
    (v w : E) {x : E} (hψ : ψ =ᶠ[𝓝 x] 1) : second ψ f gv gw h v w x = h x := by
  have hd : fderiv ℝ ψ x = 0 := by simpa using hψ.fderiv_eq
  have hder : (fun y ↦ fderiv ℝ ψ y v) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hψ.eventuallyEq_nhds] with y hy
    have he : fderiv ℝ ψ y = 0 := by simpa using hy.fderiv_eq
    simp only [he, zero_apply, Pi.zero_apply]
  have hdd : fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x = 0 := by simpa using hder.fderiv_eq
  simp only [second, hψ.eq_of_nhds, Pi.one_apply, hd, hdd, zero_apply,
    one_mul, mul_zero, add_zero]

end SteklovLean.LocalWeakSecondCutoff

section AxiomCheck

/-- info: 'SteklovLean.LocalWeakSecondCutoff.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.first

/-- info: 'SteklovLean.LocalWeakSecondCutoff.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.second

/-- info: 'SteklovLean.LocalWeakSecondCutoff.tsupport_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.tsupport_first

/-- info: 'SteklovLean.LocalWeakSecondCutoff.tsupport_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.tsupport_second

/-- info: 'SteklovLean.LocalWeakSecondCutoff.global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.global_jet

/-- info: 'SteklovLean.LocalWeakSecondCutoff.first_eq_of_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.first_eq_of_eventually_one

/-- info: 'SteklovLean.LocalWeakSecondCutoff.second_eq_of_eventually_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalWeakSecondCutoff.second_eq_of_eventually_one

end AxiomCheck
