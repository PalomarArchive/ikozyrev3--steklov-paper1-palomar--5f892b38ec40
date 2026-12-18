module

public import SteklovLean.BeltramiH2DerivativeGain

@[expose] public section

/-! Finite genuine spatial derivative regularity, with H2 coordinates at leaves. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap LineDeriv
open scoped SchwartzMap LineDeriv
namespace SteklovLean.BeltramiH2JetRegularity
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative
open BeltramiH2ProductDerivative BeltramiH2Multiplication BeltramiNormalizedH2Resolvent

/-- This analytic predicate records TRUE distribution derivatives. It is not
a geometric hypothesis or a replacement for constructing the solver's jets. -/
def Regular : ℕ → PlaneL2 → Prop
  | 0, h => ∃ g : PlaneL2, decode g = h
  | n+1, h => Regular n h ∧ ∀ v : ℂ, ∃ k : PlaneL2,
      ∂_{v} (Lp.toTemperedDistribution h) = Lp.toTemperedDistribution k ∧ Regular n k

theorem coordinate {n : ℕ} {h : PlaneL2} (hr : Regular n h) : ∃ g, decode g = h := by
  induction n with
  | zero => exact hr
  | succ n ih => exact ih hr.1

theorem derivative_unique (g k : PlaneL2) (v : ℂ)
    (hk : ∂_{v} (Lp.toTemperedDistribution (decode g)) = Lp.toTemperedDistribution k) :
    derivative v g = k := by
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  apply hinj
  exact (BeltramiH2Derivative.derivative_identity v g).symm.trans hk

theorem add {n : ℕ} {h k : PlaneL2} (hh : Regular n h) (hk : Regular n k) :
    Regular n (h+k) := by
  induction n generalizing h k with
  | zero =>
    obtain ⟨g,rfl⟩ := hh
    obtain ⟨q,rfl⟩ := hk
    exact ⟨g+q,map_add decode g q⟩
  | succ n ih =>
    refine ⟨ih hh.1 hk.1,fun v ↦ ?_⟩
    obtain ⟨a,ha,har⟩ := hh.2 v
    obtain ⟨b,hb,hbr⟩ := hk.2 v
    refine ⟨a+b,?_,ih har hbr⟩
    change ∂_{v} ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) (h+k)) =
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) (a+b)
    rw [map_add,map_add]
    change ∂_{v} (Lp.toTemperedDistribution h + Lp.toTemperedDistribution k) =
      Lp.toTemperedDistribution a + Lp.toTemperedDistribution b
    rw [lineDerivOp_add,ha,hb]

theorem schwartz (n : ℕ) (a : 𝓢(ℂ,ℂ)) : Regular n (a.toLp 2 volume) := by
  induction n generalizing a with
  | zero => exact ⟨source a,decode_source a⟩
  | succ n ih =>
    refine ⟨ih a,fun v ↦ ⟨(∂_{v} a : 𝓢(ℂ,ℂ)).toLp 2 volume,?_,ih _⟩⟩
    simp only [Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

/-- Finite regularity is preserved by the literal coefficient-times-Beurling
operator, with genuine differentiated slots proved by the product rule. -/
theorem coefficient_beurling {n : ℕ} (a : 𝓢(ℂ,ℂ))
    (ha : HasCompactSupport (a : ℂ → ℂ)) {h : PlaneL2} (hh : Regular n h) :
    Regular n (mulOp a (beurling h)) := by
  induction n generalizing a h with
  | zero =>
    obtain ⟨g,rfl⟩ := hh
    refine ⟨mulCoordinates a (multiplier symbol symbol_memLp g),?_⟩
    rw [decode_mulCoordinates a ha,← beurling_decode]
  | succ n ih =>
    refine ⟨ih a ha hh.1,fun v ↦ ?_⟩
    obtain ⟨k,hk,hkr⟩ := hh.2 v
    have hac := BeltramiH2PrimitiveH3.compact_derivative a ha v
    refine ⟨mulOp (∂_{v} a) (beurling h) + mulOp a (beurling k),?_,
      add (ih (∂_{v} a) hac hh.1) (ih a ha hkr)⟩
    obtain ⟨g,hg⟩ := coordinate hh.1
    have hkg : derivative v g = k := derivative_unique g k v (by rw [hg]; exact hk)
    rw [← hg,← hkg]
    exact BeltramiH2BeurlingDerivative.product_derivative_identity a ha v g

/-- Actual finite-order inverse regularity, proved by induction using the
SAME principal coefficient and ALL-L2 uniqueness at each derivative gain. -/
theorem inverse_regular (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : bound m < 1) (n : ℕ) {h f : PlaneL2}
    (hh : Regular 0 h) (hf : Regular n f)
    (he : h - mulOp m (beurling h) = f) : Regular n h := by
  induction n generalizing h f with
  | zero => exact hh
  | succ n ih =>
    have hprev := ih hh hf.1 he
    refine ⟨hprev,fun v ↦ ?_⟩
    obtain ⟨k,hk,hkr⟩ := hf.2 v
    obtain ⟨g,hg⟩ := hh
    obtain ⟨q,hqf⟩ := coordinate hf.1
    obtain ⟨r,hrk⟩ := coordinate hkr
    have heq : decode g - mulOp m (beurling (decode g)) = decode q := by
      rw [hg,hqf]; exact he
    have hr : ∂_{v} (Lp.toTemperedDistribution (decode q)) =
        Lp.toTemperedDistribution (decode r) := by rw [hqf,hrk]; exact hk
    have hd := BeltramiH2DerivativeGain.differentiated_equation m hm v g q r heq hr
    have hmem := BeltramiH2DerivativeGain.derivative_H2 m hm hq v g q r heq hr
    have hbase : Regular 0 (derivative v g) := ⟨_,decode_encode _ hmem⟩
    have hsource : Regular n (decode r + mulOp (∂_{v} m) (beurling (decode g))) := by
      rw [hrk,hg]
      exact add hkr (coefficient_beurling (∂_{v} m)
        (BeltramiH2PrimitiveH3.compact_derivative m hm v) hprev)
    refine ⟨derivative v g,?_,ih hbase hsource hd⟩
    rw [← hg]
    exact BeltramiH2Derivative.derivative_identity v g

/-- No readiness tower is an input: every finite genuine derivative order
is constructed for the SAME normalized H2 solution. -/
theorem normalized_regular (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : bound m < 1) (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (n : ℕ) : Regular n h := by
  apply inverse_regular m hm hq n ⟨_,decode_encode h hh⟩ (schwartz n m)
  exact (equation_iff_ae m (m.memLp ⊤ volume) (m.memLp 2 volume) h).mpr he


/-- The recursive genuine derivatives imply Mathlib's actual Sobolev order. -/
theorem memSobolev {n : ℕ} {h : PlaneL2} (hh : Regular n h) :
    MemSobolev ((n:ℝ)+2) 2 (Lp.toTemperedDistribution h) := by
  induction n generalizing h with
  | zero =>
    obtain ⟨g,rfl⟩ := hh
    simpa using decode_memSobolev g
  | succ n ih =>
    have hbase := ih hh.1
    have hdir (v : ℂ) : MemSobolev ((n:ℝ)+2) 2 (∂_{v} (Lp.toTemperedDistribution h)) := by
      obtain ⟨k,hk,hkr⟩ := hh.2 v
      rw [hk]
      exact ih hkr
    have hlow : MemSobolev (((n:ℝ)+2)-1) 2 (Lp.toTemperedDistribution h) :=
      hbase.mono (by linarith)
    have H := BeltramiH2PrimitiveH3.gain (s := (n:ℝ)+2) _ hlow (hdir 1) (hdir Complex.I)
    convert H using 1 <;> push_cast <;> ring

/-- Genuine arbitrary global Sobolev orders of the SAME normalized solution,
with all higher regularity constructed from the original H2 equation. -/
theorem normalized_all_orders (m : 𝓢(ℂ,ℂ))
    (hm : HasCompactSupport (m : ℂ → ℂ)) (hq : bound m < 1) (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z)))
    (n : ℕ) : MemSobolev ((n:ℝ)+2) 2 (Lp.toTemperedDistribution h) :=
  memSobolev (normalized_regular m hm hq h hh he n)

end SteklovLean.BeltramiH2JetRegularity
/-- info: 'SteklovLean.BeltramiH2JetRegularity.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.coordinate
/-- info: 'SteklovLean.BeltramiH2JetRegularity.derivative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.derivative_unique
/-- info: 'SteklovLean.BeltramiH2JetRegularity.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.add
/-- info: 'SteklovLean.BeltramiH2JetRegularity.schwartz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.schwartz
/-- info: 'SteklovLean.BeltramiH2JetRegularity.coefficient_beurling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.coefficient_beurling

/-- info: 'SteklovLean.BeltramiH2JetRegularity.inverse_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.inverse_regular

/-- info: 'SteklovLean.BeltramiH2JetRegularity.normalized_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.normalized_regular

/-- info: 'SteklovLean.BeltramiH2JetRegularity.memSobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.memSobolev

/-- info: 'SteklovLean.BeltramiH2JetRegularity.normalized_all_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2JetRegularity.normalized_all_orders
