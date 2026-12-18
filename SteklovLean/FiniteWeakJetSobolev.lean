module

public import SteklovLean.WeakJetSobolevH4
public import SteklovLean.WeakCompactLinearExpression

@[expose] public section

/-!
# Arbitrary even Sobolev order from a finite compact weak jet

A compact global weak jet through order `2k` puts its scalar slot in
`H^(2k)`.  The proof uses only the diagonal second derivatives and iterates
the constant-coefficient Laplacian gain.  This is the order-independent
replacement for the hand-written `H³` and `H⁴` Sobolev arguments.
-/

noncomputable section

open Filter MeasureTheory Set TemperedDistribution
open scoped BigOperators ContDiff Laplacian LineDeriv

namespace SteklovLean.FiniteWeakJetSobolev

open CompactWeakSchwartz WeakDeriv
open WeakCompactLinearExpression
open WeakCompactLinearExpression.CompactLinearExpr

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memSobolev_zero {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E)) :
    MemSobolev 0 2 (complexDistribution hf) :=
  memSobolev_zero_iff.mpr ⟨_, rfl⟩

private theorem eval_eq_zero_of_not_mem
    {expression : CompactLinearExpr E (List (Fin 2))}
    {jet : List (Fin 2) → E → ℝ} {K : Set E}
    (hcoeff : CoefficientsLocalized K expression) {x : E} (hx : x ∉ K) :
    eval jet expression x = 0 := by
  induction expression with
  | term coefficient atom =>
      have hxt : x ∉ tsupport coefficient := fun h ↦ hx (hcoeff.2.2 h)
      simp only [eval, image_eq_zero_of_notMem_tsupport hxt, zero_mul]
  | add left right ihLeft ihRight =>
      simp only [eval, ihLeft hcoeff.1, ihRight hcoeff.2, add_zero]

/-- A compactly supported global weak jet of depth `2*k` gives Sobolev order
`2*k` for its root. Direction words are stored newest first. -/
theorem memSobolev_two_mul_of_compact_weak_jet
    (k : ℕ) (b : OrthonormalBasis (Fin 2) ℝ E)
    (jet : List (Fin 2) → E → ℝ) (K : Set E) (hK : IsCompact K)
    (hmem : ∀ directions, directions.length ≤ 2 * k →
      MemLp (jet directions) 2 volume)
    (hzero : ∀ directions, directions.length ≤ 2 * k →
      ∀ᵐ x ∂volume, x ∉ K → jet directions x = 0)
    (hweak : ∀ q directions, directions.length < 2 * k →
      HasWeakLineDerivAt volume
        (jet directions) (jet (q :: directions)) (b q)) :
    MemSobolev ((2 * k : ℕ) : ℝ) 2
      (complexDistribution (hmem [] (by simp))) := by
  induction k generalizing jet with
  | zero =>
      simpa using memSobolev_zero (hmem [] (by simp))
  | succ k ih =>
      have hdepth : 2 * k ≤ 2 * Nat.succ k := by omega
      have hone : 1 ≤ 2 * (k + 1) := by omega
      have htwo : 2 ≤ 2 * (k + 1) := by omega
      have hzeroLt : 0 < 2 * (k + 1) := by omega
      have honeLt : 1 < 2 * (k + 1) := by omega
      have hroot : MemSobolev ((2 * k : ℕ) : ℝ) 2
          (complexDistribution (hmem [] (by simp))) := by
        apply ih jet
        · intro directions hlength
          exact hmem directions (hlength.trans hdepth)
        · intro directions hlength
          exact hzero directions (hlength.trans hdepth)
        · intro q directions hlength
          exact hweak q directions (hlength.trans_le hdepth)
      have hfirstDist (i : Fin 2) :
          ∂_{b i} (complexDistribution (hmem [] (by simp))) =
            complexDistribution (hmem [i] (by simpa using hone)) := by
        exact lineDeriv_complexDistribution
          (hmem [] (by simp)) (hmem [i] (by simpa using hone)) hK
          (by
            filter_upwards [hzero [] (by simp),
              hzero [i] (by simpa using hone)] with
              x hx0 hx1
            exact fun hxK ↦ ⟨hx0 hxK, hx1 hxK⟩)
          (hweak i [] (by simpa using hzeroLt))
      have hsecondDist (i : Fin 2) :
          ∂_{b i} (complexDistribution (hmem [i] (by simpa using hone))) =
            complexDistribution (hmem [i, i] (by simpa using htwo)) := by
        exact lineDeriv_complexDistribution
          (hmem [i] (by simpa using hone))
          (hmem [i, i] (by simpa using htwo)) hK
          (by
            filter_upwards [hzero [i] (by simpa using hone),
              hzero [i, i] (by simpa using htwo)] with
              x hx1 hx2
            exact fun hxK ↦ ⟨hx1 hxK, hx2 hxK⟩)
          (hweak i [i] (by simpa using honeLt))
      have hdiag (i : Fin 2) : MemSobolev ((2 * k : ℕ) : ℝ) 2
          (complexDistribution (hmem [i, i] (by simpa using htwo))) := by
        let shifted : List (Fin 2) → E → ℝ :=
          fun directions ↦ jet (directions ++ [i, i])
        have hsMem : ∀ directions, directions.length ≤ 2 * k →
            MemLp (shifted directions) 2 volume := by
          intro directions hlength
          apply hmem
          simp only [shifted, List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
        have hsZero : ∀ directions, directions.length ≤ 2 * k →
            ∀ᵐ x ∂volume, x ∉ K → shifted directions x = 0 := by
          intro directions hlength
          apply hzero
          simp only [shifted, List.length_append]
          simp only [List.length_cons, List.length_nil]
          omega
        have hsWeak : ∀ q directions, directions.length < 2 * k →
            HasWeakLineDerivAt volume
              (shifted directions) (shifted (q :: directions)) (b q) := by
          intro q directions hlength
          simpa only [shifted, List.cons_append] using
            hweak q (directions ++ [i, i]) (by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega)
        simpa only [shifted, List.nil_append] using
          ih shifted hsMem hsZero hsWeak
      have hlap : MemSobolev ((2 * k : ℕ) : ℝ) 2
          (Δ (complexDistribution (hmem [] (by simp)))) := by
        rw [TemperedDistribution.laplacian_eq_sum b, Fin.sum_univ_two,
          hfirstDist 0, hsecondDist 0, hfirstDist 1, hsecondDist 1]
        exact (hdiag 0).add (hdiag 1)
      have hgain := Elliptic.memSobolev_of_laplacian hroot hlap
      convert hgain using 1 <;> push_cast <;> ring

/-- A local finite weak jet becomes a compact global jet under one smooth
cutoff, hence its cutoff scalar has the corresponding arbitrary even
Sobolev order. -/
theorem memSobolev_two_mul_of_local_weak_jet_cutoff
    (k : ℕ) (hk : 0 < k) (b : OrthonormalBasis (Fin 2) ℝ E)
    {U : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (jet : List (Fin 2) → E → ℝ)
    (hjet : ∀ q directions, directions.length < 2 * k →
      HasWeakLineDerivAtOnLocallyL2 volume
        (jet directions) (jet (q :: directions)) (b q) U) :
    let F : E → ℝ := eval jet (cutoffJetExpression ψ b [])
    ∃ hF : MemLp F 2 volume,
      MemSobolev ((2 * k : ℕ) : ℝ) 2 (complexDistribution hF) := by
  dsimp only
  let global : List (Fin 2) → E → ℝ := fun directions ↦
    eval jet (cutoffJetExpression ψ b directions.reverse)
  have hstep (directions : List (Fin 2)) (q : Fin 2)
      (hlength : directions.length < 2 * k) :
      MemLp (global directions) 2 volume ∧
      MemLp (global (q :: directions)) 2 volume ∧
      HasWeakLineDerivAt volume
        (global directions) (global (q :: directions)) (b q) := by
    have H := globalize_cutoffJetExpression_step
      ψ hψ hψc hψU jet b directions.reverse q (fun atomDirections hatom ↦
        hjet q atomDirections (by
          rw [List.length_reverse] at hatom
          exact lt_of_le_of_lt hatom hlength))
    simpa only [global, directionalDerivative_cutoffJetExpression,
      List.reverse_cons] using H
  have hglobalMem : ∀ directions, directions.length ≤ 2 * k →
      MemLp (global directions) 2 volume := by
    intro directions hlength
    by_cases hlt : directions.length < 2 * k
    · exact (hstep directions 0 hlt).1
    · have heq : directions.length = 2 * k := by omega
      cases directions with
      | nil => simp only [List.length_nil] at heq; omega
      | cons q tail =>
          exact (hstep tail q (by
            simp only [List.length_cons] at heq
            omega)).2.1
  have hglobalZero : ∀ directions, directions.length ≤ 2 * k →
      ∀ᵐ x ∂volume, x ∉ tsupport ψ → global directions x = 0 := by
    intro directions _hlength
    exact Eventually.of_forall fun x hx ↦
      eval_eq_zero_of_not_mem
        (coefficientsLocalized_cutoffJetExpression
          ψ hψ hψc (Set.Subset.rfl) b directions.reverse) hx
  have hglobalWeak : ∀ q directions, directions.length < 2 * k →
      HasWeakLineDerivAt volume
        (global directions) (global (q :: directions)) (b q) :=
    fun q directions hlength ↦ (hstep directions q hlength).2.2
  have hSobolev := memSobolev_two_mul_of_compact_weak_jet
    k b global (tsupport ψ) hψc hglobalMem hglobalZero hglobalWeak
  let hF : MemLp (eval jet (cutoffJetExpression ψ b [])) 2 volume := by
    simpa only [global, List.reverse_nil] using hglobalMem [] (by simp)
  refine ⟨hF, ?_⟩
  simpa only [global, List.reverse_nil] using hSobolev

/-- A local weak jet of depth `2(n+1)` gives a genuine `C^n`
representative of its scalar root on every plateau of the cutoff. -/
theorem exists_contDiff_ae_of_local_weak_jet
    (n : ℕ) (b : OrthonormalBasis (Fin 2) ℝ E)
    {U O : Set E} (hO : IsOpen O)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hψone : ∀ x ∈ O, ψ x = 1)
    (jet : List (Fin 2) → E → ℝ)
    (hjet : ∀ q directions, directions.length < 2 * (n + 1) →
      HasWeakLineDerivAtOnLocallyL2 volume
        (jet directions) (jet (q :: directions)) (b q) U) :
    ∃ r : E → ℝ, ContDiff ℝ n r ∧
      jet [] =ᵐ[volume.restrict O] r := by
  obtain ⟨hF, hhigh⟩ := memSobolev_two_mul_of_local_weak_jet_cutoff
    (n + 1) (by omega) b ψ hψ hψc hψU jet hjet
  have horder : MemSobolev ((n : ℝ) + 2) 2 (complexDistribution hF) :=
    hhigh.mono (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨r, hr, her⟩ := SobolevSmoothRepresentative.exists_contDiff_ae
    n (by simpa using Module.finrank_eq_card_basis b.toBasis) hF horder
  refine ⟨r, hr, ?_⟩
  filter_upwards [her.filter_mono ae_restrict_le,
    ae_restrict_mem hO.measurableSet] with x hx hxO
  change ψ x * jet [] x = r x at hx
  rwa [hψone x hxO, one_mul] at hx

/-- Compatible scalar roots with finite weak jets of every requested depth
have one `C∞` representative.  Higher derivative representatives may vary
with the requested order; almost-everywhere uniqueness on the open plateau
identifies every finite-order representative with the initially chosen
`C¹` function. -/
theorem exists_contDiff_infty_ae_of_local_weak_jets
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {U O : Set E} (hO : IsOpen O)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hψone : ∀ x ∈ O, ψ x = 1)
    (f : E → ℝ) (jet : ℕ → List (Fin 2) → E → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (hjet : ∀ n q directions, directions.length < 2 * (n + 1) →
      HasWeakLineDerivAtOnLocallyL2 volume
        (jet n directions) (jet n (q :: directions)) (b q) U) :
    ∃ r : E → ℝ, ContDiffOn ℝ ∞ r O ∧
      f =ᵐ[volume.restrict O] r := by
  obtain ⟨r, hr, hfr⟩ := exists_contDiff_ae_of_local_weak_jet
    1 b hO ψ hψ hψc hψU hψone (jet 1) (hjet 1)
  have hfr' : f =ᵐ[volume.restrict O] r := by
    simpa only [hroot 1] using hfr
  have hsmooth : ContDiffOn ℝ ∞ r O := by
    apply contDiffOn_infty.mpr
    intro n x hxO
    obtain ⟨s, hs, hfs⟩ := exists_contDiff_ae_of_local_weak_jet
      n b hO ψ hψ hψc hψU hψone (jet n) (hjet n)
    have hfs' : f =ᵐ[volume.restrict O] s := by
      simpa only [hroot n] using hfs
    have hrs : r =ᵐ[volume.restrict O] s := hfr'.symm.trans hfs'
    have heq : Set.EqOn r s O := Measure.eqOn_open_of_ae_eq hrs hO
      hr.continuous.continuousOn hs.continuous.continuousOn
    have hev : r =ᶠ[nhds x] s := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      exact heq hy
    exact (hs.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨r, hsmooth, hfr'⟩

end SteklovLean.FiniteWeakJetSobolev

section AxiomCheck

/-- info: 'SteklovLean.FiniteWeakJetSobolev.memSobolev_two_mul_of_compact_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteWeakJetSobolev.memSobolev_two_mul_of_compact_weak_jet

/-- info: 'SteklovLean.FiniteWeakJetSobolev.memSobolev_two_mul_of_local_weak_jet_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteWeakJetSobolev.memSobolev_two_mul_of_local_weak_jet_cutoff

/-- info: 'SteklovLean.FiniteWeakJetSobolev.exists_contDiff_ae_of_local_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteWeakJetSobolev.exists_contDiff_ae_of_local_weak_jet

/-- info: 'SteklovLean.FiniteWeakJetSobolev.exists_contDiff_infty_ae_of_local_weak_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteWeakJetSobolev.exists_contDiff_infty_ae_of_local_weak_jets

end AxiomCheck
