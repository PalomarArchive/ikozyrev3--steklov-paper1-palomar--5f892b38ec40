module

public import SteklovLean.ConformalFermiGlobalSmoothExtension

@[expose] public section

/-! Local, nonperiodic continuation of arbitrary two-dimensional metric
coefficients. Cross terms are retained; no Fermi-coordinate identity is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.ConformalLocalMetricExtension
open ProductHalfPlaneC1Splice ConformalFermiCorrectionSummability
open ConformalFermiLocalizedCorrection ConformalFermiDiagonalPositiveSmooth

theorem diagonalExtension_contDiffAt_strip {φ : Plane → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ left) {K : Set ℝ} (hK : IsCompact K)
    {p : Plane} (hp : p.2 ∈ interior K) :
    ContDiffAt ℝ ∞ (diagonalExtension hφ hK) p := by
  rcases lt_trichotomy p.1 0 with hn | hz | hpos
  · have ho : IsOpen {q : Plane | q.1 < 0} := isOpen_Iio.preimage continuous_fst
    have hl : left ∈ 𝓝 p := Filter.mem_of_superset (ho.mem_nhds hn)
      (fun q hq => by
        change q.1 < 0 at hq
        exact ⟨hq.le, trivial⟩)
    have he : diagonalExtension hφ hK =ᶠ[𝓝 p] φ := by
      filter_upwards [hl] with q hq
      exact diagonalExtension_old hφ hK hq.1
    exact (hφ.contDiffAt hl).congr_of_eventuallyEq he
  · cases p with
    | mk u θ =>
      dsimp at hz hp ⊢
      subst u
      exact diagonalExtension_contDiffAt_seam_infty_of_interior hφ hK hp
  · exact (diagonalExtension_contDiffOn_positiveSide hφ hK).contDiffAt
      (isOpen_positiveSide.mem_nhds hpos)

/-- Elementary positivity test retains the mixed metric term. -/
theorem quadratic_pos {A B C x y : ℝ} (hA : 0 < A)
    (hdet : 0 < A * C - B ^ 2) (hv : (x, y) ≠ (0, 0)) :
    0 < A*x^2 + 2*B*x*y + C*y^2 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by intro hx; apply hv; simp [hx, hy]
    simpa [hy] using mul_pos hA (sq_pos_of_ne_zero hx)
  · have hprod := mul_pos hdet (sq_pos_of_ne_zero hy)
    have hs := sq_nonneg (A*x+B*y)
    have he : A * (A*x^2 + 2*B*x*y + C*y^2) =
        (A*x+B*y)^2 + (A*C-B^2)*y^2 := by ring
    have hh : 0 < A * (A*x^2 + 2*B*x*y + C*y^2) := by rw [he]; linarith
    exact pos_of_mul_pos_right hh hA.le

/-- One smooth continuation of all metric entries, positive definite on
an open neighborhood crossing the seam, with exact old-side agreement. -/
theorem exists_local_positive_metric_extension
    {a b c : Plane → ℝ}
    (ha : ContDiffOn ℝ ∞ a left) (hb : ContDiffOn ℝ ∞ b left)
    (hc : ContDiffOn ℝ ∞ c left) {θ : ℝ}
    (ha0 : 0 < a (0, θ))
    (hdet0 : 0 < a (0, θ) * c (0, θ) - b (0, θ)^2) :
    ∃ (A B C : Plane → ℝ) (U : Set Plane),
      IsOpen U ∧ (0, θ) ∈ U ∧
      ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ C U ∧
      EqOn A a left ∧ EqOn B b left ∧ EqOn C c left ∧
      ∀ p ∈ U, ∀ v : Plane, v ≠ (0, 0) →
        0 < A p * v.1^2 + 2 * B p * v.1 * v.2 + C p * v.2^2 := by
  let K : Set ℝ := Icc (θ-1) (θ+1)
  have hK : IsCompact K := isCompact_Icc
  have hθ : θ ∈ interior K := by change θ ∈ interior (Icc (θ-1) (θ+1)); rw [interior_Icc]; constructor <;> linarith
  let A := diagonalExtension ha hK
  let B := diagonalExtension hb hK
  let C := diagonalExtension hc hK
  have hAs := diagonalExtension_contDiffAt_strip ha hK (p := (0, θ)) hθ
  have hBs := diagonalExtension_contDiffAt_strip hb hK (p := (0, θ)) hθ
  have hCs := diagonalExtension_contDiffAt_strip hc hK (p := (0, θ)) hθ
  have hA0 : 0 < A (0, θ) := by simpa [A, diagonalExtension_old] using ha0
  have hD0 : 0 < A (0, θ)*C (0, θ)-B (0, θ)^2 := by
    simpa [A, B, C, diagonalExtension_old] using hdet0
  have hAN : ∀ᶠ p in 𝓝 ((0, θ) : Plane), 0 < A p := hAs.continuousAt.eventually (Ioi_mem_nhds hA0)
  have hDN : ∀ᶠ p in 𝓝 ((0, θ) : Plane), 0 < A p*C p-B p^2 :=
    ((hAs.continuousAt.mul hCs.continuousAt).sub (hBs.continuousAt.pow 2)).eventually (Ioi_mem_nhds hD0)
  have hKN : ∀ᶠ p in 𝓝 ((0, θ) : Plane), p.2 ∈ interior K :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hθ)
  obtain ⟨U, hUsub, hUopen, hU0⟩ := mem_nhds_iff.mp (hKN.and (hAN.and hDN))
  refine ⟨A, B, C, U, hUopen, hU0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact (diagonalExtension_contDiffAt_strip ha hK (hUsub hp).1).contDiffWithinAt
  · intro p hp; exact (diagonalExtension_contDiffAt_strip hb hK (hUsub hp).1).contDiffWithinAt
  · intro p hp; exact (diagonalExtension_contDiffAt_strip hc hK (hUsub hp).1).contDiffWithinAt
  · intro p hp; exact diagonalExtension_old ha hK hp.1
  · intro p hp; exact diagonalExtension_old hb hK hp.1
  · intro p hp; exact diagonalExtension_old hc hK hp.1
  · intro p hp v hv
    exact quadratic_pos (hUsub hp).2.1 (hUsub hp).2.2 hv
end SteklovLean.ConformalLocalMetricExtension

/-- info: 'SteklovLean.ConformalLocalMetricExtension.diagonalExtension_contDiffAt_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLocalMetricExtension.diagonalExtension_contDiffAt_strip

/-- info: 'SteklovLean.ConformalLocalMetricExtension.quadratic_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLocalMetricExtension.quadratic_pos

/-- info: 'SteklovLean.ConformalLocalMetricExtension.exists_local_positive_metric_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLocalMetricExtension.exists_local_positive_metric_extension
