module

public import SteklovLean.PlanarZeroBallContinuation
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-! # Interior unique continuation for C2 positive-definite planar equations

A nearest point of the scalar support in a compact neighborhood would be a
zero-ball boundary point. The proved continuation across that sphere excludes
it. Thus the support is relatively open as well as closed, and connectedness
propagates an actual zero germ throughout the coefficient domain.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace SteklovLean.PlanarInteriorUniqueContinuation
open PlanarFluxReflection (Plane)
open PlanarLevelSetPhase (radiusSq)
open PlanarZeroExtensionEquation (divergence)

private theorem radiusSq_le (p x : Plane) : radiusSq p x ≤ 2 * dist x p ^ 2 := by
  have h0 : |x.1 - p.1| ≤ dist x p := le_max_left _ _
  have h1 : |x.2 - p.2| ≤ dist x p := le_max_right _ _
  have hd := dist_nonneg (x := x) (y := p)
  have hs0 : (x.1 - p.1) ^ 2 ≤ dist x p ^ 2 := by nlinarith [sq_abs (x.1 - p.1), abs_nonneg (x.1 - p.1)]
  have hs1 : (x.2 - p.2) ^ 2 ≤ dist x p ^ 2 := by nlinarith [sq_abs (x.2 - p.2), abs_nonneg (x.2 - p.2)]
  dsimp only [radiusSq]
  linarith

private theorem radiusSq_pos {p x : Plane} (hx : x ≠ p) : 0 < radiusSq p x := by
  have hn := PlanarLevelSetPhase.radiusSq_nonneg p x
  by_contra h
  have h0 : x.1 = p.1 := by
    dsimp only [radiusSq] at hn h
    nlinarith [sq_nonneg (x.1 - p.1), sq_nonneg (x.2 - p.2)]
  have h1 : x.2 = p.2 := by
    dsimp only [radiusSq] at hn h
    nlinarith [sq_nonneg (x.1 - p.1), sq_nonneg (x.2 - p.2)]
  exact hx (Prod.ext h0 h1)

/-- The actual scalar support is open relative to its elliptic domain. -/
theorem isOpen_inter_tsupport {U : Set Plane} (hU : IsOpen U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (hw : ContDiffOn ℝ 2 w U)
    (heq : ∀ x ∈ U, divergence A w x = 0) : IsOpen (U ∩ tsupport w) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp.1)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hKU : closedBall p δ ⊆ U := by
    intro x hx
    apply hεU
    change dist x p < ε
    change dist x p ≤ δ at hx
    exact lt_of_le_of_lt hx (by dsimp only [δ]; linarith)
  have hnear : ∀ q ∈ ball p (δ / 4), q ∈ tsupport w := by
    intro q hq
    by_contra hqs
    let K := closedBall p δ ∩ tsupport w
    have hK : IsCompact K := (isCompact_closedBall p δ).inter_right (isClosed_tsupport w)
    have hpK : p ∈ K := ⟨mem_closedBall_self hδ.le, hp.2⟩
    obtain ⟨z, hzK, hzmin⟩ := hK.exists_isMinOn ⟨p, hpK⟩
      (PlanarLevelSetPhase.contDiff_radiusSq q).continuous.continuousOn
    have hqdist : dist q p < δ / 4 := hq
    have hmin : radiusSq q z ≤ radiusSq q p := hzmin hpK
    have hup : radiusSq q p ≤ 2 * dist q p ^ 2 := by simpa only [dist_comm p q] using radiusSq_le q p
    have hlow := PlanarLevelSetPhase.radiusSq_ge_of_dist
      (dist_nonneg (x := z) (y := q)) (le_refl (dist z q))
    have hzq : dist z q < δ / 2 := by
      nlinarith [dist_nonneg (x := z) (y := q), dist_nonneg (x := q) (y := p)]
    have hzp : z ∈ ball p δ := by
      have ht := dist_triangle z q p
      change dist z p < δ
      linarith
    have hzqne : z ≠ q := by
      intro hzqeq
      apply hqs
      exact hzqeq ▸ hzK.2
    have hrad : 0 < radiusSq q z := radiusSq_pos hzqne
    let R : ℝ := Real.sqrt (radiusSq q z)
    have hR : 0 < R := Real.sqrt_pos.mpr hrad
    have hR2 : R ^ 2 = radiusSq q z := Real.sq_sqrt hrad.le
    have hV : ball p δ ⊆ U := ball_subset_closedBall.trans hKU
    have hzero : ∀ x ∈ ball p δ, radiusSq q x < R ^ 2 → w x = 0 := by
      intro x hx hxr
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      have hb := hzmin (show x ∈ K from ⟨ball_subset_closedBall hx, hxs⟩)
      rw [hR2] at hxr
      exact (not_lt_of_ge hb) hxr
    have hz := PlanarZeroBallContinuation.eventually_eq_zero isOpen_ball hzp
      (fun i j ↦ (hA i j).mono hV) (fun x hx ↦ hpos x (hV hx))
      (hw.mono hV) (fun x hx ↦ heq x (hV hx)) q hR hR2.symm hzero
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hzK.2
  apply mem_of_superset (ball_mem_nhds p (by positivity : 0 < δ / 4))
  intro q hq
  refine ⟨hKU ?_, hnear q hq⟩
  change dist q p ≤ δ
  have hqd : dist q p < δ / 4 := hq
  linarith

/-- A single zero germ propagates over any preconnected open coefficient domain. -/
theorem eq_zero_of_zero_germ {U : Set Plane} (hU : IsOpen U) (hconn : IsPreconnected U)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ} {w : Plane → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x ↦ A x i j) U)
    (hpos : ∀ x ∈ U, (A x).PosDef) (hw : ContDiffOn ℝ 2 w U)
    (heq : ∀ x ∈ U, divergence A w x = 0)
    {p : Plane} (hp : p ∈ U) (hz : w =ᶠ[𝓝 p] 0) : EqOn w 0 U := by
  have hopen := isOpen_inter_tsupport hU hA hpos hw heq
  have hsub : U ⊆ (tsupport w)ᶜ ∪ (U ∩ tsupport w) := by
    intro x hx
    by_cases hs : x ∈ tsupport w
    · exact Or.inr ⟨hx, hs⟩
    · exact Or.inl hs
  have hd : Disjoint (tsupport w)ᶜ (U ∩ tsupport w) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hx hy.2
  have hzero := IsPreconnected.subset_left_of_subset_union
    (isClosed_tsupport w).isOpen_compl hopen hd hsub
    ⟨p, hp, notMem_tsupport_iff_eventuallyEq.mpr hz⟩ hconn
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (hzero hx)

end SteklovLean.PlanarInteriorUniqueContinuation

/-- info: 'SteklovLean.PlanarInteriorUniqueContinuation.eq_zero_of_zero_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarInteriorUniqueContinuation.eq_zero_of_zero_germ
