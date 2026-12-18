module

public import SteklovLean.BoundaryLineDifference
public import SteklovLean.L2BoundedMultiplierConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.BoundaryLineDifferenceConvergence
open BoundaryLineDifference

/-- The fixed-step difference is a continuous linear operator on the actual boundary-line L2. -/
private def operator (h : ℝ) :
    Lp ℝ 2 (volume : Measure (ℝ)) →L[ℝ] Lp ℝ 2 (volume : Measure (ℝ)) :=
  h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
    (measurePreserving_add_right volume (h))).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ _)

/-- This operator represents the literal difference difference, not a chosen alternative reading. -/
private theorem reading (h : ℝ) (u : Lp ℝ 2 (volume : Measure (ℝ))) :
    (operator h u : ℝ → ℝ) =ᵐ[volume] difference u h := by
  have hs := Lp.coeFn_compMeasurePreserving u
    (measurePreserving_add_right volume (h))
  have hm := Lp.coeFn_smul h⁻¹
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
      (measurePreserving_add_right volume (h))) u - u)
  have hd := Lp.coeFn_sub
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
      (measurePreserving_add_right volume (h))) u) u
  filter_upwards [hs, hm, hd] with x hs hm hd
  change (h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
    (measurePreserving_add_right volume (h))) u - u) : Lp ℝ 2 volume) x = _
  rw [hm]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
    (measurePreserving_add_right volume (h))) u - u : Lp ℝ 2 volume) x) = _
  rw [hd]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
    (measurePreserving_add_right volume (h))) u : Lp ℝ 2 volume) x - u x) = _
  change ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x + h)
    (measurePreserving_add_right volume (h))) u : Lp ℝ 2 volume) x = u (x + h) at hs
  rw [hs]
  simp only [difference, div_eq_mul_inv, mul_comm]

/-- L2 approximation survives each fixed finite difference. No bound uniform in h is claimed. -/
theorem tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 volume).toReal)
      atTop (𝓝 0)) (h : ℝ) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ difference (f n) h x - difference g h x)
      2 volume).toReal) atTop (𝓝 0) := by
  have hLp : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply ht.congr
    intro n
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change f n x - g x = ((hf n).toLp (f n) : ℝ → ℝ) x - (hg.toLp g : ℝ → ℝ) x
    rw [hx, hy]
  have he (u : ℝ → ℝ) (hu : MemLp u 2 volume) :
      (operator h (hu.toLp u) : ℝ → ℝ) =ᵐ[volume] difference u h := by
    have hh := (measurePreserving_add_right volume (h)).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
    filter_upwards [reading h (hu.toLp u), hu.coeFn_toLp, hh] with x hr hx hy
    rw [hr]
    simp only [difference]
    dsimp only [Function.comp_apply] at hy
    rw [hx, hy]
  have hd := tendsto_iff_dist_tendsto_zero.mp
    (((operator h).continuous.tendsto (hg.toLp g)).comp hLp)
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [he (f n) (hf n), he g hg] with x hx hy
  change (operator h ((hf n).toLp (f n)) : ℝ → ℝ) x -
    (operator h (hg.toLp g) : ℝ → ℝ) x = _
  rw [hx, hy]

/-- Cutoff double differences of boundary readings converge at every fixed
step in L2. This is a passage to the weak trace, not a bound uniform in the step. -/
theorem cutoff {η : ℝ → ℝ} (hη : MemLp (fun t ↦ (η t)^2) ⊤ volume)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun t ↦ f n t - g t) 2 volume).toReal)
      atTop (𝓝 0)) (a : ℝ) :
    let φ := fun u ↦ difference (fun t ↦ (η t)^2 * difference u a t) (-a)
    MemLp (φ g) 2 volume ∧ (∀ n, MemLp (φ (f n)) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun t ↦ φ (f n) t - φ g t) 2 volume).toReal)
        atTop (𝓝 0) := by
  have hd := tendsto hf hg ht a
  obtain ⟨hm, hmn, hmt⟩ := L2BoundedMultiplierConvergence.tendsto volume hη
    (fun n ↦ memLp (hf n) a) (memLp hg a) hd
  exact ⟨memLp hm (-a), fun n ↦ memLp (hmn n) (-a), tendsto hmn hm hmt (-a)⟩

end SteklovLean.BoundaryLineDifferenceConvergence

/-- info: 'SteklovLean.BoundaryLineDifferenceConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifferenceConvergence.tendsto

/-- info: 'SteklovLean.BoundaryLineDifferenceConvergence.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLineDifferenceConvergence.cutoff
