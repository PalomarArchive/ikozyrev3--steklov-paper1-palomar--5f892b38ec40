module

public import SteklovLean.HalfSpaceDirichletDifference
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.HalfSpaceDifferenceConvergence
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference
local notation "ν" => (volume.restrict upperHalfPlane)

/-- The fixed-step difference is a continuous linear operator on the actual half-plane L2. -/
def operator (h : ℝ) :
    Lp ℝ 2 (ν : Measure (CoordinatePlane)) →L[ℝ] Lp ℝ 2 (ν : Measure (CoordinatePlane)) :=
  h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
    (tangentShift_upper_measurePreserving h)).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ _)

/-- This operator represents the literal difference difference, not a chosen alternative reading. -/
theorem reading (h : ℝ) (u : Lp ℝ 2 (ν : Measure (CoordinatePlane))) :
    (operator h u : CoordinatePlane → ℝ) =ᵐ[ν] difference u h := by
  have hs := Lp.coeFn_compMeasurePreserving u
    (tangentShift_upper_measurePreserving h)
  have hm := Lp.coeFn_smul h⁻¹
    ((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
      (tangentShift_upper_measurePreserving h)) u - u)
  have hd := Lp.coeFn_sub
    ((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
      (tangentShift_upper_measurePreserving h)) u) u
  filter_upwards [hs, hm, hd] with x hs hm hd
  change (h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
    (tangentShift_upper_measurePreserving h)) u - u) : Lp ℝ 2 ν) x = _
  rw [hm]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
    (tangentShift_upper_measurePreserving h)) u - u : Lp ℝ 2 ν) x) = _
  rw [hd]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
    (tangentShift_upper_measurePreserving h)) u : Lp ℝ 2 ν) x - u x) = _
  change ((Lp.compMeasurePreservingₗᵢ ℝ (tangentShift h)
    (tangentShift_upper_measurePreserving h)) u : Lp ℝ 2 ν) x = u (tangentShift h x) at hs
  rw [hs]
  simp only [difference, div_eq_mul_inv, mul_comm]

/-- L2 approximation survives each fixed finite difference. No bound uniform in h is claimed. -/
theorem tendsto {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal)
      atTop (𝓝 0)) (h : ℝ) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ difference (f n) h x - difference g h x)
      2 ν).toReal) atTop (𝓝 0) := by
  have hLp : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply ht.congr
    intro n
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change f n x - g x = ((hf n).toLp (f n) : CoordinatePlane → ℝ) x - (hg.toLp g : CoordinatePlane → ℝ) x
    rw [hx, hy]
  have he (u : CoordinatePlane → ℝ) (hu : MemLp u 2 ν) :
      (operator h (hu.toLp u) : CoordinatePlane → ℝ) =ᵐ[ν] difference u h := by
    have hh := (tangentShift_upper_measurePreserving h).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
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
  change (operator h ((hf n).toLp (f n)) : CoordinatePlane → ℝ) x -
    (operator h (hg.toLp g) : CoordinatePlane → ℝ) x = _
  rw [hx, hy]

end SteklovLean.HalfSpaceDifferenceConvergence

/-- info: 'SteklovLean.HalfSpaceDifferenceConvergence.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceConvergence.reading

/-- info: 'SteklovLean.HalfSpaceDifferenceConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceConvergence.tendsto
