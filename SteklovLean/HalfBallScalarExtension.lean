module

public import SteklovLean.LocalFluxDivergence
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SteklovLean.HalfBallScalarExtension
open PlanarFluxReflection PlanarFluxOneSided

def halfBall (p : Plane) (r : ℝ) : Set Plane := positive ∩ ball p r

/-- Unique differentiation holds up to the flat boundary of a half-ball. -/
theorem uniqueDiffOn_halfBall (p : Plane) (r : ℝ) : UniqueDiffOn ℝ (halfBall p r) := by
  have he : positive = (Ici (0 : ℝ)).prod (univ : Set ℝ) := by
    ext z
    change (0 ≤ z.1) ↔ (0 ≤ z.1 ∧ True)
    simp
  have hu : UniqueDiffOn ℝ positive := by
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact hu.inter isOpen_ball

/-- The rotated derivative within the actual half-ball. -/
def flux (f : Plane → ℝ) (p : Plane) (r : ℝ) (z : Plane) : Plane :=
  (fderivWithin ℝ f (halfBall p r) z (0, 1),
   -fderivWithin ℝ f (halfBall p r) z (1, 0))

/-- One-sided C2 regularity gives one-sided C1 of the rotated gradient. -/
theorem contDiffOn_flux {f : Plane → ℝ} {p : Plane} {r : ℝ}
    (hf : ContDiffOn ℝ 2 f (halfBall p r)) :
    ContDiffOn ℝ 1 (flux f p r) (halfBall p r) := by
  have hd := hf.fderivWithin (uniqueDiffOn_halfBall p r) (m := 1) (by norm_num)
  exact (hd.clm_apply contDiffOn_const).prodMk (hd.clm_apply contDiffOn_const).neg

/-- Symmetry of second derivatives gives zero divergence in the genuine interior. -/
theorem divergence_flux {f : Plane → ℝ} {p z : Plane} {r : ℝ}
    (hf : ContDiffOn ℝ 2 f (halfBall p r)) (hz : z ∈ ball p r) (hz0 : 0 < z.1) :
    divergence (fderiv ℝ (flux f p r) z) = 0 := by
  have hn : halfBall p r ∈ 𝓝 z := inter_mem
    (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz0)
      (fun y hy ↦ (show 0 ≤ y.1 from hy.le))) (isOpen_ball.mem_nhds hz)
  have hc := hf.contDiffAt hn
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : flux f p r =ᶠ[𝓝 z]
      (fun y ↦ (fderiv ℝ f y (0, 1), -fderiv ℝ f y (1, 0))) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hn] with y hy
    simp only [flux, fderivWithin_of_mem_nhds hy]
  rw [he.fderiv_eq]
  have hpair := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) z)).prodMk
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) z)).neg
  simp only [Pi.neg_apply] at hpair
  rw [hpair.fderiv]
  have hs := hc.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  simpa [divergence, ← sub_eq_add_neg] using sub_eq_zero.mpr hs

private theorem rotated_flux_eq (f : Plane → ℝ) (p z : Plane) (r : ℝ) :
    PlanarFluxPrimitive.rotatedForm (Module.Basis.finTwoProd ℝ)
      (fun i y ↦ if i = 0 then (flux f p r y).1 else (flux f p r y).2) z =
      fderivWithin ℝ f (halfBall p r) z := by
  have h : (PlanarFluxPrimitive.rotatedForm (Module.Basis.finTwoProd ℝ)
      (fun i y ↦ if i = 0 then (flux f p r y).1 else (flux f p r y).2) z).toLinearMap =
      (fderivWithin ℝ f (halfBall p r) z).toLinearMap := by
    apply (Module.Basis.finTwoProd ℝ).ext
    intro i
    fin_cases i <;> simp [PlanarFluxPrimitive.rotatedForm, flux]
  exact DFunLike.ext _ _ (fun w ↦ DFunLike.congr_fun h w)

/-- A C2 scalar on a closed half-ball has a C2 extension to a smaller full
ball, with exactly the same first derivative within the original domain. -/
theorem exists_extension {f : Plane → ℝ} {p : Plane} {r : ℝ}
    (hp : p.1 = 0) (hr : 0 < r) (hf : ContDiffOn ℝ 2 f (halfBall p r)) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ 2 g (ball p (r / 12)) ∧
      EqOn g f (halfBall p (r / 12)) ∧
      ∀ z ∈ halfBall p (r / 12),
        HasFDerivAt g (fderivWithin ℝ f (halfBall p r) z) z := by
  obtain ⟨v, hv, hdv⟩ := LocalFluxDivergence.exists_primitive hp hr (contDiffOn_flux hf)
    (fun z hz hz0 ↦ divergence_flux hf hz hz0)
  have hd : ∀ z ∈ halfBall p (r / 12),
      HasFDerivAt v (fderivWithin ℝ f (halfBall p r) z) z := by
    intro z hz
    simpa only [rotated_flux_eq] using hdv z hz
  let g : Plane → ℝ := fun z ↦ v z - v p + f p
  have hg : ContDiffOn ℝ 2 g (ball p (r / 12)) :=
    (hv.sub contDiffOn_const).add contDiffOn_const
  have hgd : ∀ z ∈ halfBall p (r / 12),
      HasFDerivAt g (fderivWithin ℝ f (halfBall p r) z) z := by
    intro z hz
    have h := ((hd z hz).sub (hasFDerivAt_const (v p) z)).add (hasFDerivAt_const (f p) z)
    change HasFDerivAt g ((fderivWithin ℝ f (halfBall p r) z - 0) + 0) z at h
    simpa only [sub_zero, add_zero] using h
  have hsub : halfBall p (r / 12) ⊆ halfBall p r := by
    intro z hz
    exact ⟨hz.1, lt_trans hz.2 (by linarith : r / 12 < r)⟩
  have hconv : Convex ℝ (halfBall p (r / 12)) :=
    (convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.isLinear 0).inter
      (convex_ball p (r / 12))
  have hgp : g p = f p := by simp [g]
  have hpm : p ∈ halfBall p (r / 12) :=
    ⟨by change 0 ≤ p.1; simp [hp], mem_ball_self (by positivity)⟩
  have heq : EqOn g f (halfBall p (r / 12)) := by
    apply hconv.eqOn_of_fderivWithin_eq
      (hg.differentiableOn (by norm_num) |>.mono inter_subset_right)
      (hf.differentiableOn (by norm_num) |>.mono hsub)
      (uniqueDiffOn_halfBall p (r / 12)) _ hpm hgp
    intro z hz
    rw [(hgd z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_halfBall p (r / 12) z hz)]
    exact ((hf.differentiableOn (by norm_num) z (hsub hz)).hasFDerivWithinAt.mono hsub).fderivWithin
      (uniqueDiffOn_halfBall p (r / 12) z hz) |>.symm
  exact ⟨g, hg, heq, hgd⟩

end SteklovLean.HalfBallScalarExtension

/-- info: 'SteklovLean.HalfBallScalarExtension.uniqueDiffOn_halfBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfBallScalarExtension.uniqueDiffOn_halfBall

/-- info: 'SteklovLean.HalfBallScalarExtension.contDiffOn_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfBallScalarExtension.contDiffOn_flux

/-- info: 'SteklovLean.HalfBallScalarExtension.divergence_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfBallScalarExtension.divergence_flux

/-- info: 'SteklovLean.HalfBallScalarExtension.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfBallScalarExtension.exists_extension
