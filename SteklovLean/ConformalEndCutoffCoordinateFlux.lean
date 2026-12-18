module

public import SteklovLean.ConformalKernelCutoffGreen
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.ManifoldConformalTestEnergy

@[expose] public section

/-!
# Coordinate reading of the compact-cutoff flux density

This file transports the cutoff-gradient density from the physical surface
to one literal conformal puncture chart.  The existing genuine conformal
test-energy theorem supplies the gradient transformation.  Multiplication by
the chart factor cancels its inverse exactly, leaving a flat coordinate
derivative pairing.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Filter InnerProductSpace Manifold Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalEndCutoffCoordinateFlux

open ConformalArticleAsymptoticExtraction
open ConformalCompactCoreCutoff
open ConformalPhysicalInteractionMap
open ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity
open HuberOssermanBridge
open ManifoldConformalTestEnergy

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The literal coordinate reading of the global compact-core cutoff on end
`l`. -/
def cutoffReading {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (z : ℂ) : ℝ :=
  1 - endBump G.standing l z

theorem contDiff_cutoffReading
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) :
    ContDiff ℝ ∞ (cutoffReading G l) := by
  exact contDiff_const.sub (contDiff_endBump G.standing l)

/-- The literal coordinate cutoff depends only on the Euclidean radius. -/
theorem cutoffReading_eq_of_norm_eq
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {z w : ℂ} (hzw : ‖z‖ = ‖w‖) :
    cutoffReading G l z = cutoffReading G l w := by
  unfold cutoffReading
  rw [endBump_eq_of_norm_eq G.standing l hzw]

/-- Along the cylindrical cover the cutoff is independent of the angular
coordinate. -/
theorem cutoffReading_cylinder_eq
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t θ φ : ℝ) :
    cutoffReading G l (cylinderPunctureCoord t θ) =
      cutoffReading G l (cylinderPunctureCoord t φ) := by
  apply cutoffReading_eq_of_norm_eq G l
  rw [norm_cylinderPunctureCoord, norm_cylinderPunctureCoord]

/-- Consequently the angular derivative of the coordinate cutoff vanishes
identically. -/
theorem deriv_cutoffReading_cylinder_angular
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t θ : ℝ) :
    deriv (fun φ : ℝ ↦
      cutoffReading G l (cylinderPunctureCoord t φ)) θ = 0 := by
  have hfun : (fun φ : ℝ ↦
      cutoffReading G l (cylinderPunctureCoord t φ)) =
      fun _ : ℝ ↦ cutoffReading G l (cylinderPunctureCoord t 0) := by
    funext φ
    exact cutoffReading_cylinder_eq G l t φ 0
  rw [hfun]
  simp

/-- The longitudinal derivative is likewise independent of the chosen
angular representative. -/
theorem deriv_cutoffReading_cylinder_longitudinal_eq
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t θ φ : ℝ) :
    deriv (fun s : ℝ ↦
      cutoffReading G l (cylinderPunctureCoord s θ)) t =
      deriv (fun s : ℝ ↦
        cutoffReading G l (cylinderPunctureCoord s φ)) t := by
  congr 1
  funext s
  exact cutoffReading_cylinder_eq G l s θ φ

/-- The coordinate differential evaluated on the inward longitudinal vector
is the ordinary longitudinal derivative of the cylindrical reading. -/
theorem fderiv_cutoffReading_neg_cylinder
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t θ : ℝ) :
    fderiv ℝ (cutoffReading G l) (cylinderPunctureCoord t θ)
        (-cylinderPunctureCoord t θ) =
      deriv (fun s : ℝ ↦
        cutoffReading G l (cylinderPunctureCoord s θ)) t := by
  have houter : HasFDerivAt (cutoffReading G l)
      (fderiv ℝ (cutoffReading G l) (cylinderPunctureCoord t θ))
      (cylinderPunctureCoord t θ) :=
    ((contDiff_cutoffReading G l).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := houter.comp_hasDerivAt t
    (hasDerivAt_cylinderPunctureCoord_fst t θ)
  exact hcomp.deriv.symm

/-- The coordinate differential annihilates the angular tangent vector. -/
theorem fderiv_cutoffReading_angular_cylinder
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (t θ : ℝ) :
    fderiv ℝ (cutoffReading G l) (cylinderPunctureCoord t θ)
        (cylinderPunctureCoord t θ * (-Complex.I)) = 0 := by
  have houter : HasFDerivAt (cutoffReading G l)
      (fderiv ℝ (cutoffReading G l) (cylinderPunctureCoord t θ))
      (cylinderPunctureCoord t θ) :=
    ((contDiff_cutoffReading G l).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := houter.comp_hasDerivAt θ
    (hasDerivAt_cylinderPunctureCoord_snd t θ)
  rw [← hcomp.deriv]
  exact deriv_cutoffReading_cylinder_angular G l t θ

/-- In the real Euclidean plane, a vector orthogonal to the angular tangent
at a nonzero complex point is its radial projection. -/
private theorem eq_smul_neg_of_inner_angular_eq_zero
    (g z : ℂ) (hz : z ≠ 0)
    (h : inner ℝ g (z * (-Complex.I)) = 0) :
    g = (inner ℝ g (-z) / ‖z‖ ^ 2) • (-z) := by
  have hang : z.im * g.re - z.re * g.im = 0 := by
    have h' := h
    simp [Complex.inner] at h'
    linarith
  have hr : inner ℝ g (-z) = -(z.re * g.re + z.im * g.im) := by
    simp [Complex.inner]
  have hs : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hden : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    intro hzero
    have hre : z.re = 0 := by
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact hz (Complex.ext hre him)
  apply Complex.ext
  · rw [Complex.smul_re, Complex.neg_re, hr, hs]
    simp only [smul_eq_mul]
    field_simp
    linear_combination z.im * hang
  · rw [Complex.smul_im, Complex.neg_im, hr, hs]
    simp only [smul_eq_mul]
    field_simp
    linear_combination -z.re * hang

/-- Exact flat polar formula for pairing an arbitrary differentiable scalar
with the Riesz vector of the radial cutoff differential. -/
theorem fderiv_apply_cutoffGradient_cylinder
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (U : ℂ → ℝ) (t θ : ℝ)
    (hU : DifferentiableAt ℝ U (cylinderPunctureCoord t θ)) :
    fderiv ℝ U (cylinderPunctureCoord t θ)
        ((InnerProductSpace.toDual ℝ ℂ).symm
          (fderiv ℝ (cutoffReading G l)
            (cylinderPunctureCoord t θ))) =
      (deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s θ)) t /
        ‖cylinderPunctureCoord t θ‖ ^ 2) *
        deriv (fun s : ℝ ↦ U (cylinderPunctureCoord s θ)) t := by
  let z := cylinderPunctureCoord t θ
  let Lχ := fderiv ℝ (cutoffReading G l) z
  let g := (InnerProductSpace.toDual ℝ ℂ).symm Lχ
  have hz : z ≠ 0 := cylinderPunctureCoord_ne_zero t θ
  have hangL : Lχ (z * (-Complex.I)) = 0 := by
    exact fderiv_cutoffReading_angular_cylinder G l t θ
  have hang : inner ℝ g (z * (-Complex.I)) = 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact hangL
  have hg : g = (inner ℝ g (-z) / ‖z‖ ^ 2) • (-z) :=
    eq_smul_neg_of_inner_angular_eq_zero g z hz hang
  have hχlong : Lχ (-z) =
      deriv (fun s : ℝ ↦
        cutoffReading G l (cylinderPunctureCoord s θ)) t :=
    fderiv_cutoffReading_neg_cylinder G l t θ
  have hUcomp := hU.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_cylinderPunctureCoord_fst t θ)
  change fderiv ℝ U z g = _
  rw [hg, map_smul, smul_eq_mul, InnerProductSpace.toDual_symm_apply,
    hχlong, ← hUcomp.deriv]
  rfl

/-- The complete antisymmetric coordinate density is the cylindrical cut
flux density times the radial cutoff derivative and the inverse polar
Jacobian. -/
theorem coordinate_antisymmetric_density_cylinder
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) (U V : ℂ → ℝ) (t θ : ℝ)
    (hU : DifferentiableAt ℝ U (cylinderPunctureCoord t θ))
    (hV : DifferentiableAt ℝ V (cylinderPunctureCoord t θ)) :
    let z := cylinderPunctureCoord t θ
    let gχ := (InnerProductSpace.toDual ℝ ℂ).symm
      (fderiv ℝ (cutoffReading G l) z)
    V z * fderiv ℝ U z gχ - U z * fderiv ℝ V z gχ =
      (deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s θ)) t / ‖z‖ ^ 2) *
        (V z * deriv (fun s : ℝ ↦ U (cylinderPunctureCoord s θ)) t -
          U z * deriv (fun s : ℝ ↦ V (cylinderPunctureCoord s θ)) t) := by
  dsimp only
  rw [fderiv_apply_cutoffGradient_cylinder G l U t θ hU,
    fderiv_apply_cutoffGradient_cylinder G l V t θ hV]
  ring

private theorem grad_congr
    [RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q)]
    [IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q)]
    {f g : M → ℝ} {q : M} (h : f =ᶠ[𝓝 q] g) :
    ContGrad.grad (𝓡∂ 2) f q = ContGrad.grad (𝓡∂ 2) g q := by
  have hmv : mvfderiv (𝓡∂ 2) f q = mvfderiv (𝓡∂ 2) g q := by
    unfold mvfderiv
    rw [h.mfderiv_eq, h.self_of_nhds]
    rfl
  apply ext_inner_right ℝ
  intro w
  rw [← ContGrad.mvfderiv_eq_inner_grad (𝓡∂ 2) f q w,
    ← ContGrad.mvfderiv_eq_inner_grad (𝓡∂ 2) g q w, hmv]

/-- Near every point of an end source, the global cutoff is the pullback of
its literal coordinate reading. -/
theorem coreCutoff_eventuallyEq_pullback
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (l : J) {q : M} (hq : q ∈ (p l).source) :
    coreCutoff G.standing =ᶠ[𝓝 q]
      ManifoldTestPullback.pullback (p l) (cutoffReading G l) := by
  filter_upwards [(p l).open_source.mem_nhds hq] with y hy
  have hz := (p l).map_source hy
  have hread := coreCutoff_chartReading G.standing l hz
  rw [(p l).left_inv hy] at hread
  rw [hread]
  simp [ManifoldTestPullback.pullback, cutoffReading, hy]

/-- Exact pointwise conformal cancellation for one kernel field.  The factor
from the physical area element cancels the inverse factor in the physical
gradient of the cutoff. -/
theorem factor_mul_inner_grad_coreCutoff_eq_coordinate
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) (l : J)
    {z : ℂ} (hz : z ∈ (p l).target) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    G.factor l z *
        inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) =
      fderiv ℝ (u.1 ∘ (p l).symm) z
        ((InnerProductSpace.toDual ℝ ℂ).symm
          (fderiv ℝ (cutoffReading G l) z)) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let q := (p l).symm z
  have hq : q ∈ (p l).source := (p l).symm.map_source hz
  have hzback : p l q = z := (p l).right_inv hz
  have hfactorPos : 0 < G.factor l z := G.factor_pos l z (by
    rw [G.standing.target_eq l] at hz
    exact hz)
  have hmetric : ∀ a b : TangentSpace (𝓡∂ 2) q,
      inner ℝ (mvfderiv (𝓡∂ 2) (p l) q a)
          (mvfderiv (𝓡∂ 2) (p l) q b) =
        (G.factor l z)⁻¹ * inner ℝ a b := by
    intro a b
    have hconf := G.conformal l q hq a b
    rw [hzback] at hconf
    change _ = (G.factor l z)⁻¹ * G.metric.inner q a b
    rw [hconf]
    field_simp
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have huOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 u.1 (p l).source :=
    (hu.1.of_le (by norm_num)).contMDiffOn
  have hpSmooth : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p l) (p l).source := (G.chart_smooth l).of_le (by norm_num)
  have hpInvSmooth : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      (p l).symm (p l).target := (G.chart_inverse_smooth l).of_le (by norm_num)
  have hcutSmooth : ContDiff ℝ 1 (cutoffReading G l) :=
    (contDiff_cutoffReading G l).of_le (by norm_num)
  have henergy := ManifoldConformalTestEnergy.energy_eq_of_finrank_eq
    (𝓡∂ 2) (p := q) (W := ℂ)
      ((VectorBundle.finrank_eq ℝ Model2
        (TangentSpace (𝓡∂ 2)) q).trans (by simp))
      (p l) hpSmooth hpInvSmooth hq
      (inv_pos.mpr hfactorPos) hmetric huOn (cutoffReading G l) hcutSmooth
  have hgrad : ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q =
      ContGrad.grad (𝓡∂ 2)
        (ManifoldTestPullback.pullback (p l) (cutoffReading G l)) q :=
    grad_congr (coreCutoff_eventuallyEq_pullback G l hq)
  have hpair :
      inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 q)
          (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) q) =
        (G.factor l z)⁻¹ *
          fderiv ℝ (u.1 ∘ (p l).symm) z
            ((InnerProductSpace.toDual ℝ ℂ).symm
              (fderiv ℝ (cutoffReading G l) z)) := by
    rw [hgrad, ← ContGrad.mvfderiv_eq_inner_grad]
    simpa only [q, hzback] using henergy
  rw [hpair, ← mul_assoc, mul_inv_cancel₀ hfactorPos.ne', one_mul]

/-- The antisymmetric cutoff-gradient density has the exact flat coordinate
reading after multiplication by the physical conformal factor. -/
theorem factor_mul_antisymmetric_density_eq_coordinate
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    {z : ℂ} (hz : z ∈ (p l).target) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    G.factor l z *
        (v.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) -
          u.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z))) =
      v.1 ((p l).symm z) *
          fderiv ℝ (u.1 ∘ (p l).symm) z
            ((InnerProductSpace.toDual ℝ ℂ).symm
              (fderiv ℝ (cutoffReading G l) z)) -
        u.1 ((p l).symm z) *
          fderiv ℝ (v.1 ∘ (p l).symm) z
            ((InnerProductSpace.toDual ℝ ℂ).symm
              (fderiv ℝ (cutoffReading G l) z)) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have huEq := factor_mul_inner_grad_coreCutoff_eq_coordinate order G u l hz
  have hvEq := factor_mul_inner_grad_coreCutoff_eq_coordinate order G v l hz
  calc
    G.factor l z *
        (v.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) -
          u.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z))) =
        v.1 ((p l).symm z) *
            (G.factor l z *
              inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
                (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z))) -
          u.1 ((p l).symm z) *
            (G.factor l z *
              inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
                (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z))) := by
          ring
    _ = _ := by rw [huEq, hvEq]

/-- On a literal cylinder point inside an end chart, the physical
antisymmetric cutoff density is exactly the cylindrical cut-flux density
times the radial cutoff derivative and inverse polar Jacobian. -/
theorem factor_mul_antisymmetric_density_cylinder
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u v : HarmonicSpace order G) (l : J)
    (t θ : ℝ) (ht : Real.exp (-t) < R l) :
    letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨(metricAtOne G.metric).inner,
        (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let z := cylinderPunctureCoord t θ
    G.factor l z *
        (v.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) u.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z)) -
          u.1 ((p l).symm z) *
            inner ℝ (ContGrad.grad (𝓡∂ 2) v.1 ((p l).symm z))
              (ContGrad.grad (𝓡∂ 2) (coreCutoff G.standing) ((p l).symm z))) =
      (deriv (fun s : ℝ ↦
          cutoffReading G l (cylinderPunctureCoord s θ)) t / ‖z‖ ^ 2) *
        ((v.1 ∘ (p l).symm) z *
            deriv (fun s : ℝ ↦
              (u.1 ∘ (p l).symm) (cylinderPunctureCoord s θ)) t -
          (u.1 ∘ (p l).symm) z *
            deriv (fun s : ℝ ↦
              (v.1 ∘ (p l).symm) (cylinderPunctureCoord s θ)) t) := by
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨(metricAtOne G.metric).inner,
      (metricAtOne G.metric).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let z := cylinderPunctureCoord t θ
  have hz : z ∈ (p l).target := by
    rw [G.standing.target_eq l]
    constructor
    · simpa [z, Metric.mem_ball, dist_zero_right,
        norm_cylinderPunctureCoord] using ht
    · simpa [z] using cylinderPunctureCoord_ne_zero t θ
  have hu := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) u.1).mp u.property
  have hv := (mem_paperHarmonicSpace_iff
    (𝓡∂ 2) order R p (metricAtOne G.metric) v.1).mp v.property
  have huRead : ContDiffOn ℝ ∞ (u.1 ∘ (p l).symm) (p l).target := by
    exact (hu.1.contMDiffOn.comp (G.chart_inverse_smooth l)
      (fun y hy ↦ (p l).map_target hy)).contDiffOn
  have hvRead : ContDiffOn ℝ ∞ (v.1 ∘ (p l).symm) (p l).target := by
    exact (hv.1.contMDiffOn.comp (G.chart_inverse_smooth l)
      (fun y hy ↦ (p l).map_target hy)).contDiffOn
  have huDiff : DifferentiableAt ℝ (u.1 ∘ (p l).symm) z :=
    (huRead.contDiffAt ((p l).open_target.mem_nhds hz)).differentiableAt (by simp)
  have hvDiff : DifferentiableAt ℝ (v.1 ∘ (p l).symm) z :=
    (hvRead.contDiffAt ((p l).open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [factor_mul_antisymmetric_density_eq_coordinate order G u v l hz]
  exact coordinate_antisymmetric_density_cylinder G l
    (u.1 ∘ (p l).symm) (v.1 ∘ (p l).symm) t θ huDiff hvDiff

end SteklovLean.ConformalEndCutoffCoordinateFlux

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalEndCutoffCoordinateFlux.factor_mul_antisymmetric_density_eq_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalEndCutoffCoordinateFlux.factor_mul_antisymmetric_density_eq_coordinate

/-- info: 'SteklovLean.ConformalEndCutoffCoordinateFlux.factor_mul_antisymmetric_density_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalEndCutoffCoordinateFlux.factor_mul_antisymmetric_density_cylinder
