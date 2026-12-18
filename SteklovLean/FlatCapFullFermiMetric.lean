module

public import SteklovLean.FlatCapFermiSeamMetric
public import SteklovLean.ConformalExtendedMetricTensor

@[expose] public section

/-! A genuine smooth metric on a two-sided Fermi strip, with exact Cartesian agreement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.FlatCapFullFermiMetric
open FlatCapFullWarping FlatCapFermiSeamMetric
abbrev Plane := ℝ × ℝ

def tensor (φ : Plane → ℝ) (c : ℝ) (p : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  ConformalExtendedMetricTensor.tensor (fun _ => 1) (fun _ => 0)
    (fun q => (SmoothFlatCapCoefficient.coefficient φ c q)^2) p

theorem tensor_apply (φ : Plane → ℝ) (c : ℝ) (p v w : Plane) :
    tensor φ c p v w = v.1*w.1 + (SmoothFlatCapCoefficient.coefficient φ c p)^2*v.2*w.2 := by
  simp only [tensor,ConformalExtendedMetricTensor.tensor_apply,one_mul,zero_mul,add_zero]

theorem tensor_smooth (φ : Plane → ℝ) (c : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (tensor φ c) := by
  rw [← contDiffOn_univ]
  exact ConformalExtendedMetricTensor.tensor_smooth contDiffOn_const contDiffOn_const
    ((SmoothFlatCapCoefficient.smooth φ c hφ).pow 2).contDiffOn

/-- Full bilinear equality holds on BOTH sides of the seam, up to the
excluded polar center, using the actual interpolated coefficient. -/
theorem cartesian_pullback (φ : Plane → ℝ) (c : ℝ)
    (hper : ∀ u θ, φ (u,θ+2*Real.pi) = φ (u,θ))
    (p v w : Plane) (hp : p.1 < outerRadius c) :
    FlatCapCartesianTensor.metricInner φ c (fermiToCartesian c p)
      (fderiv ℝ (fermiToCartesian c) p v) (fderiv ℝ (fermiToCartesian c) p w) =
      tensor φ c p v w := by
  have hρ : 0 < outerRadius c - p.1 := sub_pos.mpr hp
  have hcoeff : radialCoefficient φ c (outerRadius c-p.1,p.2) =
      SmoothFlatCapCoefficient.coefficient φ c p := by
    simp only [radialCoefficient,sub_sub_cancel,Prod.mk.eta]
  have hdiag (z : Plane) :
      FlatCapCartesianTensor.metricInner φ c (fermiToCartesian c p)
        (fderiv ℝ (fermiToCartesian c) p z) (fderiv ℝ (fermiToCartesian c) p z) =
        z.1^2 + (SmoothFlatCapCoefficient.coefficient φ c p*z.2)^2 := by
    rw [show p = (p.1,p.2) from rfl,fderiv_fermiToCartesian_apply]
    change FlatCapCartesianTensor.metricInner φ c
      (PolarCoverGeometry.polarMap (outerRadius c-p.1,p.2))
      (fderiv ℝ PolarCoverGeometry.polarMap (outerRadius c-p.1,p.2) (-z.1,z.2))
      (fderiv ℝ PolarCoverGeometry.polarMap (outerRadius c-p.1,p.2) (-z.1,z.2)) = _
    rw [FlatCapCartesianTensor.metricInner_polar_pullback c _ _ _ _ hρ hper,hcoeff]
    ring
  let G := fderiv ℝ (fermiToCartesian c) p
  let x := fermiToCartesian c p
  have hpolar : 2*FlatCapCartesianTensor.metricInner φ c x (G v) (G w) =
      FlatCapCartesianTensor.metricInner φ c x (G (v+w)) (G (v+w)) -
      FlatCapCartesianTensor.metricInner φ c x (G v) (G v) -
      FlatCapCartesianTensor.metricInner φ c x (G w) (G w) := by
    rw [map_add]
    simp only [map_add,add_apply]
    rw [FlatCapCartesianTensor.metricInner_symm φ c x (G w) (G v)]
    ring
  rw [hdiag (v+w),hdiag v,hdiag w] at hpolar
  simp only [Prod.fst_add,Prod.snd_add] at hpolar
  rw [tensor_apply]
  change FlatCapCartesianTensor.metricInner φ c x (G v) (G w) = _
  nlinarith [hpolar]

theorem tensor_old (φ : Plane → ℝ) (c : ℝ) (p v w : Plane) (hp : p.1 ≤ 0) :
    tensor φ c p v w = v.1*w.1 + (φ p)^2*v.2*w.2 := by
  rw [tensor_apply,SmoothFlatCapCoefficient.old_side φ c p.1 p.2 hp]

/-- The old matching interval is explicit; the positive side reaches every
noncentral Fermi point of the cap. -/
def strip (ε c : ℝ) : Set Plane := Ioo (-ε) (outerRadius c) ×ˢ univ

theorem strip_open (ε c : ℝ) : IsOpen (strip ε c) := isOpen_Ioo.prod isOpen_univ

theorem seam_mem_strip {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (θ : ℝ) :
    (0,θ) ∈ strip ε c := by
  exact ⟨⟨by linarith,by dsimp [outerRadius]; linarith⟩,mem_univ _⟩

theorem coefficient_ne_zero {φ : Plane → ℝ} {ε c : ℝ} (hc : 0 < c)
    (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    {p : Plane} (hp : p ∈ strip ε c) : SmoothFlatCapCoefficient.coefficient φ c p ≠ 0 := by
  by_cases ht : p.1 ≤ 0
  · rw [SmoothFlatCapCoefficient.old_side φ c p.1 p.2 ht]
    exact hold p.1 ⟨hp.1.1.le,ht⟩ p.2
  · exact ne_of_gt (SmoothFlatCapCoefficient.positive hc (le_of_not_ge ht) hp.1.2
      (fun u hu => hnew u hu p.2))

theorem tensor_pos {φ : Plane → ℝ} {ε c : ℝ} (hc : 0 < c)
    (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ))
    {p : Plane} (hp : p ∈ strip ε c) (v : Plane) (hv : v ≠ 0) :
    0 < tensor φ c p v v := by
  have hk := coefficient_ne_zero hc hold hnew hp
  have hh := ConformalLocalMetricExtension.quadratic_pos
    (A := (1 : ℝ)) (B := 0) (C := (SmoothFlatCapCoefficient.coefficient φ c p)^2)
    (x := v.1) (y := v.2) (by norm_num) (by simpa using sq_pos_of_ne_zero hk) hv
  simpa only [tensor_apply,one_mul,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,pow_two,mul_assoc] using hh

/-- Smooth positive metric on a genuine two-sided neighborhood of every seam point. -/
def metric (φ : Plane → ℝ) (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (hφ : ContDiff ℝ ∞ φ)
    (hold : ∀ u ∈ Icc (-ε) 0, ∀ θ, φ (u,θ) ≠ 0)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < φ (u,θ)) :
    letI := ConformalExtendedMetricTensor.regionChartedSpace (strip ε c) (strip_open ε c)
      ⟨(0,0),seam_mem_strip hε hc 0⟩
    letI := ConformalExtendedMetricTensor.regionIsManifold (strip ε c) (strip_open ε c)
      ⟨(0,0),seam_mem_strip hε hc 0⟩
    ContMDiffRiemannianMetric 𝓘(ℝ,Plane) ∞ Plane (TangentSpace 𝓘(ℝ,Plane) : strip ε c → Type) := by
  apply ConformalExtendedMetricTensor.regionMetric (fun _ => 1) (fun _ => 0)
    (fun p => (SmoothFlatCapCoefficient.coefficient φ c p)^2) (strip ε c) (strip_open ε c)
    ⟨(0,0),seam_mem_strip hε hc 0⟩ contDiffOn_const contDiffOn_const
    ((SmoothFlatCapCoefficient.smooth φ c hφ).pow 2).contDiffOn
  intro p hp v hv
  have hh := tensor_pos hc hold hnew hp v hv
  simpa only [tensor,ConformalExtendedMetricTensor.tensor_self] using hh

end SteklovLean.FlatCapFullFermiMetric

/-- info: 'SteklovLean.FlatCapFullFermiMetric.cartesian_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFullFermiMetric.cartesian_pullback
/-- info: 'SteklovLean.FlatCapFullFermiMetric.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FlatCapFullFermiMetric.metric
