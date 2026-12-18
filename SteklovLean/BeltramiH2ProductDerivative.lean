module

public import SteklovLean.BeltramiH2SecondDerivative
public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.ModelLocalizationLeibniz
public import SteklovLean.Elliptic

@[expose] public section

/-! True variable-coefficient product second derivatives in quantitative H2 coordinates. -/
noncomputable section
open MeasureTheory Filter FourierTransform TemperedDistribution SchwartzMap
open scoped SchwartzMap LineDeriv Laplacian
namespace SteklovLean.BeltramiH2ProductDerivative
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Derivative
open BeltramiH2SecondDerivative BeltramiTemperedPrimitive

def size (m : 𝓢(ℂ,ℂ)) : ℝ := SchwartzMap.seminorm ℂ 0 0 m

def mulOp (m : 𝓢(ℂ,ℂ)) : PlaneL2 →L[ℂ] PlaneL2 := multiplier m (m.memLp ⊤ volume)

theorem mulOp_bound (m : 𝓢(ℂ,ℂ)) (f : PlaneL2) : ‖mulOp m f‖ ≤ size m * ‖f‖ := by
  exact ((mulOp m).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right
      (multiplier_bound _ _ (apply_nonneg _ _) (m.norm_le_seminorm ℂ)) (norm_nonneg f))

/-- Actual Leibniz second-derivative slot, all terms genuine bounded L2 operators. -/
def productSecond (m : 𝓢(ℂ,ℂ)) (v : ℂ) : PlaneL2 →L[ℂ] PlaneL2 :=
  (mulOp (∂_{v} (∂_{v} m))).comp decode +
    (2:ℂ) • (mulOp (∂_{v} m)).comp (derivative v) + (mulOp m).comp (second v v)

/-- Explicit finite bound in ACTUAL coefficient derivative seminorms. -/
def productConstant (m : 𝓢(ℂ,ℂ)) (v : ℂ) : ℝ :=
  size (∂_{v} (∂_{v} m)) + 2 * size (∂_{v} m) * (2 * Real.pi * ‖v‖) +
    size m * ((2 * Real.pi)^2 * ‖v‖ * ‖v‖)

theorem productSecond_bound (m : 𝓢(ℂ,ℂ)) (v : ℂ) (g : PlaneL2) :
    ‖productSecond m v g‖ ≤ productConstant m v * ‖g‖ := by
  have hA := (mulOp_bound (∂_{v} (∂_{v} m)) (decode g)).trans
    (mul_le_mul_of_nonneg_left (decode_bound g) (apply_nonneg _ _))
  have hB := (mulOp_bound (∂_{v} m) (derivative v g)).trans
    (mul_le_mul_of_nonneg_left (derivative_bound v g) (apply_nonneg _ _))
  have hC := (mulOp_bound m (second v v g)).trans
    (mul_le_mul_of_nonneg_left (second_bound v v g) (apply_nonneg _ _))
  change ‖mulOp (∂_{v} (∂_{v} m)) (decode g) +
    (2:ℂ) • mulOp (∂_{v} m) (derivative v g) + mulOp m (second v v g)‖ ≤ _
  have ht := (norm_add_le (mulOp (∂_{v} (∂_{v} m)) (decode g) +
    (2:ℂ) • mulOp (∂_{v} m) (derivative v g)) (mulOp m (second v v g))).trans
    (add_le_add (norm_add_le _ _) (le_refl _))
  rw [norm_smul, show ‖(2:ℂ)‖=2 by norm_num] at ht
  have htwo := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤2)
  have hb := ht.trans (add_le_add (add_le_add hA htwo) hC)
  unfold productConstant
  nlinarith

/-- The coefficient-times-decode product has the displayed TRUE spatial
second derivative, rather than independent coefficient-dependent jets. -/
theorem productSecond_identity (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (v : ℂ) (g : PlaneL2) :
    ∂_{v} (∂_{v} (Lp.toTemperedDistribution (mulOp m (decode g)))) =
      Lp.toTemperedDistribution (productSecond m v g) := by
  have hD : (fun x : ℂ ↦ fderiv ℝ m x v) = ((∂_{v} m : 𝓢(ℂ,ℂ)) : ℂ → ℂ) := by
    funext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hDD : (fun x : ℂ ↦ fderiv ℝ (fun y ↦ fderiv ℝ m y v) x v) =
      ((∂_{v} (∂_{v} m) : 𝓢(ℂ,ℂ)) : ℂ → ℂ) := by
    rw [hD]
    funext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show Lp.toTemperedDistribution (mulOp m (decode g)) =
    smulLeftCLM ℂ (m : ℂ → ℂ) (Lp.toTemperedDistribution (decode g)) from
      multiplier_distribution m (m.memLp ⊤ volume) m.hasTemperateGrowth (decode g)]
  rw [ModelLocalizationLeibniz.lineDerivOp_lineDerivOp_smulLeftCLM v hm m.smooth',
    hDD,hD,second_identity,derivative_identity]
  change _ = (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
    (mulOp (∂_{v} (∂_{v} m)) (decode g) + (2:ℂ) •
      mulOp (∂_{v} m) (derivative v g) + mulOp m (second v v g))
  rw [map_add,map_add,map_smul]
  change _ = Lp.toTemperedDistribution (mulOp (∂_{v} (∂_{v} m)) (decode g)) +
    (2:ℂ) • Lp.toTemperedDistribution (mulOp (∂_{v} m) (derivative v g)) +
      Lp.toTemperedDistribution (mulOp m (second v v g))
  rw [show Lp.toTemperedDistribution (mulOp (∂_{v} (∂_{v} m)) (decode g)) = _ from
      multiplier_distribution _ ((∂_{v} (∂_{v} m)).memLp ⊤ volume)
        (∂_{v} (∂_{v} m)).hasTemperateGrowth (decode g),
    show Lp.toTemperedDistribution (mulOp (∂_{v} m) (derivative v g)) = _ from
      multiplier_distribution _ ((∂_{v} m).memLp ⊤ volume) (∂_{v} m).hasTemperateGrowth (derivative v g),
    show Lp.toTemperedDistribution (mulOp m (second v v g)) = _ from
      multiplier_distribution m (m.memLp ⊤ volume) m.hasTemperateGrowth (second v v g)]
/-- Actual bounded Laplacian slot for multiplication by the variable coefficient. -/
def productLaplace (m : 𝓢(ℂ,ℂ)) : PlaneL2 →L[ℂ] PlaneL2 :=
  productSecond m 1 + productSecond m Complex.I

theorem productLaplace_bound (m : 𝓢(ℂ,ℂ)) (g : PlaneL2) :
    ‖productLaplace m g‖ ≤ (productConstant m 1 + productConstant m Complex.I) * ‖g‖ := by
  change ‖productSecond m 1 g + productSecond m Complex.I g‖ ≤ _
  have ht := (norm_add_le _ _).trans
    (add_le_add (productSecond_bound m 1 g) (productSecond_bound m Complex.I g))
  simpa only [add_mul] using ht

theorem productLaplace_identity (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (g : PlaneL2) :
    Δ (Lp.toTemperedDistribution (mulOp m (decode g))) =
      Lp.toTemperedDistribution (productLaplace m g) := by
  rw [TemperedDistribution.laplacian_eq_sum Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [productSecond_identity m hm,productSecond_identity m hm]
  change Lp.toTemperedDistribution (productSecond m 1 g) +
    Lp.toTemperedDistribution (productSecond m Complex.I g) =
    Lp.toTemperedDistribution (productSecond m 1 g + productSecond m Complex.I g)
  exact (map_add (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) _ _).symm

/-- The literal physical-space product belongs to genuine H2. No output
weighted-regularity hypothesis is supplied: the constructed L2 Laplacian and
true elliptic gain supply it. Its quantitative coordinate bound is separate. -/
theorem product_memSobolev (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (g : PlaneL2) : MemSobolev 2 2 (Lp.toTemperedDistribution (mulOp m (decode g))) := by
  have h0 : MemSobolev 0 2 (Lp.toTemperedDistribution (mulOp m (decode g))) :=
    memSobolev_zero_iff.mpr ⟨_,rfl⟩
  have hD : MemSobolev 0 2 (Δ (Lp.toTemperedDistribution (mulOp m (decode g)))) := by
    rw [productLaplace_identity m hm]
    exact memSobolev_zero_iff.mpr ⟨_,rfl⟩
  simpa using Elliptic.memSobolev_of_laplacian h0 hD

end SteklovLean.BeltramiH2ProductDerivative
/-- info: 'SteklovLean.BeltramiH2ProductDerivative.mulOp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.mulOp_bound
/-- info: 'SteklovLean.BeltramiH2ProductDerivative.productSecond_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.productSecond_bound
/-- info: 'SteklovLean.BeltramiH2ProductDerivative.productSecond_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.productSecond_identity

/-- info: 'SteklovLean.BeltramiH2ProductDerivative.productLaplace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.productLaplace_bound
/-- info: 'SteklovLean.BeltramiH2ProductDerivative.productLaplace_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.productLaplace_identity
/-- info: 'SteklovLean.BeltramiH2ProductDerivative.product_memSobolev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2ProductDerivative.product_memSobolev
