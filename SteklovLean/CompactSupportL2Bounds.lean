module

public import SteklovLean.DilationCoefficientSeminorms
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! True L2 coefficient/source bounds from a fixed compact support. -/
noncomputable section
open MeasureTheory Set
open scoped SchwartzMap LineDeriv Laplacian
namespace SteklovLean.CompactSupportL2Bounds
open BeltramiH2ProductDerivative

def supportConstant (K : Set ℂ) (hK : IsCompact K) : ℝ :=
  ‖indicatorConstLp (μ := (volume : Measure ℂ)) 2 hK.measurableSet
    hK.measure_lt_top.ne (1:ℂ)‖

/-- Actual fixed-support volume gives a finite L2 bound from the true uniform
coefficient seminorm; the measure is not replaced by a probability measure. -/
theorem norm_le_size {K : Set ℂ} (hK : IsCompact K) (m : 𝓢(ℂ,ℂ))
    (hs : tsupport (m : ℂ → ℂ) ⊆ K) :
    ‖m.toLp 2 volume‖ ≤ size m * supportConstant K hK := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [m.coeFn_toLp 2 volume,
    indicatorConstLp_coeFn (μ := (volume : Measure ℂ)) (p := 2)
      (hs := hK.measurableSet) (hμs := hK.measure_lt_top.ne) (c := (1:ℂ))] with z hm hi
  rw [hm,hi]
  by_cases hz : z ∈ K
  · simp only [indicator_of_mem hz, norm_one, mul_one]
    exact m.norm_le_seminorm ℂ z
  · have hm0 : m z=0 := image_eq_zero_of_notMem_tsupport (fun ht ↦ hz (hs ht))
    simp only [hm0,norm_zero,indicator_of_notMem hz,norm_zero,mul_zero,le_refl]

theorem laplace_norm_le_sizes {K : Set ℂ} (hK : IsCompact K) (m : 𝓢(ℂ,ℂ))
    (hs : tsupport (m : ℂ → ℂ) ⊆ K) :
    ‖(Δ m : 𝓢(ℂ,ℂ)).toLp 2 volume‖ ≤
      (size (∂_{(1:ℂ)} (∂_{(1:ℂ)} m)) + size (∂_{Complex.I} (∂_{Complex.I} m))) *
        supportConstant K hK := by
  have h0 : tsupport ((∂_{(1:ℂ)} (∂_{(1:ℂ)} m) : 𝓢(ℂ,ℂ)) : ℂ → ℂ) ⊆ K :=
    (SchwartzMap.tsupport_lineDerivOp_subset 1 _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset 1 m).trans hs)
  have hI : tsupport ((∂_{Complex.I} (∂_{Complex.I} m) : 𝓢(ℂ,ℂ)) : ℂ → ℂ) ⊆ K :=
    (SchwartzMap.tsupport_lineDerivOp_subset Complex.I _).trans
      ((SchwartzMap.tsupport_lineDerivOp_subset Complex.I m).trans hs)
  have hd : (Δ m : 𝓢(ℂ,ℂ)) = ∂_{(1:ℂ)} (∂_{(1:ℂ)} m) + ∂_{Complex.I} (∂_{Complex.I} m) := by
    rw [SchwartzMap.laplacian_eq_sum Complex.orthonormalBasisOneI]
    simp only [Fin.sum_univ_two,Complex.coe_orthonormalBasisOneI,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [hd]
  change ‖(SchwartzMap.toLpCLM ℂ ℂ 2 volume)
    (∂_{(1:ℂ)} (∂_{(1:ℂ)} m) + ∂_{Complex.I} (∂_{Complex.I} m))‖ ≤ _
  rw [map_add]
  have ht := (norm_add_le _ _).trans
    (add_le_add (norm_le_size hK _ h0) (norm_le_size hK _ hI))
  simpa only [add_mul,SchwartzMap.toLpCLM_apply] using! ht
end SteklovLean.CompactSupportL2Bounds
/-- info: 'SteklovLean.CompactSupportL2Bounds.norm_le_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2Bounds.norm_le_size
/-- info: 'SteklovLean.CompactSupportL2Bounds.laplace_norm_le_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactSupportL2Bounds.laplace_norm_le_sizes
