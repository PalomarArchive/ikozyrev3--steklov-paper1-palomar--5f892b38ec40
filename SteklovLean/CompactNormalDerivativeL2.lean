module

public import SteklovLean.WeakC1NormalInversion

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators
namespace SteklovLean.CompactNormalDerivativeL2
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakLocalMultiplier

/-- The full normal inversion formula is L2 on a compact that may meet the
boundary. Derivatives are taken within the full coefficient domain. -/
theorem inversion (μ : Measure CoordinatePlane) {S K : Set CoordinatePlane}
    (hK : IsCompact K) (hKS : K ⊆ S) (hS : UniqueDiffOn ℝ S)
    (a b f₀ f₁ G H : CoordinatePlane → ℝ)
    (ha : ContDiffOn ℝ 1 a S) (hb : ContDiffOn ℝ 1 b S) (hn : ∀ x ∈ S, a x ≠ 0)
    (hf₀ : MemLp f₀ 2 (μ.restrict K)) (hf₁ : MemLp f₁ 2 (μ.restrict K))
    (hG : MemLp G 2 (μ.restrict K)) (hH : MemLp H 2 (μ.restrict K)) :
    MemLp (fun x ↦ (a x)⁻¹*(G x-(b x*H x+f₁ x*fderivWithin ℝ b S x (coordinateAxis 0))) +
      (a x*f₀ x)*fderivWithin ℝ (fun y ↦ (a y)⁻¹) S x (coordinateAxis 0)) 2 (μ.restrict K) := by
  have hi : ContDiffOn ℝ 1 (fun x ↦ (a x)⁻¹) S := ha.inv hn
  have hbD : ContinuousOn (fun x ↦ fderivWithin ℝ b S x (coordinateAxis 0)) K :=
    ((hb.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const).mono hKS
  have hiD : ContinuousOn (fun x ↦ fderivWithin ℝ (fun y ↦ (a y)⁻¹) S x (coordinateAxis 0)) K :=
    ((hi.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const).mono hKS
  have hbH := memLp_mul_continuousOn_restrict_compact hH hK (hb.continuousOn.mono hKS)
  have hbF := memLp_mul_continuousOn_restrict_compact hf₁ hK hbD
  have hmain := memLp_mul_continuousOn_restrict_compact (hG.sub (hbH.add hbF)) hK
    (hi.continuousOn.mono hKS)
  have hlast := memLp_mul_continuousOn_restrict_compact
    (memLp_mul_continuousOn_restrict_compact hf₀ hK (ha.continuousOn.mono hKS)) hK hiD
  simpa only [Pi.add_def, Pi.sub_def, Pi.neg_def, mul_comm] using hmain.add hlast

/-- The normal flux expression from the divergence equation is L2 on the
whole compact, using true full-domain C1 coefficient derivatives. -/
theorem flux (μ : Measure CoordinatePlane) {S K : Set CoordinatePlane}
    (hK : IsCompact K) (hKS : K ⊆ S) (hS : UniqueDiffOn ℝ S)
    (a : Fin 2 → CoordinatePlane → ℝ) (J H : Fin 2 → CoordinatePlane → ℝ)
    (R : CoordinatePlane → ℝ) (ha : ∀ j, ContDiffOn ℝ 1 (a j) S)
    (hJ : ∀ j, MemLp (J j) 2 (μ.restrict K)) (hH : ∀ j, MemLp (H j) 2 (μ.restrict K))
    (hR : MemLp R 2 (μ.restrict K)) :
    MemLp (fun x ↦ -R x-∑ j : Fin 2, (a j x*H j x+J j x*
      fderivWithin ℝ (a j) S x (coordinateAxis 1))) 2 (μ.restrict K) := by
  have ht (j : Fin 2) : MemLp (fun x ↦ a j x*H j x+J j x*
      fderivWithin ℝ (a j) S x (coordinateAxis 1)) 2 (μ.restrict K) := by
    have hd : ContinuousOn (fun x ↦ fderivWithin ℝ (a j) S x (coordinateAxis 1)) K :=
      (((ha j).continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const).mono hKS
    have hh := memLp_mul_continuousOn_restrict_compact (hH j) hK ((ha j).continuousOn.mono hKS)
    have hj := memLp_mul_continuousOn_restrict_compact (hJ j) hK hd
    simpa only [Pi.add_def, Pi.sub_def, Pi.neg_def, mul_comm] using hh.add hj
  simpa only [Fin.sum_univ_two, Pi.add_def, Pi.sub_def, Pi.neg_def] using hR.neg.sub ((ht 0).add (ht 1))

end SteklovLean.CompactNormalDerivativeL2

/-- info: 'SteklovLean.CompactNormalDerivativeL2.inversion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactNormalDerivativeL2.inversion

/-- info: 'SteklovLean.CompactNormalDerivativeL2.flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactNormalDerivativeL2.flux
