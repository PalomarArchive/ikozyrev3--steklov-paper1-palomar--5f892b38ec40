module

public import SteklovLean.BeltramiH2Multiplication

@[expose] public section

/-! Actual H2 resolvent with quantitative bound from coefficient derivative seminorms. -/
noncomputable section
open MeasureTheory Filter FourierTransform
open scoped SchwartzMap
namespace SteklovLean.BeltramiH2Resolvent
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2ProductDerivative
open BeltramiH2Multiplication BeltramiH2Bessel

def coordinateT (m : 𝓢(ℂ,ℂ)) : PlaneL2 →L[ℂ] PlaneL2 :=
  (mulCoordinates m).comp (multiplier symbol symbol_memLp)

theorem coordinateT_bound (m : 𝓢(ℂ,ℂ)) : ‖coordinateT m‖ ≤ bound m := by
  have hM : ‖mulCoordinates m‖ ≤ bound m :=
    ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg m) (mulCoordinates_bound m)
  have hB := multiplier_bound symbol symbol_memLp zero_le_one (fun ξ ↦ (norm_symbol ξ).le)
  calc
    ‖coordinateT m‖ ≤ ‖mulCoordinates m‖ * ‖multiplier symbol symbol_memLp‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ bound m * 1 := mul_le_mul hM hB (norm_nonneg _) (bound_nonneg m)
    _ = _ := mul_one _

theorem decode_coordinateT (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (g : PlaneL2) : decode (coordinateT m g) = mulOp m (beurling (decode g)) := by
  change decode (mulCoordinates m (multiplier symbol symbol_memLp g)) = _
  rw [decode_mulCoordinates m hm, ← beurling_decode]

/-- Actual H2 solution of the inhomogeneous physical Beltrami resolvent, with
an explicit weighted norm bound and uniqueness among ALL L2 solutions.
The smallness premise concerns actual coefficient derivative seminorms. -/
theorem exists_h2_solution (m : 𝓢(ℂ,ℂ)) (hm : HasCompactSupport (m : ℂ → ℂ))
    (hq : bound m < 1) (g0 : PlaneL2) :
    ∃ h : PlaneL2, h - mulOp m (beurling h) = decode g0 ∧
      (∃ hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume,
        ‖hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h)‖ ≤
          ‖g0‖ / (1-bound m)) ∧
      (∀ h' : PlaneL2, h' - mulOp m (beurling h') = decode g0 → h'=h) := by
  have hT := coordinateT_bound m
  have hi : IsUnit (1-coordinateT m) :=
    (Units.oneSub (coordinateT m) (hT.trans_lt hq)).isUnit
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hi
  obtain ⟨g,hg⟩ := hbij.2 g0
  change g - coordinateT m g = g0 at hg
  have hnormT : ‖coordinateT m g‖ ≤ bound m * ‖g‖ :=
    ((coordinateT m).le_opNorm g).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg g))
  have hge : g = g0 + coordinateT m g := sub_eq_iff_eq_add.mp hg
  have hgn : ‖g‖ ≤ ‖g0‖ + bound m * ‖g‖ := by
    calc
      ‖g‖ = ‖g0+coordinateT m g‖ := congrArg norm hge
      _ ≤ ‖g0‖+‖coordinateT m g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hnormT
  have hgb : ‖g‖ ≤ ‖g0‖/(1-bound m) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    nlinarith
  have he : decode g - mulOp m (beurling (decode g)) = decode g0 := by
    have hd := congrArg decode hg
    rw [map_sub] at hd
    rw [decode_coordinateT m hm] at hd
    exact hd
  have hsize : size m ≤ bound m := by
    unfold bound
    apply le_add_of_nonneg_right
    unfold factor productConstant size
    positivity
  have hb : ∀ z : ℂ, ‖m z‖ ≤ bound m := fun z ↦ (m.norm_le_seminorm ℂ z).trans hsize
  obtain ⟨hbase,hbaseeq,hunique⟩ := existsUnique_solution m (m.memLp ⊤ volume)
    (bound_nonneg m) hq hb (decode g0)
  refine ⟨decode g,he,⟨weighted_decode_memLp g,?_⟩,?_⟩
  · rw [weighted_decode_norm]
    exact hgb
  · intro h' he'
    exact (hunique h' he').trans (hunique (decode g) he).symm
end SteklovLean.BeltramiH2Resolvent
/-- info: 'SteklovLean.BeltramiH2Resolvent.coordinateT_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Resolvent.coordinateT_bound
/-- info: 'SteklovLean.BeltramiH2Resolvent.decode_coordinateT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Resolvent.decode_coordinateT
/-- info: 'SteklovLean.BeltramiH2Resolvent.exists_h2_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2Resolvent.exists_h2_solution
