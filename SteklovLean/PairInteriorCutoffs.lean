module

public import SteklovLean.ImmersionPairFluxBounds

@[expose] public section

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace SteklovLean.PairInteriorCutoffs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (b : Basis (Fin 2) ℝ E)

/-- The model cutoff becomes a genuine smooth compact pair cutoff with its
support transported by the actual basis map. -/
theorem transport (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ContDiff ℝ ∞ (fun y ↦ η ((BasisPairJacobian.toPair b).symm y)) ∧
    HasCompactSupport (fun y ↦ η ((BasisPairJacobian.toPair b).symm y)) ∧
    tsupport (fun y ↦ η ((BasisPairJacobian.toPair b).symm y)) ⊆
      BasisPairJacobian.toPair b '' tsupport η := by
  have hs : tsupport (fun y ↦ η ((BasisPairJacobian.toPair b).symm y)) ⊆
      BasisPairJacobian.toPair b '' tsupport η := by
    intro y hy
    have hh := tsupport_comp_subset_preimage η (BasisPairJacobian.toPair b).symm.continuous hy
    exact ⟨(BasisPairJacobian.toPair b).symm y, hh, (BasisPairJacobian.toPair b).apply_symm_apply y⟩
  exact ⟨hη.comp (BasisPairJacobian.toPair b).symm.contDiff,
    (hc.image (BasisPairJacobian.toPair b).continuous).of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

/-- One positive bound for the sum of squared actual pair cutoff derivatives
is derived from smoothness and compactness. -/
theorem derivative_bound (η : ℝ × ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ D : ℝ, 0 < D ∧ ∀ y ∈ K,
      (∑ i : Fin 2, (fderiv ℝ η y (BasisPairJacobian.toPair b (b i)))^2) ≤ D := by
  have hd (i : Fin 2) : Continuous (fun y ↦ (fderiv ℝ η y (BasisPairJacobian.toPair b (b i)))^2) :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((hd 0).add (hd 1)).continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro y hy
  have he := (le_abs_self ((fderiv ℝ η y (BasisPairJacobian.toPair b (b 0)))^2+
    (fderiv ℝ η y (BasisPairJacobian.toPair b (b 1)))^2)).trans
    (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hB y hy)
  simpa only [Fin.sum_univ_two] using he.trans (le_max_left B 1)

/-- Nested model cutoffs and the actual pair energy cutoff are chosen
jointly. The model scalar cutoff is flat at both endpoints on the pair
energy support for one uniform small displacement allowance. -/
theorem nested {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ (r : ℝ) (ψ : E → ℝ) (η : ℝ × ℝ → ℝ) (δ D : ℝ),
      0 < r ∧ 0 < δ ∧ 0 < D ∧
      IsCompact (Metric.closedBall x (4*r)) ∧ Convex ℝ (Metric.closedBall x (4*r)) ∧
      Metric.closedBall x (4*r) ⊆ U ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.closedBall x (4*r) ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x r, η y = 1) ∧
      (∀ y, η y^2 ≤ 1) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r),
        (∑ i : Fin 2, (fderiv ℝ η y (BasisPairJacobian.toPair b (b i)))^2) ≤ D) ∧
      ∀ y ∈ tsupport η, ∀ (v : ℝ × ℝ) (h : ℝ), ‖h•v‖ < δ →
        (ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1) ∧
        (ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm (y+h•v))] fun _ ↦ 1) := by
  obtain ⟨r, ηm, ψ, hr, hK, hconv, hKU, hηm, hηmc, hηms, hone, hrange,
    hψ, hψc, hψs, hflat, _, hη3, hshift⟩ := NestedInteriorCutoffs.nested hU hx
  let η := fun y ↦ ηm ((BasisPairJacobian.toPair b).symm y)
  obtain ⟨hη, hηc, hs⟩ := transport b ηm hηm hηmc
  obtain ⟨D, hD, hd⟩ := derivative_bound b η hη
    ((isCompact_closedBall x (2*r)).image (BasisPairJacobian.toPair b).continuous)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨δ, hδ, hdisp⟩ := ImmersionPairFluxBounds.displacement b r hr
  refine ⟨r, ψ, η, δ, D, hr, hδ, hD, hK, hconv, hKU, hψ, hψc,
    hψs.trans Metric.ball_subset_closedBall, hη, hηc,
    hs.trans (image_mono (hηms.trans Metric.ball_subset_closedBall)), ?_, ?_, hd, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    change ηm ((BasisPairJacobian.toPair b).symm (BasisPairJacobian.toPair b z)) = 1
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hone z hz).self_of_nhds
  · intro y
    have he := hrange ((BasisPairJacobian.toPair b).symm y)
    dsimp only [η]
    nlinarith [he.1, he.2]
  · intro y hy v h hh
    have hy0 : (BasisPairJacobian.toPair b).symm y ∈ tsupport ηm :=
      tsupport_comp_subset_preimage ηm (BasisPairJacobian.toPair b).symm.continuous hy
    refine ⟨hflat _ (hη3 hy0), ?_⟩
    have ht := hshift _ hy0 ((BasisPairJacobian.toPair b).symm v) h (hdisp v h hh)
    apply hflat
    simpa only [map_add, map_smul] using ht

/-- Three model cutoffs transported simultaneously to the literal coordinate
pair.  The inner cutoff supports the energy estimate, the middle cutoff is
flat after every sufficiently small shift from its support, and the outer
cutoff remains one on the whole coefficient ball while its support stays in
the honest chart image. -/
theorem triple {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ (r : ℝ) (η ψ ζ : ℝ × ℝ → ℝ) (δ D : ℝ),
      0 < r ∧ 0 < δ ∧ 0 < D ∧
      IsCompact (Metric.closedBall x (4*r)) ∧ Convex ℝ (Metric.closedBall x (4*r)) ∧
      Metric.closedBall x (4*r) ⊆ U ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x r, η y = 1) ∧
      (∀ y, η y ^ 2 ≤ 1) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r),
        (∑ i : Fin 2, (fderiv ℝ η y (Basis.finTwoProd ℝ i))^2) ≤ D) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ BasisPairJacobian.toPair b '' Metric.closedBall x (4*r) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (3*r),
        ψ =ᶠ[𝓝 y] fun _ ↦ 1) ∧
      ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ BasisPairJacobian.toPair b '' U ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (4*r),
        ζ =ᶠ[𝓝 y] fun _ ↦ 1) ∧
      (∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x r,
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
          y + h • v ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r)) ∧
      ∀ y ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r),
        ∀ (v : ℝ × ℝ) (h : ℝ), ‖h • v‖ < δ →
          y + h • v ∈ BasisPairJacobian.toPair b '' Metric.closedBall x (3*r) := by
  obtain ⟨r, ηm, ψm, ζm, hr, hK, hconv, hKU, hηm, hηmc, hηms,
    hηone, hηrange, hψm, hψmc, hψms, hψone, _, _, _, hζm, hζmc,
    hζms, hζone⟩ := NestedInteriorCutoffs.triple hU hx
  let η := fun y ↦ ηm ((BasisPairJacobian.toPair b).symm y)
  let ψ := fun y ↦ ψm ((BasisPairJacobian.toPair b).symm y)
  let ζ := fun y ↦ ζm ((BasisPairJacobian.toPair b).symm y)
  obtain ⟨hη, hηc, hηs⟩ := transport b ηm hηm hηmc
  obtain ⟨hψ, hψc, hψs⟩ := transport b ψm hψm hψmc
  obtain ⟨hζ, hζc, hζs⟩ := transport b ζm hζm hζmc
  let K₂ := BasisPairJacobian.toPair b '' Metric.closedBall x (2*r)
  have hK₂ : IsCompact K₂ :=
    (isCompact_closedBall x (2*r)).image (BasisPairJacobian.toPair b).continuous
  obtain ⟨D, hD, hd⟩ := derivative_bound b η hη hK₂
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨δ, hδ, hdisp⟩ := ImmersionPairFluxBounds.displacement b r hr
  refine ⟨r, η, ψ, ζ, δ, D, hr, hδ, hD, hK, hconv, hKU,
    hη, hηc, hηs.trans (image_mono (hηms.trans Metric.ball_subset_closedBall)),
    ?_, ?_, ?_, hψ, hψc,
    hψs.trans (image_mono (hψms.trans Metric.ball_subset_closedBall)),
    ?_, hζ, hζc, hζs.trans (image_mono hζms), ?_, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    change ηm ((BasisPairJacobian.toPair b).symm (BasisPairJacobian.toPair b z)) = 1
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hηone z hz).self_of_nhds
  · intro y
    have he := hηrange ((BasisPairJacobian.toPair b).symm y)
    dsimp only [η]
    nlinarith [he.1, he.2]
  · simpa only [BasisPairJacobian.toPair_basis] using hd
  · rintro y ⟨z, hz, rfl⟩
    have he := hψone z hz
    change (fun y ↦ ψm ((BasisPairJacobian.toPair b).symm y)) =ᶠ[
      𝓝 (BasisPairJacobian.toPair b z)] fun _ ↦ 1
    have hc0 : ContinuousAt (BasisPairJacobian.toPair b).symm
        (BasisPairJacobian.toPair b z) :=
      (BasisPairJacobian.toPair b).symm.continuous.continuousAt
    have hc : Tendsto (BasisPairJacobian.toPair b).symm
        (𝓝 (BasisPairJacobian.toPair b z)) (𝓝 z) := by
      simpa only [ContinuousAt, ContinuousLinearEquiv.symm_apply_apply] using hc0
    exact he.comp_tendsto hc
  · rintro y ⟨z, hz, rfl⟩
    have he := hζone z hz
    change (fun y ↦ ζm ((BasisPairJacobian.toPair b).symm y)) =ᶠ[
      𝓝 (BasisPairJacobian.toPair b z)] fun _ ↦ 1
    have hc0 : ContinuousAt (BasisPairJacobian.toPair b).symm
        (BasisPairJacobian.toPair b z) :=
      (BasisPairJacobian.toPair b).symm.continuous.continuousAt
    have hc : Tendsto (BasisPairJacobian.toPair b).symm
        (𝓝 (BasisPairJacobian.toPair b z)) (𝓝 z) := by
      simpa only [ContinuousAt, ContinuousLinearEquiv.symm_apply_apply] using hc0
    exact he.comp_tendsto hc
  · rintro y ⟨z, hz, rfl⟩ v h hh
    refine ⟨z + h • (BasisPairJacobian.toPair b).symm v, ?_, ?_⟩
    · have hzD := Metric.mem_closedBall.mp hz
      have hs : dist (z + h • (BasisPairJacobian.toPair b).symm v) z < r := by
        simpa only [dist_eq_norm, add_sub_cancel_left, map_smul] using hdisp v h hh
      have ht := dist_triangle (z + h • (BasisPairJacobian.toPair b).symm v) z x
      exact Metric.mem_closedBall.mpr (by linarith)
    · simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · rintro y ⟨z, hz, rfl⟩ v h hh
    refine ⟨z + h • (BasisPairJacobian.toPair b).symm v, ?_, ?_⟩
    · have hzD := Metric.mem_closedBall.mp hz
      have hs : dist (z + h • (BasisPairJacobian.toPair b).symm v) z < r := by
        simpa only [dist_eq_norm, add_sub_cancel_left, map_smul] using hdisp v h hh
      have ht := dist_triangle (z + h • (BasisPairJacobian.toPair b).symm v) z x
      exact Metric.mem_closedBall.mpr (by linarith)
    · simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

end SteklovLean.PairInteriorCutoffs

/-- info: 'SteklovLean.PairInteriorCutoffs.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairInteriorCutoffs.transport

/-- info: 'SteklovLean.PairInteriorCutoffs.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairInteriorCutoffs.derivative_bound

/-- info: 'SteklovLean.PairInteriorCutoffs.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairInteriorCutoffs.nested

/-- info: 'SteklovLean.PairInteriorCutoffs.triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PairInteriorCutoffs.triple
