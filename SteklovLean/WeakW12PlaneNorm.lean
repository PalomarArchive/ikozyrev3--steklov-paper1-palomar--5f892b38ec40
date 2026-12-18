module

public import SteklovLean.WeakW12CompactNorm
public import SteklovLean.WeakW12SmoothLiftLimit

@[expose] public section

/-! # Reverse first-energy estimates in the actual centered half-plane
The affine measure comparison uses its genuine Haar factor. The physical
weak norm is retained, with finite coordinate errors required explicitly.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12PlaneNorm
open WeakW12Carrier WeakW12CompactNorm GenuineWeakW22
open FullChartAffineWeakJet AffineHaarWeakTransport RestrictedL2ZeroExtension
open HalfSpaceW22Extension WeakW12SmoothChartLift WeakW12SmoothLiftLimit
open InvariantFieldChartLimits

section Affine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure]
  (z : E) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set E} (hK : MeasurableSet K)
  (hKr : K ⊆ range ((𝓡∂ 2).transContinuousLinearEquiv e))

include hz hK hKr in
/-- The true inverse affine L2 transport controls every literal chart reading
from its half-plane representative. No measurability of that chart reading is
assumed: its MemLp property follows from the constructed transport. -/
theorem exists_centered_term_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ) (g : CoordinatePlane → ℝ),
      MemLp g 2 (volume.restrict upperHalfPlane) →
      EqOn f (g ∘ affine (coordinateFrame e) (-coordinateFrame e z)) K →
      MemLp f 2 (μ.restrict K) ∧
        weakLpTerm f (μ.restrict K) ≤ C * weakLpTerm g (volume.restrict upperHalfPlane) := by
  let L := coordinateFrame e
  let D := ((haarFactor volume μ L.symm)⁻¹).toReal ^ (1 / (2 : ℝ))
  refine ⟨D, by positivity, fun f g hg hfg ↦ ?_⟩
  let v := zeroExtension volume measurableSet_upperHalfPlane (hg.toLp g)
  let w := transportL2 volume μ L.symm z v
  have he := transportL2_coe_ae volume μ L.symm z v
    (zeroExtension_coe_ae volume measurableSet_upperHalfPlane (hg.toLp g) hg.coeFn_toLp)
  have hi (y : E) : (affine L.symm z).symm y = affine L (-L z) y := by
    simp only [affine_symm_apply, ContinuousLinearEquiv.symm_symm, affine_apply, sub_eq_add_neg, map_add, map_neg]
  have hw : (w : E → ℝ) =ᵐ[μ.restrict K] f := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hK] with y hy hyK
    change w y = upperHalfPlane.indicator g ((affine L.symm z).symm y) at hy
    rw [hi, indicator_of_mem (center_mem_upper e z hz (hKr hyK))] at hy
    exact hy.trans (hfg hyK).symm
  refine ⟨((Lp.memLp w).restrict K).ae_eq hw, ?_⟩
  have hrestrict : weakLpTerm f (μ.restrict K) ≤ ‖w‖ := by
    rw [weakLpTerm, ← eLpNorm_congr_ae hw]
    exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  apply hrestrict.trans
  have h := norm_transportL2_apply_le volume μ L.symm z v
  rw [norm_zeroExtension, Lp.norm_toLp] at h
  exact h
end Affine

section Readings
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (c : M) (z : E)

/-- Reading in centered coordinates returns the actual inverse-chart scalar
at every full target point, including the model boundary. -/
theorem read_inverse (f : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    read e c z f (affine (coordinateFrame e) (-coordinateFrame e z) y) =
      f ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm y) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have ht : T y ∈ T.symm ⁻¹' (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target := by
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hy
  change (T.symm ⁻¹' (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target).indicator
    (f ∘ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm ∘ T.symm) (T y) = _
  rw [indicator_of_mem ht]
  simp only [comp_apply, Homeomorph.symm_apply_apply]

/-- Scalar errors are read as the difference of the literal scalar readings. -/
theorem read_sub (f g : M → ℝ) : read e c z (f - g) = read e c z f - read e c z g := by
  funext x
  by_cases ht : x ∈ (affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
  · simp only [WeakW12SmoothChartLift.read, indicator_of_mem ht, Pi.sub_apply, comp_apply]
  · simp only [WeakW12SmoothChartLift.read, indicator_of_notMem ht, Pi.sub_apply, sub_self]

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- The first reading is the actual covector evaluation in the full chart. -/
theorem readFirst_inverse
    (G : ∀ p : M, TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ)
    (i : Fin 2) {y : E}
    (hy : y ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    readFirst e c z G i (affine (coordinateFrame e) (-coordinateFrame e z) y) =
      gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) c G i y := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have ht : T y ∈ T.symm ⁻¹' (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target := by
    simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hy
  change (T.symm ⁻¹' (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target).indicator
    ((gradientFieldChartReading ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e) c G i) ∘ T.symm)
    (T y) = _
  rw [indicator_of_mem ht]
  simp only [comp_apply, Homeomorph.symm_apply_apply]

/-- The same linear reading preserves errors of the actual physical covectors. -/
theorem readFirst_sub
    (G J : ∀ p : M, TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ)
    (i : Fin 2) : readFirst e c z (G - J) i = readFirst e c z G i - readFirst e c z J i := by
  funext x
  by_cases ht : x ∈ (affine (coordinateFrame e) (-coordinateFrame e z)).symm ⁻¹'
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target
  · simp only [readFirst, indicator_of_mem ht, Pi.sub_apply, comp_apply, gradientFieldChartReading, sub_apply]
  · simp only [readFirst, indicator_of_notMem ht, Pi.sub_apply, sub_self]
end Readings

section Weak
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (z : E) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- The three actual centered plane L2 terms, without changing the source norm. -/
def planeEnergy {δ : ℝ}
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) : ℝ :=
  weakLpTerm (read e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1)
    (volume.restrict upperHalfPlane) +
  weakLpTerm (readFirst e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).2 0)
    (volume.restrict upperHalfPlane) +
  weakLpTerm (readFirst e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).2 1)
    (volume.restrict upperHalfPlane)

include hrho hpos hK hKT hz

/-- Reverse control of the original physical weighted weak norm by the
three finite plane readings. The constant is derived before every weak input. -/
theorem exists_norm_le_plane (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ p, p ∉ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm '' K →
        ((raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1 p,
         (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).2 p) = (0, 0)) →
      MemLp (read e c z (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).1)
        2 (volume.restrict upperHalfPlane) →
      (∀ i : Fin 2, MemLp (readFirst e c z
        (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) u).2 i)
        2 (volume.restrict upperHalfPlane)) →
      ‖u‖ ≤ C * planeEnergy e μ c z u := by
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  obtain ⟨A, hA, hphysical⟩ := exists_norm_le_chartEnergy I μ (halfSpaceBasis e) c hrho hpos hK hKT δ
  obtain ⟨D, hD, hplane⟩ := exists_centered_term_bound e μ z hz hK.measurableSet
    (hKT.trans (extChartAt_target_subset_range c))
  refine ⟨A * D, mul_nonneg hA hD, fun u hs hv hg ↦ ?_⟩
  have hval := hplane (fun y ↦ (raw I μ (halfSpaceBasis e) u).1 ((extChartAt I c).symm y))
    (read e c z (raw I μ (halfSpaceBasis e) u).1) hv
    (fun y hy ↦ (read_inverse e c z _ (hKT hy)).symm)
  have hgrad (i : Fin 2) := hplane (gradientFieldChartReading I (halfSpaceBasis e) c
    (raw I μ (halfSpaceBasis e) u).2 i) (readFirst e c z (raw I μ (halfSpaceBasis e) u).2 i)
    (hg i) (fun y hy ↦ (readFirst_inverse e c z _ i (hKT hy)).symm)
  apply (hphysical u hs).trans
  calc
    A * chartEnergy I μ (halfSpaceBasis e) c (K := K) u ≤
        A * (D * weakLpTerm (read e c z (raw I μ (halfSpaceBasis e) u).1) (volume.restrict upperHalfPlane) +
          D * weakLpTerm (readFirst e c z (raw I μ (halfSpaceBasis e) u).2 0) (volume.restrict upperHalfPlane) +
          D * weakLpTerm (readFirst e c z (raw I μ (halfSpaceBasis e) u).2 1) (volume.restrict upperHalfPlane)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hval.2 (hgrad 0).2) (hgrad 1).2) hA
    _ = (A * D) * planeEnergy e μ c z u := by
      dsimp only [planeEnergy]
      ring

/-- The three finite plane limits imply convergence in the original physical
weak norm on one full compact chart support, with no smoothness premise. -/
theorem tendsto_norm_zero_of_plane_limits {δ : ℝ}
    {u : ℕ → Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ}
    (hs : ∀ n p, p ∉ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm '' K →
      ((raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).1 p,
       (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).2 p) = (0, 0))
    (hm : ∀ n, MemLp (read e c z
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).1)
        2 (volume.restrict upperHalfPlane) ∧ ∀ i : Fin 2, MemLp (readFirst e c z
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).2 i)
        2 (volume.restrict upperHalfPlane))
    (hv : Tendsto (fun n ↦ weakLpTerm (read e c z
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).1)
        (volume.restrict upperHalfPlane)) atTop (𝓝 0))
    (hg : ∀ i : Fin 2, Tendsto (fun n ↦ weakLpTerm (readFirst e c z
      (raw ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (u n)).2 i)
        (volume.restrict upperHalfPlane)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_le_plane e μ c hrho hpos hK hKT z hz δ
  have he : Tendsto (fun n ↦ C * planeEnergy e μ c z (u n)) atTop (𝓝 0) := by
    simpa only [planeEnergy, add_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul ((hv.add (hg 0)).add (hg 1))
  exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hC (u n) (hs n) (hm n).1 (hm n).2) he
end Weak

end SteklovLean.WeakW12PlaneNorm

/-- info: 'SteklovLean.WeakW12PlaneNorm.exists_centered_term_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.exists_centered_term_bound

/-- info: 'SteklovLean.WeakW12PlaneNorm.read_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.read_inverse

/-- info: 'SteklovLean.WeakW12PlaneNorm.read_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.read_sub

/-- info: 'SteklovLean.WeakW12PlaneNorm.readFirst_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.readFirst_inverse

/-- info: 'SteklovLean.WeakW12PlaneNorm.readFirst_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.readFirst_sub

/-- info: 'SteklovLean.WeakW12PlaneNorm.planeEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.planeEnergy

/-- info: 'SteklovLean.WeakW12PlaneNorm.exists_norm_le_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.exists_norm_le_plane

/-- info: 'SteklovLean.WeakW12PlaneNorm.tendsto_norm_zero_of_plane_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12PlaneNorm.tendsto_norm_zero_of_plane_limits
