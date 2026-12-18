module

public import SteklovLean.RegularEndLogCutoff
public import SteklovLean.WeakW12C1Density

@[expose] public section

/-! # Smooth density in the entire weak space on the actual paper geometry
Properness, the original induced metric and the literal regular-end weight
construct the exhaustion used by the analytic density theorem. No cutoff or
density package is an input. Ordinary Euclidean volume fixes normalization.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.Paper1WeakDensity
open ImmersionCoordinates ImmersionPullbackMetric
open RegularEndCompactCore (ExteriorRegularGraphEnd)
open RegularEndCutoffWeight RegularEndWeightGrowth FullChartAffineWeakJet
open WeakW12Carrier WeakW12Classical WeakW12ClassicalCompletion

section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (rho : M → ℝ) (δ : ℝ)

section Metric
variable
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

/-- A conclusion about every original full weak input, in its exact norm.
Each smooth approximant has compact support; boundary values are unrestricted. -/
def HasSmoothApprox : Prop :=
  ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
    ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      (∀ n, ContMDiff ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞
          (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n)) ∧
        HasCompactSupport (MS.C1dT.fn _ μ (halfSpaceBasis e) rho δ (s n))) ∧
      Tendsto (fun n ↦ ‖toWeakRaw _ μ (halfSpaceBasis e) (s n) - u‖) atTop (𝓝 0)

end Metric

variable (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The immersion constructs the cutoff functions and their actual norm bounds. -/
theorem induced_smooth_approx (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hproper : IsProperMap F.toFun) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, rho p ≤ C * (1 + ‖F.toFun p‖)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    HasSmoothApprox e μ rho δ := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact WeakW12C1Density.exists_smooth_approx_of_exhaustion e μ hrho hpos
    (ImmersionLogCutoff.exhaustion F hproper hC (fun p ↦ (hpos p).le) hbound)

/-- The original canonical isometric completion map is onto the full weak space. -/
theorem induced_completionToWeak_surjective (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hproper : IsProperMap F.toFun) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p, rho p ≤ C * (1 + ‖F.toFun p‖)) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (δ := δ) hrho hpos) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact WeakW12C1Density.completionToWeak_surjective_of_exhaustion e μ hrho hpos
    (ImmersionLogCutoff.exhaustion F hproper hC (fun p ↦ (hpos p).le) hbound)

end General

section RegularEnds
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] GraphBase)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) ∞ M]
  (F : C2Immersion (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv))

/-- Full weak smooth density for finite independent regular graph ends in R3,
with the original weight, induced metric and Euclidean volume normalization. -/
theorem regular_ends_smooth_approx {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (D a).endSet (D b).endSet))
    (hDR : ∀ a, (D a).R < R₀ a) (hR₀ : ∀ a, 1 < R₀ a)
    (hproper : IsProperMap F.toFun) (δ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    HasSmoothApprox e.toContinuousLinearEquiv (volume : Measure GraphBase)
      (globalWeight D R₀) δ :=
  induced_smooth_approx e.toContinuousLinearEquiv volume (globalWeight D R₀) δ F
    (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p))
    hproper (zero_le_one.trans (one_le_frameGrowthConstant D)) (globalWeight_le_ambient D R₀ hdisj)

/-- Identification with the entire weak space is proved for the literal
finite-end weight, rather than assumed in the definition of that space. -/
theorem regular_ends_completionToWeak_surjective {κ : Type*} [Fintype κ]
    (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun a b ↦ Disjoint (D a).endSet (D b).endSet))
    (hDR : ∀ a, (D a).R < R₀ a) (hR₀ : ∀ a, 1 < R₀ a)
    (hproper : IsProperMap F.toFun) (δ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv)
      (volume : Measure GraphBase) (halfSpaceBasis e.toContinuousLinearEquiv) (δ := δ)
      (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
      (fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p))) :=
  induced_completionToWeak_surjective e.toContinuousLinearEquiv volume (globalWeight D R₀) δ F
    (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p))
    hproper (zero_le_one.trans (one_le_frameGrowthConstant D)) (globalWeight_le_ambient D R₀ hdisj)

/-- The single-end trace specialization has exactly the same end-local weight. -/
theorem regular_end_smooth_approx (D : ExteriorRegularGraphEnd F) {R₀ : ℝ}
    (hDR : D.R < R₀) (hR₀ : 1 < R₀) (hproper : IsProperMap F.toFun) (δ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    HasSmoothApprox e.toContinuousLinearEquiv (volume : Measure GraphBase) (endWeight D R₀) δ := by
  have hw : globalWeight (fun _ : Unit ↦ D) (fun _ ↦ R₀) = endWeight D R₀ := by
    funext p
    simp [globalWeight]
  simpa only [hw] using
    regular_ends_smooth_approx e F (fun _ : Unit ↦ D) (fun _ ↦ R₀)
      (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim) (fun _ ↦ hDR) (fun _ ↦ hR₀) hproper δ

/-- The old single-end completion map is surjective with its exact original norm. -/
theorem regular_end_completionToWeak_surjective (D : ExteriorRegularGraphEnd F) {R₀ : ℝ}
    (hDR : D.R < R₀) (hR₀ : 1 < R₀) (hproper : IsProperMap F.toFun) (δ : ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    Surjective (completionToWeak ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv)
      (volume : Measure GraphBase) (halfSpaceBasis e.toContinuousLinearEquiv) (δ := δ)
      (contMDiff_two_endWeight D hDR hR₀).continuous
      (fun p ↦ zero_lt_one.trans_le (one_le_endWeight D hR₀.le p))) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e.toContinuousLinearEquiv) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  exact WeakW12C1Density.completionToWeak_surjective_of_exhaustion e.toContinuousLinearEquiv volume
    (contMDiff_two_endWeight D hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_endWeight D hR₀.le p))
    (RegularEndLogCutoff.endExhaustion F D hR₀.le hproper)

end RegularEnds
end SteklovLean.Paper1WeakDensity

/-- info: 'SteklovLean.Paper1WeakDensity.HasSmoothApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.HasSmoothApprox

/-- info: 'SteklovLean.Paper1WeakDensity.induced_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.induced_smooth_approx

/-- info: 'SteklovLean.Paper1WeakDensity.induced_completionToWeak_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.induced_completionToWeak_surjective

/-- info: 'SteklovLean.Paper1WeakDensity.regular_ends_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.regular_ends_smooth_approx

/-- info: 'SteklovLean.Paper1WeakDensity.regular_ends_completionToWeak_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.regular_ends_completionToWeak_surjective

/-- info: 'SteklovLean.Paper1WeakDensity.regular_end_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.regular_end_smooth_approx

/-- info: 'SteklovLean.Paper1WeakDensity.regular_end_completionToWeak_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1WeakDensity.regular_end_completionToWeak_surjective
