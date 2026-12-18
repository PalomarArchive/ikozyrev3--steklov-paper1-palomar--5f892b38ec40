module

public import SteklovLean.InvariantWeakLimitCarrier

@[expose] public section

/-!
# Scalar-faithful Laplacian on the complete compatible weak carrier

The completion is represented by actual compatible weak functions. Its scalar
projection is injective on a full boundary-compatible atlas, and the bounded
operator is exactly the trace of their covariant Hessian.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleWeakLaplacian

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian IntrinsicHessianTrace
open LeviCompatibleWeakW22 InvariantWeakLimitCarrier ImmersionCoordinates
open BoundaryInteriorAtlas BoundaryWeakScalarClasses

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- Every point of the compatible completion has an actual weak representative. -/
theorem exists_representative (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :
    ∃ u : CompatibleWeakW22 I b F A μ rho δ hE,
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) = x := by
  obtain ⟨q, hq⟩ := (compatibleCompletionEquiv I b μ F rho δ hE hrho hpos A).surjective x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨u, hq⟩

/-- The bounded trace of the compatible covariant Hessian on the completion. -/
def completedLaplacianToW02 (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) :
    UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE) →L[ℝ]
      W02 I μ b rho (δ + 2) :=
  (compatibleTraceToW02 I b F A μ rho δ hE).fromCompletion

theorem completedLaplacianToW02_coe (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    completedLaplacianToW02 I μ b F rho δ hE A
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) =
        compatibleTraceToW02 I b F A μ rho δ hE u :=
  ContinuousLinearMap.fromCompletion_apply_coe (compatibleTraceToW02 I b F A μ rho δ hE) u

/-- The completed operator retains the exact two-dimensional trace bound. -/
theorem norm_completedLaplacianToW02_le (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :
    ‖completedLaplacianToW02 I μ b F rho δ hE A x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  obtain ⟨u, rfl⟩ := exists_representative I μ b F rho δ hE hrho hpos A x
  simpa only [completedLaplacianToW02_coe, UniformSpace.Completion.norm_coe] using
    norm_compatibleTraceToW02_le I b F A μ rho δ hE u

/-- On each actual representative the output is exactly its weighted L²
Hessian trace, with the original positive geometer sign. -/
theorem completedLaplacianToW02_coe_ae (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from completedLaplacianToW02 I μ b F rho δ hE A
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))) : M → ℝ)
      =ᵐ[MS.mu0 I μ b rho (δ + 2)]
        weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I μ b u.1) := by
  rw [completedLaplacianToW02_coe]
  have ht := invariantWeakTrace_memLp_two I μ b rho δ hE A u.1
  rw [MS.mu2_eq_mu0_shift_two I μ b rho δ] at ht
  exact ht.coeFn_toLp

/-- Every completed operator value is the trace of an actual compatible
weak representative, not just a limit of independently chosen tensor data. -/
theorem completedLaplacianToW02_exists_trace_representative (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :
    ∃ u : CompatibleWeakW22 I b F A μ rho δ hE,
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) = x ∧
      ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
        completedLaplacianToW02 I μ b F rho δ hE A x) : M → ℝ)
        =ᵐ[MS.mu0 I μ b rho (δ + 2)]
          weakIntrinsicHessianTrace I A (InvariantWeakW22T.raw I μ b u.1) := by
  obtain ⟨u, rfl⟩ := exists_representative I μ b F rho δ hE hrho hpos A x
  exact ⟨u, rfl, completedLaplacianToW02_coe_ae I μ b F rho δ hE A u⟩

variable (C : CountableChartCover (M := M) I)

/-- All three actual chart readings are L² on compact full-target pieces,
including pieces meeting the physical boundary. Weak tests still use the open
interior; local integrability is not restricted away from the boundary. -/
theorem full_chart_readings_memLp_on_compact (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)
    (n : ℕ) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    MemLp (fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z))
      2 (μ.restrict K) ∧
    (∀ i, MemLp (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i)
      2 (μ.restrict K)) ∧
    (∀ i j, MemLp (rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j)
      2 (μ.restrict K)) := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hS : IsCompact S := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)
  have hSA : S ⊆ (C.fullAtlas I).patch n := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I (C.centres n)).map_target (hKT hz)
  have hu := InvariantWeakW22T.data I μ b u.1
  refine ⟨?_, ?_, ?_⟩
  · exact CompactChartL2Transport.memLp_comp_symm_of_compactWeighted_memLp I μ b
      (C.centres n) hrho hpos (2 * δ) hK hKT (hu.value_mem.restrict S)
  · intro i
    exact CompactChartL2Transport.memLp_comp_symm_of_compactWeighted_memLp I μ b
      (C.centres n) hrho hpos (2 * δ + 2) hK hKT
      (InvariantWeakCoefficientBounds.gradientCoeff_memLp_on_compact I μ b hu n i hS hSA)
  · intro i j
    exact CompactChartL2Transport.memLp_comp_symm_of_compactWeighted_memLp I μ b
      (C.centres n) hrho hpos (2 * δ + 4) hK hKT
      (InducedLeviCoefficientBounds.rawSecondCoeff_memLp_on_compact I μ b F hrho hpos hu u.2 n i j hS hSA)

/-- The actual scalar weighted L² class carried by a completed weak function. -/
def completedValueToW02 (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2) :
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      W02 I μ b rho δ :=
  (compatibleValueToW02 I μ b C F (rho := rho) (δ := δ) (hE := hE)).fromCompletion

theorem completedValueToW02_coe (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    completedValueToW02 I μ b C F rho δ hE
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) =
        compatibleValueToW02 I μ b C F u :=
  ContinuousLinearMap.fromCompletion_apply_coe (compatibleValueToW02 I μ b C F) u

theorem completedValueToW02_coe_ae (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ((show Lp ℝ 2 (MS.mu0 I μ b rho δ) from completedValueToW02 I μ b C F rho δ hE
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))) : M → ℝ)
      =ᵐ[MS.mu0 I μ b rho δ] (InvariantWeakW22T.raw I μ b u.1).fn := by
  rw [completedValueToW02_coe]
  exact (InvariantWeakW22T.data I μ b u.1).value_mem.coeFn_toLp

/-- Completed weak elements remain uniquely determined by the represented
scalar L² class. Completeness of the actual weak graph is essential here. -/
theorem completedValueToW02_injective (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) :
    Function.Injective (completedValueToW02 I μ b C F rho δ hE) := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := exists_representative I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  obtain ⟨v, rfl⟩ := exists_representative I μ b F rho δ hE hrho hpos (C.fullAtlas I) y
  rw [completedValueToW02_coe, completedValueToW02_coe] at hxy
  apply dist_eq_zero.mp
  rw [UniformSpace.Completion.dist_eq]
  exact (compatibleValueToW02_eq_iff_dist_eq_zero I μ b C F hrho.measurable hpos u v).mp hxy

/-- A completed weak element vanishes when one of its physical representatives vanishes
pointwise.  This is the standard final passage from a maximum-principle conclusion about a
scalar function back to the original completed Sobolev class. -/
theorem eq_zero_of_ae_eq_zero_representative (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    {x : UniformSpace.Completion
      (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)} {f : M → ℝ}
    (hvalue :
      (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
        completedValueToW02 I μ b C F rho δ hE x) =ᵐ[MS.mu0 I μ b rho δ] f)
    (hf : f = 0) : x = 0 := by
  have hf_ae : f =ᵐ[MS.mu0 I μ b rho δ] 0 :=
    Filter.Eventually.of_forall fun q ↦ by simp only [hf, Pi.zero_apply]
  have hscalar : completedValueToW02 I μ b C F rho δ hE x = 0 := by
    apply Lp.ext
    exact (hvalue.trans hf_ae).trans (Lp.coeFn_zero _ _ _).symm
  apply completedValueToW02_injective I μ b C F rho δ hE hrho hpos
  exact hscalar.trans (map_zero _).symm

theorem norm_completedValueToW02_le (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ‖completedValueToW02 I μ b C F rho δ hE x‖ ≤ ‖x‖ := by
  obtain ⟨u, rfl⟩ := exists_representative I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  rw [completedValueToW02_coe, UniformSpace.Completion.norm_coe]
  exact norm_compatibleValueToW02Linear_le I μ b C F u

/-- The completed Laplacian is single-valued as a function of scalar L²
classes; an independent hidden Hessian is impossible on this carrier. -/
theorem completedLaplacianToW02_eq_of_value_eq (F : C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (x y : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    (hxy : completedValueToW02 I μ b C F rho δ hE x = completedValueToW02 I μ b C F rho δ hE y) :
    completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x =
      completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) y := by
  exact congrArg _ (completedValueToW02_injective I μ b C F rho δ hE hrho hpos hxy)

end SteklovLean.CompatibleWeakLaplacian

/-- info: 'SteklovLean.CompatibleWeakLaplacian.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.exists_representative

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_coe

/-- info: 'SteklovLean.CompatibleWeakLaplacian.norm_completedLaplacianToW02_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.norm_completedLaplacianToW02_le

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_exists_trace_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_exists_trace_representative

/-- info: 'SteklovLean.CompatibleWeakLaplacian.full_chart_readings_memLp_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.full_chart_readings_memLp_on_compact

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedValueToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedValueToW02

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedValueToW02_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedValueToW02_coe

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedValueToW02_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedValueToW02_coe_ae

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedValueToW02_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedValueToW02_injective

/-- info: 'SteklovLean.CompatibleWeakLaplacian.eq_zero_of_ae_eq_zero_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.eq_zero_of_ae_eq_zero_representative

/-- info: 'SteklovLean.CompatibleWeakLaplacian.norm_completedValueToW02_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.norm_completedValueToW02_le

/-- info: 'SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_eq_of_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleWeakLaplacian.completedLaplacianToW02_eq_of_value_eq
