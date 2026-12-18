module

public import SteklovLean.RobinEnergyLocalReading
public import SteklovLean.CompactChartPairMassControl
public import SteklovLean.FullChartBoundaryNormalizedCoefficient
public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartRobinCompactMass
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open AffineHaarWeakTransport InvariantFieldChartLimits FullChartBoundaryNormalizedCoefficient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
variable [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
local notation "μ" => Pointwise.riemannianMeasure (M := M)
  (ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e)
  (Module.Basis.addHaar (halfSpaceBasis e)) (halfSpaceBasis e)
local instance : IsFiniteMeasureOnCompacts μ :=
  isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I (b).addHaar b

/-- The compact mass left in Robin Rellich is bounded using the retained
scalar reading of the SAME canonical solution and the SAME covector energy.
The constant precedes all loads and fields. Geometry supplies the compact
physical piece; no unsupported global scalar L2 or regularity is assumed. -/
theorem exists_bound (Tread : RobinEnergyLocalReading.Family I μ ν)
    (P : Patch I C) (a : CoordinatePlane → ℝ) (hc : HasCompactSupport a)
    (hplateau : ∀ x ∈ tsupport a, P.cutoff ((centeredChart e C P).symm x) = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ρ : Lp ℝ 2 ν) (f : M → ℝ)
      (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
      RobinEnergyLocalReading.Reads I μ ν Tread (RobinBoundaryResponse.solution I μ ν ρ) f →
      MemLp (fun p ↦ ‖G p‖) 2 μ → (∫ p, ‖G p‖^2 ∂μ) ≤ ‖ρ‖^2 →
      (∀ i, MemLp (fun x ↦ gradientFieldChartReading I b (C.centres P.chartIndex) G i
          ((centeredChart e C P).symm x)) 2 ((volume.restrict upperHalfPlane).restrict (tsupport a))) →
      (∫ x in tsupport a, (f ((extChartAt I (C.centres P.chartIndex)).symm
          ((centeredChart e C P).symm x)))^2 ∂(volume.restrict upperHalfPlane)) +
        (∑ i, ∫ x in tsupport a, (gradientFieldChartReading I b (C.centres P.chartIndex) G i
          ((centeredChart e C P).symm x))^2 ∂(volume.restrict upperHalfPlane)) ≤ B * ‖ρ‖^2 := by
  let c := C.centres P.chartIndex
  let T := centeredChart e C P
  let K := tsupport a ∩ upperHalfPlane
  have hK : IsCompact K := hc.inter_right isClosed_upper
  have hKT : K ⊆ T.symm ⁻¹' (extChartAt I c).target := by
    intro x hx
    have hcut : P.cutoff (T.symm x) = 1 := hplateau x hx.1
    have hr : T.symm x ∈ range I := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e P.modelPoint P.modelPoint_mem_frontier hx.2
    exact P.buffer_subset_target (P.support_range
      ⟨subset_tsupport P.cutoff (by change P.cutoff _ ≠ 0; rw [hcut]; norm_num), hr⟩)
  let S := (extChartAt I c).symm '' (T.symm '' K)
  have hST : T.symm '' K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKT hx
  have hS : IsCompact S := (hK.image T.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hST)
  obtain ⟨D, hD, hmass⟩ := CompactChartPairMassControl.exists_bound I (b).addHaar b
    volume (coordinateFrame e) (-coordinateFrame e P.modelPoint) c hK hKT
  let KS : {K : Set M // IsCompact K} := ⟨S, hS⟩
  refine ⟨D * (‖Tread KS‖^2 + 1), mul_nonneg hD (by positivity), ?_⟩
  intro ρ f G hread hG henergy hJ
  have hf : MemLp f 2 ((μ).restrict S) :=
    (Lp.memLp (Tread KS (RobinBoundaryResponse.solution I μ ν ρ))).ae_eq (hread KS).symm
  have hr : (volume.restrict upperHalfPlane).restrict (tsupport a) = volume.restrict K := by
    rw [Measure.restrict_restrict (isClosed_tsupport a).measurableSet]
  have hJ' (i : Fin 2) : MemLp (fun x ↦ gradientFieldChartReading I b c G i (T.symm x))
      2 (volume.restrict K) := by rw [← hr]; exact hJ i
  have hm := hmass f G hf hG hJ'
  have hs := RobinEnergyLocalReading.solution_integral_sq_le I μ ν Tread ρ f hread KS
  rw [hr]
  calc
    _ ≤ D * ((∫ p in S, (f p)^2 ∂μ) + ∫ p, ‖G p‖^2 ∂μ) := hm
    _ ≤ D * (‖Tread KS‖^2 * ‖ρ‖^2 + ‖ρ‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hs henergy) hD
    _ = _ := by ring

end SteklovLean.FullChartRobinCompactMass

/-- info: 'SteklovLean.FullChartRobinCompactMass.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartRobinCompactMass.exists_bound
