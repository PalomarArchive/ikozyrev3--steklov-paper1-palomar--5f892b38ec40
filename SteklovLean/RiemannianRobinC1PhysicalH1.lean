module

public import SteklovLean.RiemannianRobinBoundaryEstimate
public import SteklovLean.RiemannianRobinH1Assembly

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinC1PhysicalH1
open BoundaryInteriorAtlas
open RiemannianGradient RiemannianGlobalBoundaryMeasure FullChartFiniteBoundaryCover
open FullChartGlobalBoundaryMeasure (coreBoundary)
open FullChartBoundaryPartition RiemannianPhysicalSobolevSpace
open FullChartBoundaryParameter FullChartBoundaryTransition BoundaryPatchCommonWindow
open RiemannianNormalizedRobinConormal
open FullChartAffineWeakJet FullChartBoundaryNormalizedCoefficient
open HalfSpaceW22Extension HalfSpaceW22SeamClosure OriginalRobinRellichCover
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e


/-- The literal canonical Robin response to every physical C1 L2 load lies
in the full physical H1 space. Its norm is uniformly bounded by the L2 load
alone, with cover, partition, scale, localization and constant fixed first.
The metric is intrinsic and arbitrary; both physical measures and the
canonical response are retained. -/
theorem exists_uniform_bound
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M) :
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C g hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C g hb).1
    ∃ (N : ℕ) (P : Fin N → Patch I C) (Q : Partition I C P) (scale : ℝ)
      (L : Localization e C g hb P Q scale) (B : ℝ),
      0 ≤ B ∧
      (∀ p ∈ (I).boundary M, ∃ i, p ∈ (P i).region) ∧
      ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν), ContMDiff I 𝓘(ℝ, ℝ) 1 ρ →
        ∃ u : L.Space (by norm_num : (0 : ℝ) ≤ 1),
          L.physical (by norm_num) u = RobinBoundaryResponse.response I μ ν (hρ.toLp ρ) ∧
          ‖u‖^2 ≤ B * ‖hρ.toLp ρ‖^2 := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨Tread, hTread, radius, χ, O, hregions, N, P, err, hcover, hcut, herr, hclose, hsmall, hinside,
    a, C₀, Cmass, Cboundary, hinner, hsolutions⟩ :=
    RiemannianRobinBoundaryEstimate.exists_physical_solution e g C hb hcomponent
  obtain ⟨Q⟩ := FullChartBoundaryPartition.exists_partition I C P hcover
  obtain ⟨base, hbase, _, hwindow⟩ := exists_common_window e C P 0
  have hs : 0 < 3 * base := by positivity
  have hmid (i : Fin N) (t : ℝ)
      (ht : t ∈ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
        coreBoundary e C (P i)) : |t| < (3 * base) * Real.pi / 2 := by
    have h := hwindow i ht
    have hab : |t| ≤ base * Real.pi := by
      rw [abs_le]
      constructor <;> nlinarith [h.1, h.2]
    nlinarith [mul_pos hbase Real.pi_pos]
  obtain ⟨L⟩ := exists_localization e C g hb P Q (3 * base) hs hmid
  have ha (i : Fin N) : ContDiff ℝ ∞ (a i) := (hinner i).1
  have hplateau (i : Fin N) (x : CoordinatePlane) (hx : x ∈ tsupport (a i)) :
      (P i).cutoff ((centeredChart e C (P i)).symm x) = 1 := (hinner i).2.2.2.1 x hx
  have hcore (i : Fin N) (q : M) (hq : q ∈ (P i).core) :
      a i ((centeredChart e C (P i)) (extChartAt I (C.centres (P i).chartIndex) q)) = 1 := by
    obtain ⟨_, _, _, _, _, hc, _⟩ := hinner i
    exact (hc q hq).eq_of_nhds
  obtain ⟨B, hB, hassembly⟩ := RiemannianRobinH1Assembly.exists_bound e C g hb P Q L a ha hplateau hcore
  let D (i : Fin N) := (datumFactor e C (P i))⁻¹ * Cboundary i
  have hD (i : Fin N) : 0 ≤ D i := by
    obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := hinner i
    exact mul_nonneg (inv_nonneg.mpr (datumFactor_pos e C (P i)).le) hc
  refine ⟨N, P, Q, 3 * base, L, B * (1 + ∑ i, D i),
    mul_nonneg hB (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hD i)), hcover, ?_⟩
  intro ρ hρ hρC
  let τ := RobinBoundaryResponse.response I μ ν (hρ.toLp ρ)
  obtain ⟨f, G, hf, hG, hlocal, hread, hweak, he, hphys, hestimates⟩ := hsolutions ρ hρ hρC
  choose d hdvalue hd hwd hdb using fun i : Fin N ↦ (hestimates i).2.2.2
  have hdbound (i : Fin N) : (∫ t, (d i t)^2) ≤ D i * ‖hρ.toLp ρ‖^2 := by
    simpa only [D, mul_assoc] using hdb i
  obtain ⟨u, hu, hsize⟩ := hassembly τ d hd hwd
  have hτ : ‖τ‖ ≤ ‖hρ.toLp ρ‖ := by
    calc
      _ ≤ ‖RobinBoundaryResponse.response I μ ν‖ * ‖hρ.toLp ρ‖ :=
        (RobinBoundaryResponse.response I μ ν).le_opNorm _
      _ ≤ 1 * ‖hρ.toLp ρ‖ := mul_le_mul_of_nonneg_right
        (RobinBoundaryResponse.norm_response_le I μ ν) (norm_nonneg _)
      _ = _ := one_mul _
  refine ⟨u, hu, hsize.trans ?_⟩
  calc
    _ ≤ B * (‖hρ.toLp ρ‖^2 + ∑ i, D i * ‖hρ.toLp ρ‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hτ 2) (Finset.sum_le_sum fun i _ ↦ hdbound i)) hB
    _ = _ := by rw [← Finset.sum_mul]; ring

end SteklovLean.RiemannianRobinC1PhysicalH1

/-- info: 'SteklovLean.RiemannianRobinC1PhysicalH1.exists_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinC1PhysicalH1.exists_uniform_bound
