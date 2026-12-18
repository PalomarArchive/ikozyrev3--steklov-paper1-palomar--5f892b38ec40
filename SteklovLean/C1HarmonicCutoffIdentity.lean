module

public import SteklovLean.RepresentativeWeakPhysicalGreen
public import SteklovLean.WeakC1BoundaryCutoff
public import SteklovLean.WeakCutoffEnergy

@[expose] public section

/-! # Harmonic Green with any actual compact C1 cutoff
The two original compatible representatives are arbitrary. A compact C1
cutoff equal to one for the original physical boundary measure preserves
both traces. The literal derivative integral equals the canonical boundary
pair after the original symmetric energy and zero Laplacians cancel.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.C1HarmonicCutoffIdentity
open ImmersionCoordinates InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartCompactBoundaryCompatibility
open AffineHaarWeakTransport ImmersionPullbackMetric FullChartGlobalBoundaryMeasure
open WeakW12Carrier WeakW12Classical WeakCovectorPairing

private theorem cancel_energy {E₁ E₂ R₁ R₂ B₁ B₂ k : ℝ}
    (hE : E₁ = E₂) (h₁ : E₁ + R₁ = k * B₂) (h₂ : E₂ + R₂ = k * B₁) :
    R₂ - R₁ = k * (B₁ - B₂) := by
  nlinarith

private theorem weighted_zero_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {r : Y → ℝ} (hr : Measurable r) (hp : ∀ p, 0 < r p) (t : ℝ)
    (f : Lp ℝ 2 (ν.withDensity (Pointwise.wt r t))) (hf : f = 0) :
    (f : Y → ℝ) =ᵐ[ν] (fun _ ↦ 0) := by
  apply (withDensity_absolutelyContinuous' (Pointwise.measurable_wt hr t).aemeasurable
    (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hp p) t).ne')).ae_le
  subst f
  exact Lp.coeFn_zero ℝ 2 _

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "X" => Domain e μ C F rho δ hE
local notation "ν" => boundaryMeasure e C F hboundary
local notation "κ" => ENNReal.toReal (haarFactor μ volume (coordinateFrame e))

set_option maxHeartbeats 800000 in
/-- Every original compatible harmonic pair and every compact C1 cutoff
preserving the physical boundary satisfy the derivative identity. The metric,
measures, completed Laplacian and canonical trace readings are the original
ones. Density and Green are constructed, rather than taken as premises. -/
theorem harmonic_identity (hproper : IsProperMap F.toFun) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p, rho p ≤ B * (1 + ‖F.toFun p‖)) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (V N : X →L[ℝ] BoundaryL2 e C F hboundary),
      FullChartGlobalL2Traces.Reads e μ C F rho δ hE hrho hpos hboundary V N →
      ∀ x y : X,
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x = 0 →
        CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) y = 0 →
        ∀ u v : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
          (u : X) = x → (v : X) = y →
          ∀ {χ : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) 1 χ → HasCompactSupport χ →
            χ =ᵐ[ν] (fun _ ↦ 1) →
            let rm := Pointwise.riemannianMeasure I μ b
            let fu := (InvariantWeakW22T.raw I μ b u.1).fn
            let fv := (InvariantWeakW22T.raw I μ b v.1).fn
            let du := (InvariantWeakW22T.raw I μ b u.1).gradient
            let dv := (InvariantWeakW22T.raw I μ b v.1).gradient
            Integrable (fun p ↦ fu p * pair I p (dv p) (mvfderiv I χ p)) rm ∧
            Integrable (fun p ↦ fv p * pair I p (du p) (mvfderiv I χ p)) rm ∧
            Integrable (fun p ↦ (V x : M → ℝ) p * (N y : M → ℝ) p) (ν) ∧
            Integrable (fun p ↦ (V y : M → ℝ) p * (N x : M → ℝ) p) (ν) ∧
            (∫ p, fu p * pair I p (dv p) (mvfderiv I χ p) -
              fv p * pair I p (du p) (mvfderiv I χ p) ∂rm) =
              κ * ((∫ p, (V x : M → ℝ) p * (N y : M → ℝ) p ∂ν) -
                ∫ p, (V y : M → ℝ) p * (N x : M → ℝ) p ∂ν) := by
  intro g instMetric instContinuous V N hVN x y hx hy u v hu hv χ hχ hχc hb rm fu fv du dv
  obtain ⟨T, ⟨_, hT⟩, _⟩ := WeakW12TraceCompatibility.exists_unique_compact_trace
    e μ C F (δ := δ) hrho hpos hboundary
  have hcompat := CompatibleWeakTraceW12Global.value_eq_weak_trace
    e μ C F rho δ hE hrho hpos hboundary V N hVN T hT
  let U := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos u
  let W := CompatibleWeakToW12.rawToWeak I μ b C F rho δ hE hrho hpos v
  let Uχ := WeakW12C1Cutoff.cutoffRaw I μ b hχ hχc hrho hpos U
  let Wχ := WeakW12C1Cutoff.cutoffRaw I μ b hχ hχc hrho hpos W
  have hTu : T (SeparationQuotient.mk U) = V x := by
    calc
      _ = T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos (u : X)) :=
        congrArg T (CompatibleWeakToW12.toWeak_coe I μ b C F rho δ hE hrho hpos u).symm
      _ = T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos x) :=
        congrArg (fun z : X ↦ T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos z)) hu
      _ = _ := (congrArg (fun A : X →L[ℝ] BoundaryL2 e C F hboundary ↦ A x) hcompat).symm
  have hTv : T (SeparationQuotient.mk W) = V y := by
    calc
      _ = T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos (v : X)) :=
        congrArg T (CompatibleWeakToW12.toWeak_coe I μ b C F rho δ hE hrho hpos v).symm
      _ = T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos y) :=
        congrArg (fun z : X ↦ T (CompatibleWeakToW12.toWeak I μ b C F rho δ hE hrho hpos z)) hv
      _ = _ := (congrArg (fun A : X →L[ℝ] BoundaryL2 e C F hboundary ↦ A y) hcompat).symm
  have hTuχ : T (SeparationQuotient.mk Uχ) = V x :=
    (WeakC1BoundaryCutoff.induced_trace_cutoff e μ C F hrho hpos hboundary
      hproper hB hbound T hT hχ hχc hb U).trans hTu
  have hTvχ : T (SeparationQuotient.mk Wχ) = V y :=
    (WeakC1BoundaryCutoff.induced_trace_cutoff e μ C F hrho hpos hboundary
      hproper hB hbound T hT hχ hχc hb W).trans hTv
  have hxG := RepresentativeWeakPhysicalGreen.representative_green
    e μ C F rho δ hE hrho hpos hboundary V N T hVN hT x u hu Wχ (tsupport χ) hχc
      (fun p hp ↦ WeakW12C1Cutoff.scalar_zero_off_support I μ b hχ hχc hrho hpos W hp)
  have hyG := RepresentativeWeakPhysicalGreen.representative_green
    e μ C F rho δ hE hrho hpos hboundary V N T hVN hT y v hv Uχ (tsupport χ) hχc
      (fun p hp ↦ WeakW12C1Cutoff.scalar_zero_off_support I μ b hχ hχc hrho hpos U hp)
  have hBx : (∫ p, (N x : M → ℝ) p * (T (SeparationQuotient.mk Wχ) : M → ℝ) p ∂ν) =
      ∫ p, (V y : M → ℝ) p * (N x : M → ℝ) p ∂ν :=
    (congrArg (fun z : BoundaryL2 e C F hboundary ↦ ∫ p, (N x : M → ℝ) p * (z : M → ℝ) p ∂ν) hTvχ).trans
      (integral_congr_ae (Eventually.of_forall fun p ↦ mul_comm _ _))
  have hBy : (∫ p, (N y : M → ℝ) p * (T (SeparationQuotient.mk Uχ) : M → ℝ) p ∂ν) =
      ∫ p, (V x : M → ℝ) p * (N y : M → ℝ) p ∂ν :=
    (congrArg (fun z : BoundaryL2 e C F hboundary ↦ ∫ p, (N y : M → ℝ) p * (z : M → ℝ) p ∂ν) hTuχ).trans
      (integral_congr_ae (Eventually.of_forall fun p ↦ mul_comm _ _))
  let lapx : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
    CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) x
  let lapy : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
    CompatibleWeakLaplacian.completedLaplacianToW02 I μ b F rho δ hE (C.fullAtlas I) y
  have hzx := weighted_zero_ae rm hrho.measurable hpos (2 * (δ + 2)) lapx hx
  have hzy := weighted_zero_ae rm hrho.measurable hpos (2 * (δ + 2)) lapy hy
  have hLx : (∫ p, lapx p * (χ p * fv p) ∂rm) = 0 :=
    integral_eq_zero_of_ae (hzx.mono fun p hp ↦ mul_eq_zero_of_left hp _)
  have hLy : (∫ p, lapy p * (χ p * fu p) ∂rm) = 0 :=
    integral_eq_zero_of_ae (hzy.mono fun p hp ↦ mul_eq_zero_of_left hp _)
  have sx := WeakCutoffEnergy.split_energy I μ b hrho hpos hχ hχc U W
  have sy := WeakCutoffEnergy.split_energy I μ b hrho hpos hχ hχc W U
  have hsym : (∫ p, χ p * pair I p (du p) (dv p) ∂rm) =
      ∫ p, χ p * pair I p (dv p) (du p) ∂rm :=
    integral_congr_ae (Eventually.of_forall fun p ↦ congrArg (fun t : ℝ ↦ χ p * t) (pair_symm I p (du p) (dv p)))
  have hxE := sx.2.2.symm.trans (hxG.2.2.2.trans
    (congrArg₂ (fun a c : ℝ ↦ κ * a - c) hBx hLx))
  have hyE := sy.2.2.symm.trans (hyG.2.2.2.trans
    (congrArg₂ (fun a c : ℝ ↦ κ * a - c) hBy hLy))
  have hbi₁ : Integrable (fun p ↦ (V x : M → ℝ) p * (N y : M → ℝ) p) (ν) := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (V x) (N y)
  have hbi₂ : Integrable (fun p ↦ (V y : M → ℝ) p * (N x : M → ℝ) p) (ν) := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (V y) (N x)
  refine ⟨sy.2.1, sx.2.1, hbi₁, hbi₂, ?_⟩
  exact (integral_sub sy.2.1 sx.2.1).trans
    (cancel_energy hsym (hxE.trans (sub_zero _)) (hyE.trans (sub_zero _)))

end SteklovLean.C1HarmonicCutoffIdentity

/-- info: 'SteklovLean.C1HarmonicCutoffIdentity.harmonic_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1HarmonicCutoffIdentity.harmonic_identity
