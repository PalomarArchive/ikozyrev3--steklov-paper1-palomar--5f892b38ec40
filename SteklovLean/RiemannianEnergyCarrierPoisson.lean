module

public import SteklovLean.RiemannianEnergyCompactHessianPoisson
public import SteklovLean.RiemannianEnergyWeakW22Poisson
public import SteklovLean.WeightedWeakCarrierReadings
public import SteklovLean.OriginalRobinFixedH2Regularity
public import SteklovLean.FullChartBoundaryCutoff

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianEnergyCarrierPoisson
open GenuineWeakW22 InvariantWeakW22 FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

set_option maxHeartbeats 1500000 in
/-- The solution furnished by the intrinsic Poisson energy theorem carries a
single countable, pointwise symmetric weak-W22 representative. -/
theorem exists_carrier
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ)
      (hρ : MemLp ρ 2 (μ.restrict Kload.val)), Nonempty M →
      ∃ (T : ∀ K : {K : Set M // IsCompact K},
          DirichletEnergyCompletion.Space I μ →L[ℝ]
            Lp ℝ 2 (μ.restrict K.val))
        (w : DirichletEnergyCompletion.Space I μ)
        (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
        (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
        (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
        (∀ K (v : DirichletEnergySeminorm.Test I μ),
          T K (v : DirichletEnergyCompletion.Space I μ) =
            EnergyTestLocalL2.reading I μ K.val K.property v) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧
            MemLp f 2 (μ.restrict K.val)) ∧
        w = EnergyL2Pairing.solution (T Kload) (hρ.toLp ρ) ∧
        (∀ v : DirichletEnergySeminorm.Test I μ,
          inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
            ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) ∧
        (∀ z : DirichletEnergyCompletion.Space I μ,
          (∀ v : DirichletEnergySeminorm.Test I μ,
            inner ℝ z (v : DirichletEnergyCompletion.Space I μ) =
              ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) → z = w) ∧
        (∀ v : DirichletEnergySeminorm.Test I μ,
          Integrable (fun x ↦ G x
            (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x)) μ ∧
          (∫ x, G x (ContGrad.grad I
            (DirichletEnergySeminorm.fn I μ v) x) ∂μ) =
              ∫ x in Kload.val,
                ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) ∧
        (∀ (c : M) (z : E), z ∈ frontier (range I) →
          z ∈ (extChartAt I c).target →
          ∃ r : ℝ, 0 < r ∧
            let T := AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)
            OriginalCenteredFixedHessian.OnBall
              (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                I (halfSpaceBasis e) c G i (T.symm x))
              (T z) r ∧
            OriginalRobinFixedH2Regularity.FirstTraceOn
              (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
              (fun _ ↦ 0) (T z) r) ∧
        WeakFirstChartSemantics.HasWeakDifferential I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
        MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂μ ∧
        RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
          (halfSpaceBasis e).addHaar f G A C u ∧
        (∀ K : Set M, IsCompact K →
          MemLp (invariantHessianNorm I
            (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) u)
            2 (μ.restrict K)) ∧
        ∀ (rho : M → ℝ) (delta : ℝ), (∀ p, 1 ≤ rho p) → delta ≤ -1 →
          MemLp (invariantGradientNorm I u) 2
            (MS.mu1 I (halfSpaceBasis e).addHaar (halfSpaceBasis e) rho delta) := by
  intro instMetric instContinuous μ instFinite Kload ρ hρ hM
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := instContinuous
  letI : IsFiniteMeasureOnCompacts μ := instFinite
  letI : InnerProductSpace ℝ (DirichletEnergyCompletion.Space I μ) :=
    DirichletEnergyCompletion.instInnerProductSpace I μ
  let : Nonempty M := hM
  obtain ⟨T, hT, hrep⟩ :=
    RiemannianEnergyCompactHessianPoisson.exists_solution e g Aatlas hb hcomponent
  obtain ⟨w, f, G, _approx, _hu, _hdiff, _hconv, hhaar, _hscalar, _hinterior,
    _hestimate, _hsecond, _hpatch, _hcountable, hhessian, _hboundaryApprox, hload,
    hunique, _hf, hG, he, hlocal, hphys, _hcoord, hweak, hboundary⟩ :=
      hrep Kload ρ hρ
  obtain ⟨A, hA, hzero, _hinteriorA, hboundaryA, hglobalA, _hrestA⟩ := hhessian
  have hOnBall : ∀ (c : M) (z : E), z ∈ frontier (range I) →
      z ∈ (extChartAt I c).target →
      ∃ r : ℝ, 0 < r ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            I (halfSpaceBasis e) c G i (T.symm x))
          (T z) r ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
          (fun _ ↦ 0) (T z) r := by
    intro c z hz hzT
    obtain ⟨r, hr, hball, _hL, _hdata⟩ := hboundaryA c z hz hzT
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z)
    obtain ⟨K, ψ, hK, hKT, hψ, hψc, hψone, hψs, _hψi⟩ :=
      FullChartBoundaryCutoff.exists_boundary_cutoff I c hzT
    have hplateau : (fun x ↦ ψ (T.symm x)) =ᶠ[𝓝 (T z)] 1 := by
      have hψone' : ψ =ᶠ[𝓝 (T.symm (T z))] 1 := by
        simpa only [T.symm_apply_apply] using hψone
      exact T.symm.continuous.continuousAt.eventually hψone'
    obtain ⟨ε, hε, hψball⟩ := Metric.eventually_nhds_iff.mp hplateau
    let s := min r (ε / 2)
    have hs : 0 < s := lt_min hr (half_pos hε)
    have hsr : s ≤ r := min_le_left _ _
    have hsε : s < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    obtain ⟨hV, hJ, hVc, H, hzeroTrace⟩ :=
      hboundary c ψ hψ hψc z K hK hKT hψs hz
    let V := WeakW12LocalTraceClassical.scalar e c ψ z f
    let J := fun i y ↦ ψ (T.symm y) * G ((extChartAt I c).symm (T.symm y))
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) c)
          (halfSpaceBasis e) i ((extChartAt I c).symm (T.symm y))) +
      fderiv ℝ ψ (T.symm y) (halfSpaceBasis e i) *
        f ((extChartAt I c).symm (T.symm y))
    let S := HalfSpaceWeakFirstApprox.approx hV hJ H hVc
    have hread : ∀ x ∈ Metric.closedBall (T z) s ∩ upperHalfPlane,
        V x = f ((extChartAt I c).symm (T.symm x)) := by
      intro x hx
      have hxε : dist x (T z) < ε := lt_of_le_of_lt hx.1 hsε
      have hpx : ψ (T.symm x) = 1 := by simpa using hψball hxε
      dsimp only [V, WeakW12LocalTraceClassical.scalar]
      change ψ (T.symm x) * f ((extChartAt I c).symm (T.symm x)) =
        f ((extChartAt I c).symm (T.symm x))
      rw [hpx, one_mul]
    have htrace : ∀ᵐ t ∂(volume : Measure ℝ),
        boundaryPoint t ∈ Metric.closedBall (T z) s →
          HalfSpaceWeakFirstTrace.trace S t = (fun _ ↦ (0 : ℝ)) t := by
      have hzero : HalfSpaceWeakFirstTrace.trace S = 0 := hzeroTrace
      have hzeroAe : (fun t ↦ HalfSpaceWeakFirstTrace.trace S t) =ᵐ[volume]
          (fun _ ↦ (0 : ℝ)) := by
        rw [hzero]
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hzeroAe] with t ht
      intro _ht
      exact ht
    exact ⟨s, hs, hball.mono hsr, V, J, S, hread, htrace⟩
  obtain ⟨C, u, hcarrier⟩ :=
    RiemannianEnergyWeakW22Poisson.exists_of_boundary_regular_data e f G A hA hzero
      (fun c i K hK hKT ↦ (hhaar c i K hK hKT).1) (by
        intro c z hz hzT
        obtain ⟨r, hr, _hOnBall, hL, hdata⟩ := hboundaryA c z hz hzT
        exact ⟨r, hr, hL, hdata⟩)
  have hcanonical :
      w = EnergyL2Pairing.solution (T Kload) (hρ.toLp ρ) := by
    symm
    apply hunique
    intro v
    rw [EnergyL2Pairing.inner_solution_toLp, hT Kload v]
    apply integral_congr_ae
    filter_upwards [EnergyTestLocalL2.reading_ae I μ Kload.val Kload.property v] with x hx
    rw [hx]
  have hhessianCompact : ∀ K : Set M, IsCompact K →
      MemLp (invariantHessianNorm I
        (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) u)
        2 (μ.restrict K) := by
    intro K hK
    have hbase := hglobalA.2.2 K hK
    have heq : invariantHessianNorm I
        (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) u =ᵐ[μ.restrict K]
        (WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
          («I» := I) (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))) A) := by
      filter_upwards [ae_restrict_of_ae hcarrier.2.2.1] with p hp
      unfold invariantHessianNorm
        WeakCorrectedHessianGluing.intrinsicHessianHilbertSchmidtNorm
      rw [hp]
    exact hbase.ae_eq heq.symm
  refine ⟨T, w, f, G, A, C, u, hT, hlocal, hcanonical, hload, hunique, hphys, hOnBall, hweak,
    hG, he, hcarrier, hhessianCompact, ?_⟩
  intro rho' delta hrho hdelta
  apply WeightedWeakCarrierReadings.gradient_mem I (halfSpaceBasis e)
    (halfSpaceBasis e).addHaar C u ?_ rho' delta hrho hdelta
  rw [hcarrier.2.1]
  exact hG

/-- The scalar and gradient readings of one carrier have intrinsic H²
regularity and zero first trace on a prescribed boundary half-ball. -/
def FixedBoundaryCarrierAt
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    (c : M) (z : E) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (radius : ℝ) : Prop :=
  let T := AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e z)
  OriginalCenteredFixedHessian.OnBall
      (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        I (halfSpaceBasis e) c G i (T.symm x))
      (T z) radius ∧
    OriginalRobinFixedH2Regularity.FirstTraceOn
      (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
      (fun _ ↦ 0) (T z) radius

/-- Fixed boundary regularity persists after shrinking the prescribed
half-ball.  This elementary restriction is what allows several
load-independent radius selections to be combined by taking their pointwise
minimum. -/
theorem FixedBoundaryCarrierAt.mono
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    {c : M} {z : E} {f : M → ℝ}
    {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ} {r s : ℝ}
    (h : FixedBoundaryCarrierAt e c z f G r) (hs : s ≤ r) :
    FixedBoundaryCarrierAt e c z f G s := by
  rcases h with ⟨hH2, V, J, S, hread, htrace⟩
  refine ⟨hH2.mono hs, V, J, S, ?_, ?_⟩
  · intro x hx
    exact hread x ⟨le_trans hx.1 hs, hx.2⟩
  · filter_upwards [htrace] with t ht
    intro htball
    exact ht (le_trans htball hs)

set_option maxHeartbeats 2000000 in
/-- At one fixed boundary chart point, the radius and the trace cutoff are
chosen before the compact load and its density.  The later global Poisson
solution is assembled into a weak-W²,² carrier without changing its
physical scalar, gradient, or Hessian fields, and the same preselected
radius works for every load. -/
theorem exists_carrier_at_fixed_boundary
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M)
    (c : M) (z : E) (hz : z ∈ frontier (range I))
    (hzT : z ∈ (extChartAt I c).target) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ),
        MemLp ρ 2 (μ.restrict Kload.val) → Nonempty M →
        ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
            DirichletEnergyCompletion.Space I μ →L[ℝ]
              Lp ℝ 2 (μ.restrict K.val))
          (w : DirichletEnergyCompletion.Space I μ)
          (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
          (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
          (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
          (∀ K (v : DirichletEnergySeminorm.Test I μ),
            Tread K (v : DirichletEnergyCompletion.Space I μ) =
              EnergyTestLocalL2.reading I μ K.val K.property v) ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[μ.restrict K.val] (Tread K w : M → ℝ) ∧
              MemLp f 2 (μ.restrict K.val)) ∧
          (∀ v : DirichletEnergySeminorm.Test I μ,
            inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
              ∫ p in Kload.val,
                ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) ∧
          (∀ w' : DirichletEnergyCompletion.Space I μ,
            (∀ v : DirichletEnergySeminorm.Test I μ,
              inner ℝ w' (v : DirichletEnergyCompletion.Space I μ) =
                ∫ p in Kload.val,
                  ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) →
            w' = w) ∧
          (∀ v : DirichletEnergySeminorm.Test I μ,
            Integrable (fun p ↦ G p
              (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) p)) μ ∧
            (∫ p, G p (ContGrad.grad I
              (DirichletEnergySeminorm.fn I μ v) p) ∂μ) =
                ∫ p in Kload.val,
                  ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) ∧
          (∀ (chart : M) (z' : E), z' ∈ frontier (range I) →
            z' ∈ (extChartAt I chart).target →
            ∃ r' : ℝ, 0 < r' ∧
              let T := AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z')
              OriginalCenteredFixedHessian.OnBall
                (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  I (halfSpaceBasis e) chart G i (T.symm x))
                (T z') r' ∧
              OriginalRobinFixedH2Regularity.FirstTraceOn
                (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
                (fun _ ↦ 0) (T z') r') ∧
          WeakFirstChartSemantics.HasWeakDifferential I
            (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
          MemLp (fun p ↦ ‖G p‖) 2 μ ∧
          ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂μ ∧
          RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
            (halfSpaceBasis e).addHaar f G A C u ∧
          FixedBoundaryCarrierAt e c z f G radius := by
  intro instMetric instContinuous μ instFinite
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts μ := instFinite
  let : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨δ₀, D, κ, B, C₀, S₀, U₀, η, χ, hδ₀, hD, hκ, hB, hC,
    hS₀, hS₀T, hχ, hχc, hsχ, hU₀, hη, hηc, hsη, hone, hnorm, hd,
    hunit, r, hr, hsolve⟩ :=
    RiemannianBoundaryGluedHessian.of_physical_solution e c z g hz hzT
  let Tcenter := AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e z)
  obtain ⟨Kcut, ψ, hKcut, hKcutT, hψ, hψc, hψone, hψs, _hψi⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I c hzT
  have hplateau : (fun x ↦ ψ (Tcenter.symm x)) =ᶠ[𝓝 (Tcenter z)] 1 := by
    have hψone' : ψ =ᶠ[𝓝 (Tcenter.symm (Tcenter z))] 1 := by
      simpa only [Tcenter.symm_apply_apply] using hψone
    exact Tcenter.symm.continuous.continuousAt.eventually hψone'
  obtain ⟨ε, hε, hψball⟩ := Metric.eventually_nhds_iff.mp hplateau
  let radius := min r (ε / 2)
  have hradius : 0 < radius := lt_min hr (half_pos hε)
  have hradius_r : radius ≤ r := min_le_left _ _
  have hradius_ε : radius < ε :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  refine ⟨radius, hradius, ?_⟩
  intro Kload ρ hρ hM
  letI : InnerProductSpace ℝ (DirichletEnergyCompletion.Space I μ) :=
    DirichletEnergyCompletion.instInnerProductSpace I μ
  let : Nonempty M := hM
  obtain ⟨Tread, hTread, hrep⟩ :=
    RiemannianEnergyCompactHessianPoisson.exists_solution
      e g Aatlas hb hcomponent
  obtain ⟨w, f, G, approx, _hu, _hdiff, _hconv, hhaar, hscalar,
    _hinterior, _hestimate, _hsecond, _hpatch, _hcountable, hhessian,
    _hboundaryApprox, hload, hunique, _hf, hG, he, hlocal, hphys,
    _hcoord, hweak, hboundary⟩ := hrep Kload ρ hρ
  obtain ⟨A, hA, hzero, _hinteriorA, hboundaryA, _hglobalA, _hrestA⟩ :=
    hhessian
  have hOnBall : ∀ (chart : M) (z' : E), z' ∈ frontier (range I) →
      z' ∈ (extChartAt I chart).target →
      ∃ r' : ℝ, 0 < r' ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            I (halfSpaceBasis e) chart G i (T.symm x))
          (T z') r' ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
          (fun _ ↦ 0) (T z') r' := by
    intro chart z' hz' hzT'
    obtain ⟨r', hr', hball', _hL, _hdata⟩ :=
      hboundaryA chart z' hz' hzT'
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z')
    obtain ⟨K, ψ', hK, hKT, hψ', hψc', hψone', hψs', _hψi'⟩ :=
      FullChartBoundaryCutoff.exists_boundary_cutoff I chart hzT'
    have hplateau' : (fun x ↦ ψ' (T.symm x)) =ᶠ[𝓝 (T z')] 1 := by
      have hψone'' : ψ' =ᶠ[𝓝 (T.symm (T z'))] 1 := by
        simpa only [T.symm_apply_apply] using hψone'
      exact T.symm.continuous.continuousAt.eventually hψone''
    obtain ⟨ε', hε', hψball'⟩ := Metric.eventually_nhds_iff.mp hplateau'
    let s := min r' (ε' / 2)
    have hs : 0 < s := lt_min hr' (half_pos hε')
    have hsr : s ≤ r' := min_le_left _ _
    have hsε : s < ε' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε')
    obtain ⟨hV', hJ', hVc', H', hzeroTrace'⟩ :=
      hboundary chart ψ' hψ' hψc' z' K hK hKT hψs' hz'
    let V' := WeakW12LocalTraceClassical.scalar e chart ψ' z' f
    let J' := fun i y ↦ ψ' (T.symm y) *
        G ((extChartAt I chart).symm (T.symm y))
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) chart)
            (halfSpaceBasis e) i ((extChartAt I chart).symm (T.symm y))) +
      fderiv ℝ ψ' (T.symm y) (halfSpaceBasis e i) *
        f ((extChartAt I chart).symm (T.symm y))
    let S' := HalfSpaceWeakFirstApprox.approx hV' hJ' H' hVc'
    have hread' : ∀ x ∈ Metric.closedBall (T z') s ∩ upperHalfPlane,
        V' x = f ((extChartAt I chart).symm (T.symm x)) := by
      intro x hx
      have hxε : dist x (T z') < ε' := lt_of_le_of_lt hx.1 hsε
      have hpx : ψ' (T.symm x) = 1 := by simpa using hψball' hxε
      dsimp only [V', WeakW12LocalTraceClassical.scalar]
      rw [hpx, one_mul]
    have htrace' : ∀ᵐ t ∂(volume : Measure ℝ),
        boundaryPoint t ∈ Metric.closedBall (T z') s →
          HalfSpaceWeakFirstTrace.trace S' t = (fun _ ↦ (0 : ℝ)) t := by
      have hzero' : HalfSpaceWeakFirstTrace.trace S' = 0 := hzeroTrace'
      have hzeroAe' : (fun t ↦ HalfSpaceWeakFirstTrace.trace S' t)
          =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
        rw [hzero']
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hzeroAe'] with t ht
      intro _ht
      exact ht
    exact ⟨s, hs, hball'.mono hsr, V', J', S', hread', htrace'⟩
  have hhaarRaw (i : Fin 2) (K : Set E) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I c).target) :
      MemLp (InvariantFieldChartLimits.gradientFieldChartReading
          I (halfSpaceBasis e) c G i) 2
          ((halfSpaceBasis e).addHaar.restrict K) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          fderivWithin ℝ (DirichletEnergySeminorm.fn I μ (approx n) ∘
            (extChartAt I c).symm) (range I) y (halfSpaceBasis e i) -
              InvariantFieldChartLimits.gradientFieldChartReading
                I (halfSpaceBasis e) c G i y)
          2 ((halfSpaceBasis e).addHaar.restrict K)).toReal) atTop (𝓝 0) := by
    have heq : (fun y ↦ G ((extChartAt I c).symm y)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) c)
          (halfSpaceBasis e) i ((extChartAt I c).symm y)))
        =ᵐ[(halfSpaceBasis e).addHaar.restrict K]
          InvariantFieldChartLimits.gradientFieldChartReading
            I (halfSpaceBasis e) c G i := by
      apply ae_restrict_of_forall_mem hK.measurableSet
      intro y hy
      unfold InvariantFieldChartLimits.gradientFieldChartReading
      rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I (halfSpaceBasis e) c _ ((extChartAt I c).map_target (hKT hy)) i]
    refine ⟨(hhaar c i K hK hKT).1.ae_eq heq, ?_⟩
    convert (hhaar c i K hK hKT).2 using 1
    funext n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [heq] with y hy
    rw [hy]
  have hP := hS₀.image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hS₀T)
  have hfixed := hsolve Kload.val Kload.property ρ hρ G
    (fun K hK hKT j ↦ (hhaarRaw j K hK hKT).1) hphys approx f
    (hlocal ⟨_, hP⟩).2 (hscalar ⟨_, hP⟩)
    (fun i ↦ (hhaarRaw i S₀ hS₀ hS₀T).2) A hA
  have hball : OriginalCenteredFixedHessian.OnBall
      (fun x ↦ f ((extChartAt I c).symm (Tcenter.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        I (halfSpaceBasis e) c G i (Tcenter.symm x))
      (Tcenter z) radius := hfixed.1.mono hradius_r
  obtain ⟨hV, hJ, hVc, H, hzeroTrace⟩ :=
    hboundary c ψ hψ hψc z Kcut hKcut hKcutT hψs hz
  let V := WeakW12LocalTraceClassical.scalar e c ψ z f
  let J := fun i y ↦ ψ (Tcenter.symm y) *
      G ((extChartAt I c).symm (Tcenter.symm y))
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) c)
          (halfSpaceBasis e) i
          ((extChartAt I c).symm (Tcenter.symm y))) +
      fderiv ℝ ψ (Tcenter.symm y) (halfSpaceBasis e i) *
        f ((extChartAt I c).symm (Tcenter.symm y))
  let Strace := HalfSpaceWeakFirstApprox.approx hV hJ H hVc
  have hread : ∀ x ∈ Metric.closedBall (Tcenter z) radius ∩ upperHalfPlane,
      V x = f ((extChartAt I c).symm (Tcenter.symm x)) := by
    intro x hx
    have hxε : dist x (Tcenter z) < ε :=
      lt_of_le_of_lt hx.1 hradius_ε
    have hpx : ψ (Tcenter.symm x) = 1 := by simpa using hψball hxε
    dsimp only [V, WeakW12LocalTraceClassical.scalar]
    rw [hpx, one_mul]
  have htrace : ∀ᵐ t ∂(volume : Measure ℝ),
      boundaryPoint t ∈ Metric.closedBall (Tcenter z) radius →
        HalfSpaceWeakFirstTrace.trace Strace t = (fun _ ↦ (0 : ℝ)) t := by
    have hzero : HalfSpaceWeakFirstTrace.trace Strace = 0 := hzeroTrace
    have hzeroAe : (fun t ↦ HalfSpaceWeakFirstTrace.trace Strace t)
        =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
      rw [hzero]
      exact Lp.coeFn_zero ℝ 2 volume
    filter_upwards [hzeroAe] with t ht
    intro _ht
    exact ht
  have hfixedTrace : FixedBoundaryCarrierAt e c z f G radius :=
    ⟨hball, V, J, Strace, hread, htrace⟩
  obtain ⟨CarrierAtlas, carrier, hcarrier⟩ :=
    RiemannianEnergyWeakW22Poisson.exists_of_boundary_regular_data
      e f G A hA hzero
      (fun chart i K hK hKT ↦ (hhaar chart i K hK hKT).1) (by
        intro chart z' hz' hzT'
        obtain ⟨r', hr', _hOnBall, hL, hdata⟩ :=
          hboundaryA chart z' hz' hzT'
        exact ⟨r', hr', hL, hdata⟩)
  exact ⟨Tread, w, f, G, A, CarrierAtlas, carrier, hTread, hlocal,
    hload, hunique, hphys, hOnBall, hweak, hG, he, hcarrier, hfixedTrace⟩

set_option maxHeartbeats 4000000 in
/-- A finite family of boundary radii can be selected before the compact
load while retaining one common scalar and gradient representative.  The
chart-specific regularity constructions are applied to the output of the
single global Poisson solve, so no comparison of independently chosen
representatives is needed. -/
theorem exists_carrier_at_fixed_boundary_family
    {κ : Type*}
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M)
    (c : κ → M) (z : κ → E)
    (hz : ∀ i, z i ∈ frontier (range I))
    (hzT : ∀ i, z i ∈ (extChartAt I (c i)).target) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ radius : κ → ℝ, (∀ i, 0 < radius i) ∧
      ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ),
        MemLp ρ 2 (μ.restrict Kload.val) → Nonempty M →
        ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
            DirichletEnergyCompletion.Space I μ →L[ℝ]
              Lp ℝ 2 (μ.restrict K.val))
          (w : DirichletEnergyCompletion.Space I μ)
          (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
          (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
          (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
          (∀ K (v : DirichletEnergySeminorm.Test I μ),
            Tread K (v : DirichletEnergyCompletion.Space I μ) =
              EnergyTestLocalL2.reading I μ K.val K.property v) ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[μ.restrict K.val] (Tread K w : M → ℝ) ∧
              MemLp f 2 (μ.restrict K.val)) ∧
          (∀ v : DirichletEnergySeminorm.Test I μ,
            inner ℝ w (v : DirichletEnergyCompletion.Space I μ) =
              ∫ p in Kload.val,
                ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) ∧
          (∀ w' : DirichletEnergyCompletion.Space I μ,
            (∀ v : DirichletEnergySeminorm.Test I μ,
              inner ℝ w' (v : DirichletEnergyCompletion.Space I μ) =
                ∫ p in Kload.val,
                  ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) →
            w' = w) ∧
          (∀ v : DirichletEnergySeminorm.Test I μ,
            Integrable (fun p ↦ G p
              (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) p)) μ ∧
            (∫ p, G p (ContGrad.grad I
              (DirichletEnergySeminorm.fn I μ v) p) ∂μ) =
                ∫ p in Kload.val,
                  ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) ∧
          (∀ (chart : M) (z' : E), z' ∈ frontier (range I) →
            z' ∈ (extChartAt I chart).target →
            ∃ r' : ℝ, 0 < r' ∧
              let T := AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z')
              OriginalCenteredFixedHessian.OnBall
                (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
                (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                  I (halfSpaceBasis e) chart G i (T.symm x))
                (T z') r' ∧
              OriginalRobinFixedH2Regularity.FirstTraceOn
                (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
                (fun _ ↦ 0) (T z') r') ∧
          WeakFirstChartSemantics.HasWeakDifferential I
            (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
          MemLp (fun p ↦ ‖G p‖) 2 μ ∧
          ‖w‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂μ ∧
          RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
            (halfSpaceBasis e).addHaar f G A C u ∧
          ∀ i, FixedBoundaryCarrierAt e (c i) (z i) f G (radius i) := by
  intro instMetric instContinuous μ instFinite
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts μ := instFinite
  let : IsContMDiffRiemannianBundle I 1 E
      (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  choose δ₀ D index B C₀ S₀ U₀ η χ hδ₀ hD hindex hB hC
      hS₀ hS₀T hχ hχc hsχ hU₀ hη hηc hsη hone hnorm hd
      hunit r hr hsolve using fun i : κ ↦
    RiemannianBoundaryGluedHessian.of_physical_solution
      e (c i) (z i) g (hz i) (hzT i)
  let Tcenter (i : κ) := AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e (z i))
  choose Kcut ψ hKcut hKcutT hψ hψc hψone hψs hψi using
    fun i : κ ↦ FullChartBoundaryCutoff.exists_boundary_cutoff
      I (c i) (hzT i)
  have hplateau (i : κ) :
      (fun x ↦ ψ i ((Tcenter i).symm x)) =ᶠ[𝓝 (Tcenter i (z i))] 1 := by
    have hψone' : ψ i =ᶠ[𝓝 ((Tcenter i).symm (Tcenter i (z i)))] 1 := by
      simpa only [(Tcenter i).symm_apply_apply] using hψone i
    exact (Tcenter i).symm.continuous.continuousAt.eventually hψone'
  choose ε hε hψball using fun i : κ ↦
    Metric.eventually_nhds_iff.mp (hplateau i)
  let radius : κ → ℝ := fun i ↦ min (r i) (ε i / 2)
  have hradius (i : κ) : 0 < radius i := lt_min (hr i) (half_pos (hε i))
  have hradius_r (i : κ) : radius i ≤ r i := min_le_left _ _
  have hradius_ε (i : κ) : radius i < ε i :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hε i))
  refine ⟨radius, hradius, ?_⟩
  intro Kload ρ hρ hM
  letI : InnerProductSpace ℝ (DirichletEnergyCompletion.Space I μ) :=
    DirichletEnergyCompletion.instInnerProductSpace I μ
  let : Nonempty M := hM
  obtain ⟨Tread, hTread, hrep⟩ :=
    RiemannianEnergyCompactHessianPoisson.exists_solution
      e g Aatlas hb hcomponent
  obtain ⟨w, f, G, approx, _hu, _hdiff, _hconv, hhaar, hscalar,
    _hinterior, _hestimate, _hsecond, _hpatch, _hcountable, hhessian,
    _hboundaryApprox, hload, hunique, _hf, hG, he, hlocal, hphys,
    _hcoord, hweak, hboundary⟩ := hrep Kload ρ hρ
  obtain ⟨A, hA, hzero, _hinteriorA, hboundaryA, _hglobalA, _hrestA⟩ :=
    hhessian
  have hOnBall : ∀ (chart : M) (z' : E), z' ∈ frontier (range I) →
      z' ∈ (extChartAt I chart).target →
      ∃ r' : ℝ, 0 < r' ∧
        let T := AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            I (halfSpaceBasis e) chart G i (T.symm x))
          (T z') r' ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
          (fun _ ↦ 0) (T z') r' := by
    intro chart z' hz' hzT'
    obtain ⟨r', hr', hball', _hL, _hdata⟩ :=
      hboundaryA chart z' hz' hzT'
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z')
    obtain ⟨K, ψ', hK, hKT, hψ', hψc', hψone', hψs', _hψi'⟩ :=
      FullChartBoundaryCutoff.exists_boundary_cutoff I chart hzT'
    have hplateau' : (fun x ↦ ψ' (T.symm x)) =ᶠ[𝓝 (T z')] 1 := by
      have hψone'' : ψ' =ᶠ[𝓝 (T.symm (T z'))] 1 := by
        simpa only [T.symm_apply_apply] using hψone'
      exact T.symm.continuous.continuousAt.eventually hψone''
    obtain ⟨ε', hε', hψball'⟩ := Metric.eventually_nhds_iff.mp hplateau'
    let s := min r' (ε' / 2)
    have hs : 0 < s := lt_min hr' (half_pos hε')
    have hsr : s ≤ r' := min_le_left _ _
    have hsε : s < ε' := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε')
    obtain ⟨hV', hJ', hVc', H', hzeroTrace'⟩ :=
      hboundary chart ψ' hψ' hψc' z' K hK hKT hψs' hz'
    let V' := WeakW12LocalTraceClassical.scalar e chart ψ' z' f
    let J' := fun i y ↦ ψ' (T.symm y) *
        G ((extChartAt I chart).symm (T.symm y))
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) chart)
            (halfSpaceBasis e) i ((extChartAt I chart).symm (T.symm y))) +
      fderiv ℝ ψ' (T.symm y) (halfSpaceBasis e i) *
        f ((extChartAt I chart).symm (T.symm y))
    let S' := HalfSpaceWeakFirstApprox.approx hV' hJ' H' hVc'
    have hread' : ∀ x ∈ Metric.closedBall (T z') s ∩ upperHalfPlane,
        V' x = f ((extChartAt I chart).symm (T.symm x)) := by
      intro x hx
      have hxε : dist x (T z') < ε' := lt_of_le_of_lt hx.1 hsε
      have hpx : ψ' (T.symm x) = 1 := by simpa using hψball' hxε
      dsimp only [V', WeakW12LocalTraceClassical.scalar]
      rw [hpx, one_mul]
    have htrace' : ∀ᵐ t ∂(volume : Measure ℝ),
        boundaryPoint t ∈ Metric.closedBall (T z') s →
          HalfSpaceWeakFirstTrace.trace S' t = (fun _ ↦ (0 : ℝ)) t := by
      have hzero' : HalfSpaceWeakFirstTrace.trace S' = 0 := hzeroTrace'
      have hzeroAe' : (fun t ↦ HalfSpaceWeakFirstTrace.trace S' t)
          =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
        rw [hzero']
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hzeroAe'] with t ht
      intro _ht
      exact ht
    exact ⟨s, hs, hball'.mono hsr, V', J', S', hread', htrace'⟩
  have hhaarRaw (k : κ) (j : Fin 2) (K : Set E) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I (c k)).target) :
      MemLp (InvariantFieldChartLimits.gradientFieldChartReading
          I (halfSpaceBasis e) (c k) G j) 2
          ((halfSpaceBasis e).addHaar.restrict K) ∧
        Tendsto (fun n ↦ (eLpNorm (fun y ↦
          fderivWithin ℝ (DirichletEnergySeminorm.fn I μ (approx n) ∘
            (extChartAt I (c k)).symm) (range I) y (halfSpaceBasis e j) -
              InvariantFieldChartLimits.gradientFieldChartReading
                I (halfSpaceBasis e) (c k) G j y)
          2 ((halfSpaceBasis e).addHaar.restrict K)).toReal) atTop (𝓝 0) := by
    have heq : (fun y ↦ G ((extChartAt I (c k)).symm y)
        (RiemannianGradient.frame
          (trivializationAt E (TangentSpace I (M := M)) (c k))
          (halfSpaceBasis e) j ((extChartAt I (c k)).symm y)))
        =ᵐ[(halfSpaceBasis e).addHaar.restrict K]
          InvariantFieldChartLimits.gradientFieldChartReading
            I (halfSpaceBasis e) (c k) G j := by
      apply ae_restrict_of_forall_mem hK.measurableSet
      intro y hy
      unfold InvariantFieldChartLimits.gradientFieldChartReading
      rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I (halfSpaceBasis e) (c k) _
          ((extChartAt I (c k)).map_target (hKT hy)) j]
    refine ⟨(hhaar (c k) j K hK hKT).1.ae_eq heq, ?_⟩
    convert (hhaar (c k) j K hK hKT).2 using 1
    funext n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [heq] with y hy
    rw [hy]
  have hfixedTrace (k : κ) :
      FixedBoundaryCarrierAt e (c k) (z k) f G (radius k) := by
    have hP := (hS₀ k).image_of_continuousOn
      ((continuousOn_extChartAt_symm (c k)).mono (hS₀T k))
    have hfixed := hsolve k Kload.val Kload.property ρ hρ G
      (fun K hK hKT j ↦ (hhaarRaw k j K hK hKT).1) hphys approx f
      (hlocal ⟨_, hP⟩).2 (hscalar ⟨_, hP⟩)
      (fun j ↦ (hhaarRaw k j (S₀ k) (hS₀ k) (hS₀T k)).2) A hA
    have hball : OriginalCenteredFixedHessian.OnBall
        (fun x ↦ f ((extChartAt I (c k)).symm ((Tcenter k).symm x)))
        (fun j x ↦ InvariantFieldChartLimits.gradientFieldChartReading
          I (halfSpaceBasis e) (c k) G j ((Tcenter k).symm x))
        (Tcenter k (z k)) (radius k) :=
      hfixed.1.mono (hradius_r k)
    obtain ⟨hV, hJ, hVc, H, hzeroTrace⟩ :=
      hboundary (c k) (ψ k) (hψ k) (hψc k) (z k)
        (Kcut k) (hKcut k) (hKcutT k) (hψs k) (hz k)
    let V := WeakW12LocalTraceClassical.scalar e (c k) (ψ k) (z k) f
    let J := fun j y ↦ ψ k ((Tcenter k).symm y) *
        G ((extChartAt I (c k)).symm ((Tcenter k).symm y))
          (RiemannianGradient.frame
            (trivializationAt E (TangentSpace I (M := M)) (c k))
            (halfSpaceBasis e) j
              ((extChartAt I (c k)).symm ((Tcenter k).symm y))) +
      fderiv ℝ (ψ k) ((Tcenter k).symm y) (halfSpaceBasis e j) *
        f ((extChartAt I (c k)).symm ((Tcenter k).symm y))
    let Strace := HalfSpaceWeakFirstApprox.approx hV hJ H hVc
    have hread : ∀ x ∈ Metric.closedBall (Tcenter k (z k)) (radius k) ∩
        upperHalfPlane,
        V x = f ((extChartAt I (c k)).symm ((Tcenter k).symm x)) := by
      intro x hx
      have hxε : dist x (Tcenter k (z k)) < ε k :=
        lt_of_le_of_lt hx.1 (hradius_ε k)
      have hpx : ψ k ((Tcenter k).symm x) = 1 := by
        simpa using hψball k hxε
      dsimp only [V, WeakW12LocalTraceClassical.scalar]
      rw [hpx, one_mul]
    have htrace : ∀ᵐ t ∂(volume : Measure ℝ),
        boundaryPoint t ∈ Metric.closedBall (Tcenter k (z k)) (radius k) →
          HalfSpaceWeakFirstTrace.trace Strace t = (fun _ ↦ (0 : ℝ)) t := by
      have hzero' : HalfSpaceWeakFirstTrace.trace Strace = 0 := hzeroTrace
      have hzeroAe : (fun t ↦ HalfSpaceWeakFirstTrace.trace Strace t)
          =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := by
        rw [hzero']
        exact Lp.coeFn_zero ℝ 2 volume
      filter_upwards [hzeroAe] with t ht
      intro _ht
      exact ht
    exact ⟨hball, V, J, Strace, hread, htrace⟩
  obtain ⟨CarrierAtlas, carrier, hcarrier⟩ :=
    RiemannianEnergyWeakW22Poisson.exists_of_boundary_regular_data
      e f G A hA hzero
      (fun chart j K hK hKT ↦ (hhaar chart j K hK hKT).1) (by
        intro chart z' hz' hzT'
        obtain ⟨r', hr', _hOnBall, hL, hdata⟩ :=
          hboundaryA chart z' hz' hzT'
        exact ⟨r', hr', hL, hdata⟩)
  exact ⟨Tread, w, f, G, A, CarrierAtlas, carrier, hTread, hlocal,
    hload, hunique, hphys, hOnBall, hweak, hG, he, hcarrier, hfixedTrace⟩

set_option maxHeartbeats 2000000 in
/-- The fixed-radius carrier can be attached to any pre-existing energy
element with the same compact Poisson pairing.  Uniqueness identifies that
element with the solution used to build the carrier, without choosing a
second representative. -/
theorem exists_carrier_of_pairing_at_fixed_boundary
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M)
    (chart : M) (z : E) (hz : z ∈ frontier (range I))
    (hzT : z ∈ (extChartAt I chart).target) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ),
        MemLp ρ 2 (μ.restrict Kload.val) →
        ∀ energy : DirichletEnergyCompletion.Space I μ,
          (∀ v : DirichletEnergySeminorm.Test I μ,
            inner ℝ energy (v : DirichletEnergyCompletion.Space I μ) =
              ∫ p in Kload.val,
                ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) →
          Nonempty M →
          ∃ (Tread : ∀ K : {K : Set M // IsCompact K},
              DirichletEnergyCompletion.Space I μ →L[ℝ]
                Lp ℝ 2 (μ.restrict K.val))
            (w : DirichletEnergyCompletion.Space I μ)
            (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
            (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
            (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
            (∀ K (v : DirichletEnergySeminorm.Test I μ),
              Tread K (v : DirichletEnergyCompletion.Space I μ) =
                EnergyTestLocalL2.reading I μ K.val K.property v) ∧
            (∀ K : {K : Set M // IsCompact K},
              f =ᵐ[μ.restrict K.val] (Tread K w : M → ℝ) ∧
                MemLp f 2 (μ.restrict K.val)) ∧
            energy = w ∧
            (∀ v : DirichletEnergySeminorm.Test I μ,
              Integrable (fun p ↦ G p
                (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) p)) μ ∧
              (∫ p, G p (ContGrad.grad I
                (DirichletEnergySeminorm.fn I μ v) p) ∂μ) =
                  ∫ p in Kload.val,
                    ρ p * DirichletEnergySeminorm.fn I μ v p ∂μ) ∧
            (∀ (chart' : M) (z' : E), z' ∈ frontier (range I) →
              z' ∈ (extChartAt I chart').target →
              ∃ r' : ℝ, 0 < r' ∧
                let T := AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z')
                OriginalCenteredFixedHessian.OnBall
                  (fun x ↦ f ((extChartAt I chart').symm (T.symm x)))
                  (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                    I (halfSpaceBasis e) chart' G i (T.symm x))
                  (T z') r' ∧
                OriginalRobinFixedH2Regularity.FirstTraceOn
                  (fun x ↦ f ((extChartAt I chart').symm (T.symm x)))
                  (fun _ ↦ 0) (T z') r') ∧
            WeakFirstChartSemantics.HasWeakDifferential I
              (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
            MemLp (fun p ↦ ‖G p‖) 2 μ ∧
            RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
              (halfSpaceBasis e).addHaar f G A C u ∧
            FixedBoundaryCarrierAt e chart z f G radius := by
  intro instMetric instContinuous μ instFinite
  obtain ⟨radius, hradius, hfamily⟩ :=
    exists_carrier_at_fixed_boundary
      e g Aatlas hb hcomponent chart z hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro Kload ρ hρ energy henergy hM
  obtain ⟨Tread, w, f, G, A, C, u, hTread, hlocal, _hload, hunique,
    hphys, hboundary, hweak, hG, _henergy, hcarrier, hfixed⟩ :=
    hfamily Kload ρ hρ hM
  exact ⟨Tread, w, f, G, A, C, u, hTread, hlocal,
    hunique energy henergy, hphys, hboundary, hweak, hG, hcarrier, hfixed⟩

set_option maxHeartbeats 1500000 in
/-- A pre-existing Dirichlet-energy element satisfying the same compact
Poisson pairing is the solution whose intrinsic weak-W22 carrier was built
above. This is the uniqueness adapter needed for the Poisson correction in
the compact DtN construction. -/
theorem exists_carrier_of_pairing
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure (M := M) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ),
      MemLp ρ 2 (μ.restrict Kload.val) →
      ∀ c : DirichletEnergyCompletion.Space I μ,
      (∀ v : DirichletEnergySeminorm.Test I μ,
        inner ℝ c (v : DirichletEnergyCompletion.Space I μ) =
          ∫ x in Kload.val, ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) →
      Nonempty M →
      ∃ (T : ∀ K : {K : Set M // IsCompact K},
          DirichletEnergyCompletion.Space I μ →L[ℝ]
            Lp ℝ 2 (μ.restrict K.val))
        (w : DirichletEnergyCompletion.Space I μ)
        (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
        (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
        (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
        (∀ K (v : DirichletEnergySeminorm.Test I μ),
          T K (v : DirichletEnergyCompletion.Space I μ) =
            EnergyTestLocalL2.reading I μ K.val K.property v) ∧
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[μ.restrict K.val] (T K w : M → ℝ) ∧
            MemLp f 2 (μ.restrict K.val)) ∧
        c = w ∧
        (∀ v : DirichletEnergySeminorm.Test I μ,
          Integrable (fun x ↦ G x
            (ContGrad.grad I (DirichletEnergySeminorm.fn I μ v) x)) μ ∧
          (∫ x, G x (ContGrad.grad I
            (DirichletEnergySeminorm.fn I μ v) x) ∂μ) =
              ∫ x in Kload.val,
                ρ x * DirichletEnergySeminorm.fn I μ v x ∂μ) ∧
        (∀ (chart : M) (z : E), z ∈ frontier (range I) →
          z ∈ (extChartAt I chart).target →
          ∃ r : ℝ, 0 < r ∧
            let T := AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)
            OriginalCenteredFixedHessian.OnBall
              (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
              (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                I (halfSpaceBasis e) chart G i (T.symm x))
              (T z) r ∧
            OriginalRobinFixedH2Regularity.FirstTraceOn
              (fun x ↦ f ((extChartAt I chart).symm (T.symm x)))
              (fun _ ↦ 0) (T z) r) ∧
        WeakFirstChartSemantics.HasWeakDifferential I
          (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
        MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
          (halfSpaceBasis e).addHaar f G A C u := by
  intro instMetric instContinuous μ instFinite Kload ρ hρ c hc hM
  obtain ⟨T, w, f, G, A, C, u, hT, hlocal, _hcanonical, _hload, hunique, hphys, hboundary,
    hweak, hG, _he, hcarrier, _hhessianCompact, _hweighted⟩ :=
    exists_carrier e g Aatlas hb hcomponent Kload ρ hρ hM
  exact ⟨T, w, f, G, A, C, u, hT, hlocal, hunique c hc, hphys, hboundary,
    hweak, hG, hcarrier⟩

end SteklovLean.RiemannianEnergyCarrierPoisson

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt.mono

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary_family

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing_at_fixed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing_at_fixed_boundary

/-- info: 'SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCarrierPoisson.exists_carrier_of_pairing
