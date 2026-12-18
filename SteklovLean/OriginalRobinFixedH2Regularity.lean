module

public import SteklovLean.OriginalRobinBulkBoundaryEstimate
public import SteklovLean.FullChartRobinSmoothLoad
public import SteklovLean.OriginalCenteredFixedHessian
public import SteklovLean.CenteredRobinInteriorEquation
public import SteklovLean.OriginalCenteredLocalHessian

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.OriginalRobinFixedH2Regularity
open FullChartAffineWeakJet FullChartGlobalBoundaryMeasure FullChartBoundaryLength
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric BoundaryInteriorAtlas
open RiemannianGradient FullChartBoundaryParameter WeakW12LocalTraceClassical
open AffineHaarWeakTransport InvariantFieldChartLimits
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- A genuine boundary point in a specified original chart. -/
structure Point where
  chart : M
  coordinate : E
  in_target : coordinate ∈ (extChartAt I chart).target
  in_frontier : coordinate ∈ frontier (range I)

/-- The original first approximation identifies the physical value trace
on a prescribed ball. This witness will be reused for fixed Green cutoffs. -/
def FirstTraceOn (v : CoordinatePlane → ℝ) (u : ℝ → ℝ)
    (z : CoordinatePlane) (s : ℝ) : Prop :=
  ∃ (V : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (S : HalfSpaceWeakFirstApprox.Approx V J),
    (∀ x ∈ Metric.closedBall z s ∩ upperHalfPlane, V x = v x) ∧
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ Metric.closedBall z s →
      HalfSpaceWeakFirstTrace.trace S t = u t

/-- Radii for ALL original boundary chart points are chosen BEFORE the
load. For every C1 physical load, the SAME canonical Robin scalar/covector
has full H2 regularity and the actual value trace on these fixed half-balls.
No H2 bound in terms of the L2 load norm is asserted. -/
theorem exists_physical_solution (F : C2Immersion (M := M) I)
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k, p ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (b).addHaar b
    let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (b).addHaar b
    let ν := boundaryMeasure e C F hb
    let : IsFiniteMeasure ν := (boundaryMeasure_spec e C F hb).1
    ∃ radius : Point (M := M) e → ℝ, (∀ p, 0 < radius p) ∧
    ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν), ContMDiff I 𝓘(ℝ, ℝ) 1 ρ →
      let w := RobinBoundaryResponse.solution I μ ν (hρ.toLp ρ)
      let τ := RobinBoundaryResponse.response I μ ν (hρ.toLp ρ)
      ∃ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
        Measurable f ∧ MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        (∀ K : Set M, IsCompact K → MemLp f 2 (μ.restrict K)) ∧
        WeakFirstChartSemantics.HasWeakDifferential I (b).addHaar b f G ∧
        ‖w‖^2 = (∫ p, ‖G p‖^2 ∂μ) + ∫ p, ((τ : M → ℝ) p)^2 ∂ν ∧
        (∀ v : RobinEnergySeminorm.Test I μ ν,
          Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
          Integrable (fun p ↦ (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
            (∫ p, (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
              ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) ∧
        ∀ p : Point (M := M) e,
          let c := p.chart
          let z := p.coordinate
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          (∀ x ∈ Metric.closedBall (T z) (radius p) ∩ upperHalfPlane,
            T.symm x ∈ (extChartAt I c).target) ∧
          OriginalCenteredFixedHessian.OnBall
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading I b c G i (T.symm x)) (T z) (radius p) ∧
          FirstTraceOn (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t)) (T z) (radius p) := by
  classical
  intro g instMetric instContinuous μ instFinite ν instBoundaryFinite
  have hregions (p : Point (M := M) e) :=
    BoundaryEnergyCutoffRegion.exists_region e p.chart p.coordinate p.in_target p.in_frontier
  choose s D R U η hs hD hR hconv hRT hU hη hηc hηU hone hnorm hd hchart hend using hregions
  have hplateaus (p : Point (M := M) e) := Metric.eventually_nhds_iff.mp (hone p)
  choose ε hε hηball using hplateaus
  refine ⟨fun p ↦ ε p / 2, fun p ↦ half_pos (hε p), ?_⟩
  intro ρ hρ hρC w τ
  obtain ⟨f, G, hf, hG, hlocal, hweak, he, hphys, _hcomponents, hidentity⟩ :=
    OriginalRobinDifferenceIdentity.exists_physical_solution e F C hb hcomponent ρ hρ
  refine ⟨f, G, hf, hG, hlocal, hweak, he, hphys, ?_⟩
  intro p c z T
  have hball : ∀ x ∈ Metric.closedBall (T z) (ε p / 2), η p x = 1 := by
    intro x hx
    exact hηball p (lt_of_le_of_lt hx (half_lt_self (hε p)))
  obtain ⟨κ, B, C₀, hκ, hB, hC, hbulk⟩ :=
    OriginalLocalizedEnergyComparison.integrated e c z F (hR p) (hconv p) (hRT p)
  obtain ⟨β, L, hβ, hL, hden, hdiff⟩ :=
    FullChartConvexBoundaryBuffer.density_bounds e z c F p.in_frontier (hR p) (hconv p) (hRT p)
  obtain ⟨δ₀, hδ₀, K, ψ, hK, hKT, hψ, hψc, hsψ, hplateau, hA, hu, hm, hr, hid⟩ :=
    hidentity c z p.in_frontier (η p) ((hη p).of_le (by simp)) (hηc p) (U p) (hU p)
      (fun _ hx ↦ hηU p hx.1) (hchart p)
  obtain ⟨δ, hδ, hsmall⟩ := BoundaryEnergyLocalization.small_step (b 1) (hs p) hδ₀
  let A := fun i ↦ (K.indicator (fun y ↦ ψ y * OriginalWeakFluxL2.flux b F c G i y)) ∘ T.symm
  let u := fun t ↦ ψ (linePoint e z t) * (τ : M → ℝ) (physicalPoint e z c t)
  let m := fun t ↦ density e z c F t * u t
  let r := fun t ↦ density e z c F t * (ψ (linePoint e z t) * ρ (physicalPoint e z c t))
  let V := scalar e c ψ z f
  let J := fun i x ↦ ψ (T.symm x) * G ((extChartAt I c).symm (T.symm x))
    (frame (trivializationAt E (TangentSpace I (M := M)) c) b i
      ((extChartAt I c).symm (T.symm x))) +
      fderiv ℝ ψ (T.symm x) (b i) * f ((extChartAt I c).symm (T.symm x))
  obtain ⟨S, htrace, heq⟩ := hid
  have hbound (a : ℝ) (ha : ‖boundaryPoint a‖ < δ) :
      RobinBulkBoundaryEstimate.Bound (η p) J u r κ β L (B + C₀ * D p) a := by
    have hstep := hsmall a ha
    have hread := RobinPhysicalCutoffReading.shifted e F c z f G K hKT ψ (η p) δ₀ hδ₀ hplateau
    have hcomparison := hbulk G (fun x ↦ f ((extChartAt I c).symm (T.symm x))) V J A (η p)
      ((hη p).of_le (by simp)) (hηc p) S.first_memLp (fun i ↦ (hA i).restrict upperHalfPlane)
      S.value_memLp a (D p) (hD p).le (by
        intro x hx
        have hends := hend p x hx a hstep.2.2
        exact ⟨hends.1, hends.2, (hnorm p x).2.2, hd p x, hread x hx a hstep.1⟩)
    have hline (t : ℝ) (ht : η p (boundaryPoint t) ≠ 0) :
        t ∈ FullChartBoundaryBuffer.boundaryParameters e z (R p) ∧
          t + a ∈ FullChartBoundaryBuffer.boundaryParameters e z (R p) := by
      have hx : boundaryPoint t ∈ tsupport (η p) ∩ upperHalfPlane :=
        ⟨subset_tsupport (η p) ht, by simp [upperHalfPlane, boundaryPoint]⟩
      have hends := hend p (boundaryPoint t) hx a hstep.2.2
      simpa only [FullChartBoundaryBuffer.boundaryParameters_eq_inverse_affine,
        mem_ofPred_eq, tangentShift_boundary] using hends
    exact RobinBulkBoundaryEstimate.from_balance A m u (density e z c F) r (η p)
      ((hη p).of_le (by simp)) (hηc p) S hm hu hr κ β L B C₀ (D p) a hκ hβ hL.le hC (hD p).le
      (fun _ _ ↦ ⟨rfl, rfl⟩)
      (fun t ht ↦ hden (t+a) (hline t ht).2)
      (fun t ht ↦ hdiff t (hline t ht).1 a (hline t ht).2)
      hcomparison (heq a hstep.2.1).2.2.2
  obtain ⟨Lr, hLr⟩ := FullChartRobinSmoothLoad.exists_lipschitz e F c z p.in_frontier hK hKT ψ hψ hsψ ρ hρC
  obtain ⟨Q, hQ, huniform⟩ := RobinUniformDifferenceEnergy.of_lipschitz_load (η p)
    ((hη p).of_le (by simp)) (hηc p) J u r δ κ β L (B + C₀ * D p) hκ hβ hLr hbound
  have hJc (i : Fin 2) : HasCompactSupport (J i) :=
    ((hψc.comp_homeomorph T.symm).mul_right).add
      (((hψc.fderiv_apply ℝ (b i)).comp_homeomorph T.symm).mul_right)
  have hz0 : boundaryPoint (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hzero : ‖boundaryPoint (0 : ℝ)‖ < δ₀ := by simpa only [hz0, norm_zero] using hδ₀
  have hp (x : CoordinatePlane) (hx : x ∈ tsupport (η p) ∩ upperHalfPlane) :
      T.symm x ∈ K ∧ ψ (T.symm x) = 1 ∧ fderiv ℝ ψ (T.symm x) = 0 := by
    have ht := hplateau x hx 0 hzero
    simp only [tangentShift, hz0, add_zero] at ht
    exact ⟨ht.1, ht.2.2⟩
  have hread (x : CoordinatePlane) (hx : x ∈ tsupport (η p) ∩ upperHalfPlane) :
      T.symm x ∈ (extChartAt I c).target ∧
      V x = f ((extChartAt I c).symm (T.symm x)) ∧
      ∀ i, J i x = gradientFieldChartReading I b c G i (T.symm x) := by
    have ht := hp x hx
    have hh := RobinPhysicalCutoffReading.at_point e F c z f G K hKT ψ x ht.1 ht.2.1 ht.2.2
    exact ⟨hKT ht.1, hh.1, hh.2.1⟩
  have hsupport : Metric.closedBall (T z) (ε p / 2) ∩ upperHalfPlane ⊆
      tsupport (η p) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨subset_tsupport (η p) (by change η p x ≠ 0; rw [hball x hx.1]; norm_num), hx.2⟩
  have htangent := RobinFixedTangentDerivatives.of_uniform_bound (η p) ((hη p).of_le (by simp))
    (hηc p) J (fun i x ↦ gradientFieldChartReading I b c G i (T.symm x))
    S.first_memLp hJc (T z) (ε p / 2) hball u δ Q hδ hQ huniform
    (fun x hx ↦ (hread x hx).2.2)
  refine ⟨fun x hx ↦ (hread x (hsupport hx)).1, ?_, V, J, S,
    fun x hx ↦ (hread x (hsupport hx)).2.1, ?_⟩
  · apply OriginalCenteredFixedHessian.of_tangent e F c z (η p) V _ J _ S (ε p / 2)
      hball hread htangent
    intro φ hφ hc hφs
    have h := CenteredRobinInteriorEquation.of_physical_solution e C F hb c z p.in_frontier
      (τ : M → ℝ) ρ G hphys φ hφ hc hφs
    simpa only [OriginalWeakFluxL2.flux] using h
  · filter_upwards [htrace] with t ht htball
    have hupp : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
    have hψone := (hp (boundaryPoint t) (hsupport ⟨htball, hupp⟩)).2.1
    have hline : ψ (linePoint e z t) = 1 := by
      simpa only [FullChartBoundaryParameter.linePoint_eq_inverse_affine] using hψone
    exact ht.trans (by rw [hline, one_mul])

end SteklovLean.OriginalRobinFixedH2Regularity

/-- info: 'SteklovLean.OriginalRobinFixedH2Regularity.Point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinFixedH2Regularity.Point

/-- info: 'SteklovLean.OriginalRobinFixedH2Regularity.FirstTraceOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinFixedH2Regularity.FirstTraceOn

/-- info: 'SteklovLean.OriginalRobinFixedH2Regularity.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinFixedH2Regularity.exists_physical_solution
