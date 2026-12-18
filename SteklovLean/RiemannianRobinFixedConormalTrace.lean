module

public import SteklovLean.RiemannianRobinFixedH2Regularity
public import SteklovLean.RiemannianBoundaryNormalReading
public import SteklovLean.FixedHessianGreenPatch
public import SteklovLean.RiemannianRobinGreenConormal

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.RiemannianRobinFixedConormalTrace
open FullChartAffineWeakJet RiemannianGlobalBoundaryMeasure RiemannianBoundaryLength
open RiemannianChartFlux BoundaryInteriorAtlas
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

/-- Constructed Green data retain both the signed flux and the outward unit
normal derivative of the same scalar and differential on the same region. -/
def Trace (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (u R d : ℝ → ℝ) (a n : Fin 2 → ℝ → ℝ)
    (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane) : Prop :=
  ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
    let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)
    ∃ Q : UpperGreenW22Data (fun x ↦ χ x*v x) q r,
      (∀ i, tsupport (q i) ⊆ tsupport χ) ∧ (∀ i j, tsupport (r i j) ⊆ tsupport χ) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → Q.valueTrace t = u t) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O →
        -(∑ j, a j t * Q.firstTrace j t) = d t * R t ∧
        (∑ j, n j t * Q.firstTrace j t) = R t

/-- Choose the chart radii, smooth Green cutoffs, and nonempty open unit
regions BEFORE ALL loads. Every C1 physical load then has the SAME canonical
Robin solution, whose compact Green data have the actual value and signed
physical conormal traces on those fixed regions. This does not assert an
L2-controlled H1 estimate, nor a conormal identity outside the unit regions. -/
theorem exists_physical_solution (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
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
    ∃ Tread : RobinEnergyLocalReading.Family I μ ν,
      RobinEnergyLocalReading.OnTests I μ ν Tread ∧
    ∃ (radius : OriginalRobinFixedH2Regularity.Point (M := M) e → ℝ)
      (χ : OriginalRobinFixedH2Regularity.Point (M := M) e → CoordinatePlane → ℝ)
      (O : OriginalRobinFixedH2Regularity.Point (M := M) e → Set CoordinatePlane),
      (∀ p, let T := affine (coordinateFrame e) (-coordinateFrame e p.coordinate)
        0 < radius p ∧ ContDiff ℝ ∞ (χ p) ∧ HasCompactSupport (χ p) ∧
        tsupport (χ p) ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        (∀ x, 0 ≤ χ p x ∧ χ p x ≤ 1) ∧
        IsOpen (O p) ∧ T p.coordinate ∈ O p ∧
        O p ⊆ Metric.ball (T p.coordinate) (radius p) ∧
        ∀ x ∈ O p, χ p =ᶠ[𝓝 x] fun _ ↦ 1) ∧
    ∀ (ρ : M → ℝ) (hρ : MemLp ρ 2 ν), ContMDiff I 𝓘(ℝ, ℝ) 1 ρ →
      let w := RobinBoundaryResponse.solution I μ ν (hρ.toLp ρ)
      let τ := RobinBoundaryResponse.response I μ ν (hρ.toLp ρ)
      ∃ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
        Measurable f ∧ MemLp (fun p ↦ ‖G p‖) 2 μ ∧
        (∀ K : Set M, IsCompact K → MemLp f 2 (μ.restrict K)) ∧
        RobinEnergyLocalReading.Reads I μ ν Tread w f ∧
        WeakFirstChartSemantics.HasWeakDifferential I (b).addHaar b f G ∧
        ‖w‖^2 = (∫ p, ‖G p‖^2 ∂μ) + ∫ p, ((τ : M → ℝ) p)^2 ∂ν ∧
        (∀ v : RobinEnergySeminorm.Test I μ ν,
          Integrable (fun p ↦ G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p)) μ ∧
          Integrable (fun p ↦ (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          Integrable (fun p ↦ ρ p * RobinEnergySeminorm.fn I μ ν v p) ν ∧
          (∫ p, G p (ContGrad.grad I (RobinEnergySeminorm.fn I μ ν v) p) ∂μ) +
            (∫ p, (τ : M → ℝ) p * RobinEnergySeminorm.fn I μ ν v p ∂ν) =
              ∫ p, ρ p * RobinEnergySeminorm.fn I μ ν v p ∂ν) ∧
        ∀ p : OriginalRobinFixedH2Regularity.Point (M := M) e,
          let c := p.chart
          let z := p.coordinate
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          (∀ x ∈ Metric.closedBall (T z) (radius p) ∩ upperHalfPlane,
            T.symm x ∈ (extChartAt I c).target) ∧
          Trace
            (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading I b c G i (T.symm x))
            (fun t ↦ (τ : M → ℝ) (physicalPoint e z c t))
            (fun t ↦ ρ (physicalPoint e z c t) - (τ : M → ℝ) (physicalPoint e z c t))
            (density e g z c)
            (fun j t ↦ fluxCoeff I b c 0 j (physicalPoint e z c t))
            (fun j t ↦ RiemannianChartConormal.conormalCoeff I b c j (physicalPoint e z c t))
            (χ p) (O p) := by
  classical
  intro instMetric instContinuous μ instFinite ν instBoundaryFinite
  obtain ⟨Tread, hTread, radius, hpositive, hsolutions⟩ :=
    RiemannianRobinFixedH2Regularity.exists_physical_solution e g C hb hcomponent
  have hcutoffs (p : OriginalRobinFixedH2Regularity.Point (M := M) e) :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate))
      Metric.isOpen_ball (singleton_subset_iff.mpr (Metric.mem_ball_self (hpositive p)))
  choose χ D hχ hc hsupport hunit hnorm hD hd using hcutoffs
  let O := fun p : OriginalRobinFixedH2Regularity.Point (M := M) e ↦
    interior {x | χ p x = 1} ∩
      Metric.ball ((affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate) (radius p)
  have hO (p) : IsOpen (O p) := isOpen_interior.inter Metric.isOpen_ball
  have hOs (p) : O p ⊆ Metric.ball
      ((affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate) (radius p) :=
    inter_subset_right
  have hone (p) (x : CoordinatePlane) (hx : x ∈ O p) : χ p =ᶠ[𝓝 x] fun _ ↦ 1 :=
    mem_interior_iff_mem_nhds.mp hx.1
  refine ⟨Tread, hTread, radius, χ, O, ?_, ?_⟩
  · intro p T
    exact ⟨hpositive p, hχ p, hc p, hsupport p,
      fun x ↦ ⟨(hnorm p x).1, (hnorm p x).2.1⟩,
      hO p, ⟨mem_interior_iff_mem_nhds.mpr (hunit p (T p.coordinate) (mem_singleton _)),
        Metric.mem_ball_self (hpositive p)⟩, hOs p, hone p⟩
  · intro ρ hρ hρC w τ
    obtain ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, hregularity⟩ := hsolutions ρ hρ hρC
    refine ⟨f, G, hf, hG, hlocal, hreadEnergy, hweak, he, hphys, ?_⟩
    intro p c z T
    obtain ⟨hchart, hhess, V, J, S, hread, htrace⟩ := hregularity p
    obtain ⟨H, Q, hsq, hsr, htr⟩ := FixedHessianGreenPatch.of_hessian hhess S hread htrace
      (χ p) (hχ p) (hc p) (hsupport p) (O p) (hO p) (hOs p)
      (fun x hx ↦ (hone p x hx).eq_of_nhds)
    refine ⟨hchart, H, Q, hsq, hsr, htr, ?_⟩
    have hflux := RiemannianRobinGreenConormal.of_physical_solution e g C hb c z p.in_frontier
      (τ : M → ℝ) ρ G (Lp.memLp τ) hρ hphys Q Metric.isOpen_ball (hO p) (hOs p)
      (fun x hx ↦ hchart x ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩)
      (χ p) (hχ p) (hc p) (hsupport p)
      (fun x hx ↦ (hone p x hx).eq_of_nhds) (by
        intro x hx i
        have hunit := hone p x hx.1
        have hderiv : fderiv ℝ (χ p) x = 0 := by
          rw [hunit.fderiv_eq]
          simp
        dsimp only [LocalWeakSecondCutoff.first]
        rw [hunit.eq_of_nhds, hderiv, one_mul, zero_apply, mul_zero, add_zero])
    filter_upwards [hflux] with t ht htO
    have hupper : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
    have htarget := hchart (boundaryPoint t) ⟨Metric.ball_subset_closedBall (hOs p htO), hupper⟩
    have hparameter : t ∈ parameterDomain e z c := by
      change linePoint e z t ∈ (extChartAt I c).target
      simpa only [linePoint_eq_inverse_affine] using htarget
    exact ⟨ht htO, RiemannianBoundaryNormalReading.of_flux e g z c hparameter _ _ (ht htO)⟩

end SteklovLean.RiemannianRobinFixedConormalTrace

/-- info: 'SteklovLean.RiemannianRobinFixedConormalTrace.exists_physical_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinFixedConormalTrace.exists_physical_solution
