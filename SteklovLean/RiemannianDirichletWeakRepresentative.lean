module

public import SteklovLean.RiemannianRobinWeakRepresentative
public import SteklovLean.RobinEnergyPhysicalCorrection

@[expose] public section

/-! # Physical representatives of the intrinsic Dirichlet energy completion

The canonical isometric inclusion into the Robin completion transfers its
local scalar readings and weak differential representatives to the
zero-boundary Dirichlet completion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianDirichletWeakRepresentative

open FullChartAffineWeakJet BoundaryInteriorAtlas
open RiemannianChartArea RiemannianGradient

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e

/-- Every intrinsic zero-boundary energy element has compatible local scalar
readings, a global physical `L²` weak differential, the exact Dirichlet
energy identity, and the physical pairing against every original test. -/
theorem exists_representative
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ q ∈ connectedComponent k,
      q ∈ (I e).boundary M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e)
        (b e).addHaar (b e)
    ∃ L : ∀ K : {K : Set M // IsCompact K},
        DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
          Lp ℝ 2 (dA.restrict K.val),
      (∀ K (u : DirichletEnergySeminorm.Test (I e) dA),
        L K (u : DirichletEnergyCompletion.Space (I e) dA) =
          EnergyTestLocalL2.reading (I e) dA K.val K.property u) ∧
      ∀ z : DirichletEnergyCompletion.Space (I e) dA,
        ∃ (f : M → ℝ)
          (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
          Measurable f ∧
          MemLp (fun p ↦ ‖G p‖) 2 dA ∧
          ‖z‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[dA.restrict K.val] (L K z : M → ℝ) ∧
              MemLp f 2 (dA.restrict K.val)) ∧
          (∀ v : DirichletEnergySeminorm.Test (I e) dA,
            Integrable (fun p ↦ G p
              (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p)) dA ∧
            inner ℝ z (v : DirichletEnergyCompletion.Space (I e) dA) =
              ∫ p, G p (ContGrad.grad (I e)
                (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA) ∧
          WeakFirstChartSemantics.HasWeakDifferential
            (I e) (b e).addHaar (b e) f G := by
  intro instMetric instContinuous dA instFinite
  let ν := RiemannianGlobalBoundaryMeasure.boundaryMeasure e C g hb
  letI : IsFiniteMeasure ν :=
    (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C g hb).1
  have hν : ∀ᵐ p ∂ν, p ∈ (I e).boundary M := by
    change ∀ᵐ p ∂RiemannianGlobalBoundaryMeasure.boundaryMeasure e C g hb,
      p ∈ (I e).boundary M
    rw [← (RiemannianGlobalBoundaryMeasure.boundaryMeasure_spec e C g hb).2.1]
    exact ae_restrict_mem hb.measurableSet
  obtain ⟨T, hT, hrep⟩ :=
    RiemannianRobinWeakRepresentative.exists_representative
      e g C hb hcomponent
  let L : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val) := fun K ↦
    (T K).comp (DirichletToRobinEnergy.inclusion (I e) dA ν hν)
  have hL (K : {K : Set M // IsCompact K})
      (u : DirichletEnergySeminorm.Test (I e) dA) :
      L K (u : DirichletEnergyCompletion.Space (I e) dA) =
        EnergyTestLocalL2.reading (I e) dA K.val K.property u := by
    change T K (DirichletToRobinEnergy.inclusion (I e) dA ν hν
      (u : DirichletEnergyCompletion.Space (I e) dA)) = _
    rw [DirichletToRobinEnergy.inclusion_coe]
    have hTk := hT K (DirichletToRobinEnergy.testMap (I e) dA ν u)
    rw [hTk]
    apply Lp.ext
    filter_upwards [
      RobinEnergyTestLocalL2.reading_ae (I e) dA ν K.val K.property
        (DirichletToRobinEnergy.testMap (I e) dA ν u),
      EnergyTestLocalL2.reading_ae (I e) dA K.val K.property u] with p hp hq
    exact hp.trans hq.symm
  refine ⟨L, hL, ?_⟩
  intro z
  obtain ⟨f, G, _u, _hu, _hdiff, _hconv, _hhaar, _hscalar,
      hf, hG, hnorm, hlocal, hpair, hweak⟩ :=
    hrep (DirichletToRobinEnergy.inclusion (I e) dA ν hν z)
  refine ⟨f, G, hf, hG, ?_, ?_, ?_, hweak⟩
  · have hboundaryIntegral :
        (∫ p, ((RobinEnergyCompletion.boundary (I e) dA ν
          (DirichletToRobinEnergy.inclusion (I e) dA ν hν z) : M → ℝ) p) ^ 2 ∂ν) = 0 := by
      rw [DirichletToRobinEnergy.boundary_inclusion]
      calc
        _ = ∫ _ : M, (0 : ℝ) ∂ν := integral_congr_ae (by
          filter_upwards [Lp.coeFn_zero ℝ 2 ν] with p hp
          rw [hp]
          exact zero_pow (by decide : 2 ≠ 0))
        _ = 0 := integral_zero _ _
    rw [DirichletToRobinEnergy.norm_inclusion, hboundaryIntegral,
      add_zero] at hnorm
    exact hnorm
  · intro K
    change f =ᵐ[dA.restrict K.val]
        (T K (DirichletToRobinEnergy.inclusion (I e) dA ν hν z) : M → ℝ) ∧
      MemLp f 2 (dA.restrict K.val)
    exact hlocal K
  · intro v
    refine ⟨(hpair (DirichletToRobinEnergy.testMap (I e) dA ν v)).1, ?_⟩
    calc
      inner ℝ z (v : DirichletEnergyCompletion.Space (I e) dA) =
          inner ℝ
            ((DirichletToRobinEnergy.inclusion (I e) dA ν hν).adjoint
              (DirichletToRobinEnergy.inclusion (I e) dA ν hν z))
            (v : DirichletEnergyCompletion.Space (I e) dA) := by
              rw [DirichletToRobinEnergy.adjoint_inclusion]
      _ = inner ℝ (DirichletToRobinEnergy.inclusion (I e) dA ν hν z)
          (DirichletToRobinEnergy.inclusion (I e) dA ν hν
            (v : DirichletEnergyCompletion.Space (I e) dA)) := by
              rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) dA v) p) ∂dA :=
        RobinEnergyPhysicalCorrection.pairing_inclusion
          (I e) (b e).addHaar (b e) ν hν
          (DirichletToRobinEnergy.inclusion (I e) dA ν hν z) G
          (fun q ↦ (hpair q).2) v

/-- The intrinsic geometry supplies a fixed compatible family of local `L²`
readings.  This is the small solver interface obtained by projecting the
reading data from `exists_representative`, without exposing its much larger
physical-carrier conclusion. -/
theorem exists_reading
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ q ∈ connectedComponent k,
      q ∈ (I e).boundary M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (b e).addHaar (b e)
    let _ : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e)
        (b e).addHaar (b e)
    ∃ L : ∀ K : {K : Set M // IsCompact K},
        DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
          Lp ℝ 2 (dA.restrict K.val),
      ∀ K (u : DirichletEnergySeminorm.Test (I e) dA),
        L K (u : DirichletEnergyCompletion.Space (I e) dA) =
          EnergyTestLocalL2.reading (I e) dA K.val K.property u := by
  intro instMetric instContinuous dA instFinite
  obtain ⟨L, hL, _⟩ := exists_representative e g C hb hcomponent
  exact ⟨L, hL⟩

end SteklovLean.RiemannianDirichletWeakRepresentative

/-- info: 'SteklovLean.RiemannianDirichletWeakRepresentative.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirichletWeakRepresentative.exists_representative

/-- info: 'SteklovLean.RiemannianDirichletWeakRepresentative.exists_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianDirichletWeakRepresentative.exists_reading
