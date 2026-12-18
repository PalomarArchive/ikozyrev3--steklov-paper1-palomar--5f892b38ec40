module

public import SteklovLean.RiemannianNeighborhoodCarrierTargetWeak
public import SteklovLean.RiemannianEnergyCarrierPoisson
public import SteklovLean.FiniteDimensionalMemLpFamily

@[expose] public section

/-!
# Compact physical carriers give fixed-atlas compatible W²,² data

On a compact manifold the compact-local value and Hessian estimates produced
by the intrinsic Poisson construction are global estimates.  With the unit
weight all three weighted measures are the physical Riemannian measure, so a
neighbourhood carrier can be packaged on any fixed full atlas without adding
new analytic hypotheses.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.RiemannianCompactCarrierCompatible
open GenuineWeakW22 InvariantWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)

theorem unit_weight (s : ℝ) :
    (Pointwise.riemannianMeasure I μ b).withDensity
      (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) s) =
        Pointwise.riemannianMeasure I μ b := by
  rw [Pointwise.wt_one]
  exact withDensity_one

set_option maxHeartbeats 1000000 in
/-- Compact-local physical bounds fill the three global slots required by the
fixed-atlas compatible weak-W²,² package. -/
def of_compact_isCarrier
    (hE : Module.finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcarrier : RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G Hess A u)
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hvalue : ∀ K : {K : Set M // IsCompact K},
      MemLp f 2 ((Pointwise.riemannianMeasure I μ b).restrict K.val))
    (hgradient : MemLp (fun p ↦ ‖G p‖) 2
      (Pointwise.riemannianMeasure I μ b))
    (hhessian : ∀ K : Set M, IsCompact K →
      MemLp (invariantHessianNorm I hE u) 2
        ((Pointwise.riemannianMeasure I μ b).restrict K)) :
    RiemannianCompatibleWeakW22.CompatibleWeakW22
      I μ b (fun _ : M ↦ (1 : ℝ)) 0 hE (D.fullAtlas I) := by
  have hv : MemLp u.fn 2 (Pointwise.riemannianMeasure I μ b) := by
    rw [hcarrier.1]
    simpa only [Measure.restrict_univ] using hvalue ⟨Set.univ, isCompact_univ⟩
  have hg : MemLp (invariantGradientNorm I u) 2
      (Pointwise.riemannianMeasure I μ b) := by
    change MemLp (fun p ↦ ‖u.gradient p‖) 2
      (Pointwise.riemannianMeasure I μ b)
    rw [hcarrier.2.1]
    exact hgradient
  have hh : MemLp (invariantHessianNorm I hE u) 2
      (Pointwise.riemannianMeasure I μ b) := by
    simpa only [Measure.restrict_univ] using hhessian Set.univ isCompact_univ
  apply RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier
    I μ b A u (fun _ : M ↦ (1 : ℝ)) 0 hE f G Hess hcarrier D
  · change MemLp u.fn 2
      ((Pointwise.riemannianMeasure I μ b).withDensity
        (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) (2 * 0)))
    rwa [unit_weight]
  · change MemLp (invariantGradientNorm I u) 2
      ((Pointwise.riemannianMeasure I μ b).withDensity
        (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) (2 * 0 + 2)))
    rwa [unit_weight]
  · change MemLp (invariantHessianNorm I hE u) 2
      ((Pointwise.riemannianMeasure I μ b).withDensity
        (Pointwise.wt (fun _ : M ↦ (1 : ℝ)) (2 * 0 + 4)))
    rwa [unit_weight]

/-- Physical readings of the compact fixed-atlas package.  In particular,
changing from the carrier atlas to the prescribed full atlas does not change
the Poisson field represented by the weak-W²,² object. -/
theorem of_compact_isCarrier_readings
    (hE : Module.finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hcarrier : RiemannianWeakW22CarrierAssembly.IsCarrier I b μ f G Hess A u)
    (D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hvalue : ∀ K : {K : Set M // IsCompact K},
      MemLp f 2 ((Pointwise.riemannianMeasure I μ b).restrict K.val))
    (hgradient : MemLp (fun p ↦ ‖G p‖) 2
      (Pointwise.riemannianMeasure I μ b))
    (hhessian : ∀ K : Set M, IsCompact K →
      MemLp (invariantHessianNorm I hE u) 2
        ((Pointwise.riemannianMeasure I μ b).restrict K)) :
    let v := of_compact_isCarrier I μ b hE f G Hess A u hcarrier D
      hvalue hgradient hhessian
    (InvariantWeakW22T.raw I μ b v.1).fn = f ∧
      (InvariantWeakW22T.raw I μ b v.1).gradient = G ∧
      (∀ᵐ p ∂Pointwise.riemannianMeasure I μ b,
        (InvariantWeakW22T.raw I μ b v.1).hessian p = Hess p) := by
  dsimp only [of_compact_isCarrier,
    RiemannianNeighborhoodCarrierTargetWeak.compatible_of_isCarrier]
  exact ⟨RiemannianWeakW22CarrierAssembly.IsCarrier.fn_eq I b
      (C := A) (u := u) hcarrier,
    RiemannianWeakW22CarrierAssembly.IsCarrier.gradient_eq I b
      (C := A) (u := u) hcarrier,
    RiemannianWeakW22CarrierAssembly.IsCarrier.hessian_eq_ae I b
      (C := A) (u := u) hcarrier⟩

end SteklovLean.RiemannianCompactCarrierCompatible

namespace SteklovLean.RiemannianEnergyCompactCompatiblePoisson
open GenuineWeakW22 InvariantWeakW22
open FullChartAffineWeakJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

set_option maxHeartbeats 1500000 in
/-- On a compact surface the intrinsic Poisson construction directly yields
a compatible weak-W²,² representative on any prescribed full countable
atlas.  The conclusion retains both the sourced physical weak equation and
the local zero first-trace readings at every boundary point.  No global
Hessian hypothesis is added: it is the compact-local bound already proved by
the energy construction, evaluated on `univ`. -/
theorem exists_compatible
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (Kload : {K : Set M // IsCompact K}) (ρ : M → ℝ),
      MemLp ρ 2 (μ.restrict Kload.val) → Nonempty M →
      ∃ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
        (Hess : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
        (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
        RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
          (halfSpaceBasis e).addHaar f G Hess C u ∧
        ∃ v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
            (halfSpaceBasis e).addHaar (halfSpaceBasis e) (fun _ : M ↦ (1 : ℝ)) 0
            (by simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e)))
            (D.fullAtlas I),
          (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e) v.1).fn = f ∧
          (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e) v.1).gradient = G ∧
          (∀ᵐ p ∂μ, (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e) v.1).hessian p = Hess p) ∧
          WeakFirstChartSemantics.HasWeakDifferential I
            (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
          (∀ test : DirichletEnergySeminorm.Test I μ,
            Integrable (fun x ↦ G x
              (ContGrad.grad I (DirichletEnergySeminorm.fn I μ test) x)) μ ∧
            (∫ x, G x (ContGrad.grad I
              (DirichletEnergySeminorm.fn I μ test) x) ∂μ) =
                ∫ x in Kload.val,
                  ρ x * DirichletEnergySeminorm.fn I μ test x ∂μ) ∧
          (∀ (c : M) (z : E), z ∈ frontier (range I) →
            z ∈ (extChartAt I c).target →
            ∃ radius : ℝ, 0 < radius ∧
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
                (fun _ ↦ 0) (T z) radius) := by
  intro instMetric instContinuous μ Kload ρ hρ hM
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := instContinuous
  letI : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨T, w, f, G, Hess, C, u, _hT, hlocal, _hcanonical, _hload, _hunique,
    hphysical, hboundary, hweak, hgradient, _henergyGradient, hcarrier,
    hhessian, _hweighted⟩ :=
      RiemannianEnergyCarrierPoisson.exists_carrier e g Aatlas hb hcomponent
        Kload ρ hρ hM
  let hE : Module.finrank ℝ E = 2 := by
    simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))
  let v := RiemannianCompactCarrierCompatible.of_compact_isCarrier
    I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    hE
    f G Hess C u hcarrier D (fun K ↦ (hlocal K).2) hgradient hhessian
  obtain ⟨hfn, hgrad, hhess⟩ :=
    RiemannianCompactCarrierCompatible.of_compact_isCarrier_readings
    I (halfSpaceBasis e).addHaar (halfSpaceBasis e) hE
    f G Hess C u hcarrier D (fun K ↦ (hlocal K).2) hgradient hhessian
  exact ⟨f, G, Hess, C, u, hcarrier, v, hfn, hgrad, hhess,
    hweak, hphysical, hboundary⟩

/-- A prescribed energy element with the compact Poisson pairing is exactly
the energy solution underlying a compatible weak-W²,² representative.  This
retains the equality needed to attach coefficientwise physical carriers to a
previously constructed linear family in the energy completion. -/
theorem exists_compatible_of_pairing
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas D : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (Kload : {K : Set M // IsCompact K}) (load : M → ℝ),
      MemLp load 2 (dA.restrict Kload.val) →
      ∀ energy : DirichletEnergyCompletion.Space I dA,
        (∀ test : DirichletEnergySeminorm.Test I dA,
          inner ℝ energy
              (test : DirichletEnergyCompletion.Space I dA) =
            ∫ x in Kload.val,
              load x * DirichletEnergySeminorm.fn I dA test x ∂dA) →
        Nonempty M →
        ∃ (T : ∀ K : {K : Set M // IsCompact K},
            DirichletEnergyCompletion.Space I dA →L[ℝ]
              Lp ℝ 2 (dA.restrict K.val))
          (w : DirichletEnergyCompletion.Space I dA)
          (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
          (Hess : ∀ p : M, TangentSpace I p →L[ℝ]
            TangentSpace I p →L[ℝ] ℝ)
          (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
          (∀ K (test : DirichletEnergySeminorm.Test I dA),
            T K (test : DirichletEnergyCompletion.Space I dA) =
              EnergyTestLocalL2.reading I dA K.val K.property test) ∧
          (∀ K : {K : Set M // IsCompact K},
            f =ᵐ[dA.restrict K.val] (T K w : M → ℝ) ∧
              MemLp f 2 (dA.restrict K.val)) ∧
          energy = w ∧
          MemLp (fun p ↦ ‖G p‖) 2 dA ∧
          ‖energy‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
          RiemannianWeakW22CarrierAssembly.IsCarrier I (halfSpaceBasis e)
            (halfSpaceBasis e).addHaar f G Hess C u ∧
          ∃ v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
              (halfSpaceBasis e).addHaar (halfSpaceBasis e)
              (fun _ : M ↦ (1 : ℝ)) 0
              (by simpa using
                (Module.finrank_eq_card_basis (halfSpaceBasis e)))
              (D.fullAtlas I),
            (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
                (halfSpaceBasis e) v.1).fn = f ∧
            (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
                (halfSpaceBasis e) v.1).gradient = G ∧
            (∀ᵐ p ∂dA, (InvariantWeakW22T.raw I
                (halfSpaceBasis e).addHaar
                (halfSpaceBasis e) v.1).hessian p = Hess p) ∧
            WeakFirstChartSemantics.HasWeakDifferential I
              (halfSpaceBasis e).addHaar (halfSpaceBasis e) f G ∧
            (∀ test : DirichletEnergySeminorm.Test I dA,
              Integrable (fun x ↦ G x
                (ContGrad.grad I
                  (DirichletEnergySeminorm.fn I dA test) x)) dA ∧
              (∫ x, G x (ContGrad.grad I
                (DirichletEnergySeminorm.fn I dA test) x) ∂dA) =
                  ∫ x in Kload.val,
                    load x * DirichletEnergySeminorm.fn I dA test x ∂dA) ∧
            ∀ (c : M) (z : E), z ∈ frontier (range I) →
              z ∈ (extChartAt I c).target →
              ∃ radius : ℝ, 0 < radius ∧
                let T := AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)
                OriginalCenteredFixedHessian.OnBall
                  (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
                  (fun i x ↦
                    InvariantFieldChartLimits.gradientFieldChartReading
                      I (halfSpaceBasis e) c G i (T.symm x))
                  (T z) radius ∧
                OriginalRobinFixedH2Regularity.FirstTraceOn
                  (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
                  (fun _ ↦ 0) (T z) radius := by
  intro instMetric instContinuous dA Kload load hload energy henergy hM
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨T, w, f, G, Hess, C, u, hT, hlocal, _hcanonical, _hload,
    hunique, hphysical, hboundary, hweak, hgradient, henergyGradient, hcarrier,
    hhessian, _hweighted⟩ :=
      RiemannianEnergyCarrierPoisson.exists_carrier
        e g Aatlas hb hcomponent Kload load hload hM
  have henergyEq : energy = w := hunique energy henergy
  have henergyGradient' : ‖energy‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA := by
    rw [henergyEq]
    exact henergyGradient
  let hE : Module.finrank ℝ E = 2 := by
    simpa using (Module.finrank_eq_card_basis (halfSpaceBasis e))
  let v := RiemannianCompactCarrierCompatible.of_compact_isCarrier
    I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    hE f G Hess C u hcarrier D (fun K ↦ (hlocal K).2) hgradient hhessian
  obtain ⟨hfn, hgrad, hhess⟩ :=
    RiemannianCompactCarrierCompatible.of_compact_isCarrier_readings
      I (halfSpaceBasis e).addHaar (halfSpaceBasis e) hE
      f G Hess C u hcarrier D (fun K ↦ (hlocal K).2) hgradient hhessian
  exact ⟨T, w, f, G, Hess, C, u, hT, hlocal, henergyEq, hgradient,
    henergyGradient', hcarrier,
    v, hfn, hgrad, hhess, hweak, hphysical, hboundary⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- One constant, determined by the compact geometry, bounds an entire
finite-dimensional energy-solution family by the physical `L²` norm of its
load. -/
def HasEnergyFamilyL2Bound
    {Y : Type*} [NormedAddCommGroup Y]
    (dA : Measure M)
    (load : V →ₗ[ℝ] (M → ℝ))
    (W : V → Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V,
    ‖W v‖ ≤ C * (eLpNorm (load v) 2 (dA.restrict Set.univ)).toReal

/-- One geometry constant controls a collection of finite-dimensional load
families, with the collection parameter outside the constant quantifier. -/
def HasUniformEnergyFamilyL2Bound
    {Λ Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (dA : Measure M)
    (load : Λ → V →ₗ[ℝ] (M → ℝ))
    (W : Λ → V →L[ℝ] Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : Λ, ∀ v : V,
    ‖W κ v‖ ≤ C * (eLpNorm (load κ v) 2 (dA.restrict Set.univ)).toReal

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

/-- A finite-dimensional linear family of compact `L²` loads has one
canonical continuous linear family of Dirichlet-energy solutions.  The local
reading operator is chosen once, before the load parameter, so linearity is
not reconstructed from unrelated coefficientwise existence statements. -/
theorem exists_energy_solution_family
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (load : V →ₗ[ℝ] (M → ℝ)),
      (∀ v, MemLp (load v) 2 (dA.restrict Set.univ)) →
      ∃ W : V →L[ℝ] DirichletEnergyCompletion.Space I dA,
        HasEnergyFamilyL2Bound dA load W ∧
        ∀ (v : V) (test : DirichletEnergySeminorm.Test I dA),
          inner ℝ (W v) (test : DirichletEnergyCompletion.Space I dA) =
            ∫ x in Set.univ, load v x *
              DirichletEnergySeminorm.fn I dA test x ∂dA := by
  intro instMetric instContinuous dA load hload
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨T, hT, _hrepresentatives⟩ :=
    RiemannianEnergyCompactHessianPoisson.exists_solution
      e g Aatlas hb hcomponent
  let Kload : {K : Set M // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  let loadLp := FiniteDimensionalMemLpFamily.toLpContinuousLinear
    (dA.restrict Kload.val) load (fun v ↦ by simpa only [Kload] using hload v)
  let R : DirichletEnergyCompletion.Space I dA →L[ℝ]
      Lp ℝ 2 (dA.restrict Kload.val) := T Kload
  let W : V →L[ℝ] DirichletEnergyCompletion.Space I dA :=
    (EnergyL2Pairing.solution R).comp loadLp
  have hWnorm : HasEnergyFamilyL2Bound dA load W := by
    unfold HasEnergyFamilyL2Bound
    refine ⟨‖R‖, norm_nonneg R, ?_⟩
    intro v
    change ‖EnergyL2Pairing.solution R
      ((hload v).toLp (load v))‖ ≤ _
    calc
      _ ≤ ‖R‖ * ‖(hload v).toLp (load v)‖ :=
        EnergyL2Pairing.norm_solution_le R _
      _ = ‖R‖ * (eLpNorm (load v) 2
          (dA.restrict Set.univ)).toReal := by
        rw [Lp.norm_toLp]
  refine ⟨W, hWnorm, ?_⟩
  intro v test
  change inner ℝ
      (EnergyL2Pairing.solution R
        ((hload v).toLp (load v)))
      (test : DirichletEnergyCompletion.Space I dA) = _
  rw [EnergyL2Pairing.inner_solution_toLp]
  change ∫ x, load v x * (T Kload test : M → ℝ) x ∂_ = _
  rw [hT Kload test]
  apply integral_congr_ae
  filter_upwards [EnergyTestLocalL2.reading_ae
      I dA Kload.val Kload.property test] with x hx
  rw [hx]

/-- A collection of finite-dimensional physical `L²` load families has
energy solutions controlled by one constant chosen before the collection
parameter.  The fixed local reading and its adjoint are constructed only
once; only the `L²` realization of each load family varies with `κ`. -/
theorem exists_uniform_energy_solution_families
    {Λ : Type*}
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (load : Λ → V →ₗ[ℝ] (M → ℝ)),
      (∀ κ v, MemLp (load κ v) 2 (dA.restrict Set.univ)) →
      ∃ W : Λ → V →L[ℝ] DirichletEnergyCompletion.Space I dA,
        HasUniformEnergyFamilyL2Bound dA load W ∧
        ∀ (κ : Λ) (v : V) (test : DirichletEnergySeminorm.Test I dA),
          inner ℝ (W κ v) (test : DirichletEnergyCompletion.Space I dA) =
            ∫ x in Set.univ, load κ v x *
              DirichletEnergySeminorm.fn I dA test x ∂dA := by
  intro instMetric instContinuous dA load hload
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨T, hT, _hrepresentatives⟩ :=
    RiemannianEnergyCompactHessianPoisson.exists_solution
      e g Aatlas hb hcomponent
  let Kload : {K : Set M // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  let loadLp (κ : Λ) := FiniteDimensionalMemLpFamily.toLpContinuousLinear
    (dA.restrict Kload.val) (load κ)
      (fun v ↦ by simpa only [Kload] using hload κ v)
  let R : DirichletEnergyCompletion.Space I dA →L[ℝ]
      Lp ℝ 2 (dA.restrict Kload.val) := T Kload
  let W (κ : Λ) : V →L[ℝ] DirichletEnergyCompletion.Space I dA :=
    (EnergyL2Pairing.solution R).comp (loadLp κ)
  have hWnorm : HasUniformEnergyFamilyL2Bound dA load W := by
    unfold HasUniformEnergyFamilyL2Bound
    refine ⟨‖R‖, norm_nonneg R, ?_⟩
    intro κ v
    change ‖EnergyL2Pairing.solution R
      ((hload κ v).toLp (load κ v))‖ ≤ _
    calc
      _ ≤ ‖R‖ * ‖(hload κ v).toLp (load κ v)‖ :=
        EnergyL2Pairing.norm_solution_le R _
      _ = ‖R‖ * (eLpNorm (load κ v) 2
          (dA.restrict Set.univ)).toReal := by
        rw [Lp.norm_toLp]
  refine ⟨W, hWnorm, ?_⟩
  intro κ v test
  change inner ℝ
      (EnergyL2Pairing.solution R
        ((hload κ v).toLp (load κ v)))
      (test : DirichletEnergyCompletion.Space I dA) = _
  rw [EnergyL2Pairing.inner_solution_toLp]
  change ∫ x, load κ v x * (T Kload test : M → ℝ) x ∂_ = _
  rw [hT Kload test]
  apply integral_congr_ae
  filter_upwards [EnergyTestLocalL2.reading_ae
      I dA Kload.val Kload.property test] with x hx
  rw [hx]

/-- Every linear energy family with the prescribed test pairing obeys the
same physical `L²` bound as the canonical adjoint family.  Density of the
original energy tests identifies the two families coefficientwise. -/
theorem energy_family_l2_bound_of_pairing
    (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (Aatlas : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
    (hb : IsCompact ((I).boundary M))
    (hcomponent : ∀ k : M, ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (load : V →ₗ[ℝ] (M → ℝ)),
      (∀ v, MemLp (load v) 2 (dA.restrict Set.univ)) →
      ∀ W : V →L[ℝ] DirichletEnergyCompletion.Space I dA,
        (∀ (v : V) (test : DirichletEnergySeminorm.Test I dA),
          inner ℝ (W v) (test : DirichletEnergyCompletion.Space I dA) =
            ∫ x in Set.univ, load v x *
              DirichletEnergySeminorm.fn I dA test x ∂dA) →
        HasEnergyFamilyL2Bound dA load W := by
  intro instMetric instContinuous dA load hload W hW
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := instMetric
  letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instContinuous
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := M) I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨Wcanonical, ⟨C, hC, hcanonicalBound⟩, hcanonical⟩ :=
    exists_energy_solution_family e g Aatlas hb hcomponent load hload
  refine ⟨C, hC, ?_⟩
  intro v
  have heq : W v = Wcanonical v := by
    apply (InnerProductSpace.toDual ℝ
      (DirichletEnergyCompletion.Space I dA)).injective
    apply ContinuousLinearMap.ext
    intro z
    induction z using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih test => exact (hW v test).trans (hcanonical v test).symm
  rw [heq]
  exact hcanonicalBound v

end SteklovLean.RiemannianEnergyCompactCompatiblePoisson

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCompactCarrierCompatible.of_compact_isCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompactCarrierCompatible.of_compact_isCarrier

/-- info: 'SteklovLean.RiemannianCompactCarrierCompatible.of_compact_isCarrier_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompactCarrierCompatible.of_compact_isCarrier_readings

/-- info: 'SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_compatible

/-- info: 'SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_compatible_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_compatible_of_pairing

/-- info: 'SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_energy_solution_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_energy_solution_family

/-- info: 'SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_uniform_energy_solution_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactCompatiblePoisson.exists_uniform_energy_solution_families

/-- info: 'SteklovLean.RiemannianEnergyCompactCompatiblePoisson.energy_family_l2_bound_of_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianEnergyCompactCompatiblePoisson.energy_family_l2_bound_of_pairing

end AxiomCheck
