module

public import SteklovLean.RiemannianCompatibleLocalWeakH4
public import SteklovLean.WeakFourthOrderCutoff
public import SteklovLean.EuclideanWeakHarmonic

@[expose] public section

/-!
# Local C2 representatives of compatible Riemannian Poisson solutions

The intrinsic fourth-order bootstrap is localized once more, transported
from pair coordinates to a Euclidean plane with its true Haar factor, and
converted into a genuine `C²` representative.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCompatibleLocalC2

open BoundaryInteriorAtlas GenuineWeakW22 InvariantWeakW22 WeakDeriv

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho)
  (hpos : ∀ p, 0 < rho p) (n : ℕ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

local notation "L" => BasisPairJacobian.toPair b
local notation "w" => Basis.finTwoProd ℝ
local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "o" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Every interior chart point of a compatible weak solution with smooth
physical load has a Euclidean coordinate neighborhood on which its literal
scalar reading agrees almost everywhere with a genuine `C²` function. -/
theorem exists_on_chart
    (x : E) (hx : x ∈ ClosableManifold.chartU I (C.centres n))
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
    (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
        (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b)) :
    ∃ (rad : ℝ) (K₀ : Set E) (θ : E → ℝ)
      (hK₀ : IsCompact K₀)
      (hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target)
      (_hK₀U : K₀ ⊆ ClosableManifold.chartU I (C.centres n))
      (hθ : ContDiff ℝ ∞ θ),
      0 < rad ∧ HasCompactSupport θ ∧ tsupport θ ⊆ interior K₀ ∧
      let y₀ : P := EuclideanWeakHarmonic.fromPair (L x)
      let f : ℝ × ℝ → ℝ := fun y ↦
        RiemannianFullChartPairWeakJet.value
          I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
            (u : X I μ b C rho δ hE) y
      let fPhysical : ℝ × ℝ → ℝ := fun y ↦
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm ((L).symm y))
      ∃ U : Set P, IsOpen U ∧ y₀ ∈ U ∧
        ∃ r : P → ℝ, ContDiff ℝ 2 r ∧
          (f ∘ EuclideanWeakHarmonic.fromPair.symm) =ᵐ[volume.restrict U] r ∧
          (fPhysical ∘ EuclideanWeakHarmonic.fromPair.symm) =ᵐ[volume.restrict U] r ∧
          (∀ y ∈ U, EuclideanWeakHarmonic.fromPair.symm y ∈
            L '' ClosableManifold.chartU I (C.centres n)) ∧
          (∀ y ∈ U, (L).symm (EuclideanWeakHarmonic.fromPair.symm y) ∈ K₀) ∧
          (∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm
            (EuclideanWeakHarmonic.fromPair.symm y))] fun _ ↦ 1) := by
  obtain ⟨R, r₄, K₀, θ, J, hK₀, hK₀T, hK₀U, hθ, hR, hr₄, hθc, hθs,
    h4RK₀, hθR, hthird, hfourth⟩ :=
    RiemannianCompatibleLocalWeakH4.exists_on_chart
      I μ b C rho δ hE hrho hpos n x hx u load hload Hweak
  let rad : ℝ := min R r₄
  have hrad : 0 < rad := lt_min hR hr₄
  refine ⟨rad, K₀, θ, hK₀, hK₀T, hK₀U, hθ, hrad, hθc, hθs, ?_⟩
  dsimp only
  let f : ℝ × ℝ → ℝ := fun y ↦
    RiemannianFullChartPairWeakJet.value
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
        (u : X I μ b C rho δ hE) y
  let fPhysical : ℝ × ℝ → ℝ := fun y ↦
    (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm ((L).symm y))
  let G : Fin 2 → ℝ × ℝ → ℝ := fun i y ↦
    RiemannianFullChartPairWeakJet.first
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i
        (u : X I μ b C rho δ hE) y
  let H₂ : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i k y ↦
    RiemannianFullChartPairWeakJet.second
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ i k
        (u : X I μ b C rho δ hE) y
  choose δ₄ B₄ hδ₄ hB₄ Q₀ hQ₀ using hfourth
  let Q : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ × ℝ → ℝ :=
    fun i k l q ↦ Q₀ k l i q
  let V : Set (ℝ × ℝ) := L '' Metric.closedBall x rad
  let O : Set P := EuclideanWeakHarmonic.fromPair '' (L '' Metric.ball x rad)
  let y₀ : P := EuclideanWeakHarmonic.fromPair (L x)
  have hO : IsOpen O :=
    EuclideanWeakHarmonic.fromPair.toHomeomorph.isOpenMap _
      ((BasisPairJacobian.toPair b).toHomeomorph.isOpenMap _ Metric.isOpen_ball)
  have hyO : y₀ ∈ O := by
    refine ⟨L x, ⟨x, Metric.mem_ball_self hrad, rfl⟩, rfl⟩
  obtain ⟨ψ, hψ, hψc, hψO, hψone, _⟩ :=
    SteklovLean.exists_contDiff_cutoff_one_on_compact_subset_open
      (isCompact_singleton (x := y₀)) hO (singleton_subset_iff.mpr hyO)
  have hOV : O ⊆ EuclideanWeakHarmonic.fromPair '' V := by
    apply image_mono
    apply image_mono
    exact Metric.ball_subset_closedBall
  have hVR : V ⊆ L '' Metric.closedBall x R := by
    apply image_mono
    exact Metric.closedBall_subset_closedBall (min_le_left R r₄)
  have hVr₄ : V ⊆ L '' Metric.closedBall x r₄ := by
    apply image_mono
    exact Metric.closedBall_subset_closedBall (min_le_right R r₄)
  have hV4R : V ⊆ L '' Metric.closedBall x (4 * R) := by
    apply image_mono
    apply Metric.closedBall_subset_closedBall
    dsimp only [rad]
    have hle := min_le_left R r₄
    linarith
  have hVK : ∀ y ∈ V, (L).symm y ∈ K₀ := by
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hV4R hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h4RK₀ hz
  have hθone : ∀ y ∈ V, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hV4R hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hθR z hz
  have hf := RiemannianFullChartPairWeakJet.value_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE)
  have hG (i : Fin 2) := RiemannianFullChartPairWeakJet.first_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE) i
  have hH (i k : Fin 2) := RiemannianFullChartPairWeakJet.second_memLp
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ
      (u : X I μ b C rho δ hE) i k
  have hfirst (i : Fin 2) :=
    RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_first
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ hθs
        (u : X I μ b C rho δ hE) i
  have hsecond (i k : Fin 2) :=
    RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_second
      I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ hθs
        (u : X I μ b C rho δ hE) i k
  have hJ (i k l : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume (H₂ i k) (J i k l) (w l) V := by
    exact (hthird i k l).2.restrict hVR
  have hQ (i k l q : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume (J i k l) (Q i k l q) (w q) V := by
    exact (hQ₀ k l i q).2.2.restrict hVr₄
  have haxis (i : Fin 2) : EuclideanWeakHarmonic.fromPair (w i) = o i := by
    rw [show w i = if i = 0 then (1, 0) else (0, 1) by
      fin_cases i <;> simp [Basis.finTwoProd_zero, Basis.finTwoProd_one]]
    exact EuclideanWeakHarmonic.fromPair_axis i
  obtain ⟨r, hr, her⟩ :=
    WeakFourthOrderCutoff.exists_contDiff_two_ae_of_local_weak_jet_linear
      (S := ℝ × ℝ) (F := P)
      EuclideanWeakHarmonic.fromPair o w haxis ψ hψ hψc
        (hψO.trans hOV) G H₂ J Q hf hG hH hfirst hsecond hJ hQ
  have hvalue := RiemannianFullChartPairWeakJet.value_ae_eq_on_plateau
    I μ b C rho δ hE hrho hpos n hK₀ hK₀T θ hθ hVK hθone u
  have hqmp : Measure.QuasiMeasurePreserving
      EuclideanWeakHarmonic.fromPair.symm
      (volume : Measure P) (volume : Measure (ℝ × ℝ)) := by
    refine ⟨EuclideanWeakHarmonic.fromPair.symm.continuous.measurable, ?_⟩
    have hm := AffineHaarWeakTransport.map_affine
      (volume : Measure P) (volume : Measure (ℝ × ℝ))
        EuclideanWeakHarmonic.fromPair.symm 0
    have haff : AffineHaarWeakTransport.affine
        EuclideanWeakHarmonic.fromPair.symm 0 =
          EuclideanWeakHarmonic.fromPair.symm.toHomeomorph := by
      apply Homeomorph.ext
      intro y
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [haff] at hm
    change Measure.map
      (⇑EuclideanWeakHarmonic.fromPair.symm.toHomeomorph) volume ≪ volume
    rw [hm]
    exact Measure.smul_absolutelyContinuous
  have hvalueP := QuasiMeasurePreserving.ae hqmp hvalue
  have hone : ∀ᶠ y in 𝓝 y₀, ψ y = 1 :=
    eventually_nhdsSet_iff_forall.mp hψone y₀ (mem_singleton y₀)
  obtain ⟨U, hUone, hU, hyU⟩ := mem_nhds_iff.mp hone
  have hUV : ∀ y ∈ U, EuclideanWeakHarmonic.fromPair.symm y ∈ V := by
    intro y hy
    have hψy : ψ y = 1 := hUone hy
    have hys : y ∈ Function.support ψ := by
      simp only [Function.mem_support]
      rw [hψy]
      exact one_ne_zero
    have hyO : y ∈ O := hψO (subset_closure hys)
    obtain ⟨z, hzV, hzy⟩ := hOV hyO
    rw [← hzy]
    simpa only [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨U, hU, hyU, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [her.filter_mono ae_restrict_le,
    ae_restrict_mem hU.measurableSet] with y hy hyU'
    change ψ y * (f ∘ EuclideanWeakHarmonic.fromPair.symm) y = r y at hy
    rwa [hUone hyU', one_mul] at hy
  · filter_upwards [her.filter_mono ae_restrict_le,
      hvalueP.filter_mono ae_restrict_le,
      ae_restrict_mem hU.measurableSet] with y hy hv hyU'
    have hyV := hUV y hyU'
    have hv' := hv hyV
    change ψ y * f (EuclideanWeakHarmonic.fromPair.symm y) = r y at hy
    change f (EuclideanWeakHarmonic.fromPair.symm y) =
      fPhysical (EuclideanWeakHarmonic.fromPair.symm y) at hv'
    rw [hUone hyU', one_mul] at hy
    exact hv'.symm.trans hy
  · intro y hy
    have hyV := hUV y hy
    refine ⟨(L).symm (EuclideanWeakHarmonic.fromPair.symm y),
      hK₀U (hVK _ hyV), ?_⟩
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy
    exact hVK _ (hUV y hy)
  · intro y hy
    exact hθone _ (hUV y hy)

/-- Pair-coordinate form of `exists_on_chart`.  It pulls the Euclidean `C²`
representative back through the fixed linear equivalence, with the actual
Haar null-set transport, so it can be consumed directly by the
pair-coordinate geometric cancellation equation. -/
theorem exists_on_chart_pair
    (x : E) (hx : x ∈ ClosableManifold.chartU I (C.centres n))
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (u : Raw I μ b C rho δ hE) (load : M → ℝ)
    (hload : ContMDiff I 𝓘(ℝ, ℝ) ∞ load)
    (Hweak : ∀ v : DirichletEnergySeminorm.Test I
        (Pointwise.riemannianMeasure I μ b),
      Integrable (fun p ↦ (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p))
        (Pointwise.riemannianMeasure I μ b) ∧
      Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
        (Pointwise.riemannianMeasure I μ b) v p)
        (Pointwise.riemannianMeasure I μ b) ∧
      (∫ p, (InvariantWeakW22T.raw I μ b u.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I μ b) v) p)
          ∂(Pointwise.riemannianMeasure I μ b)) =
        ∫ p, load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I μ b) v p
          ∂(Pointwise.riemannianMeasure I μ b)) :
    ∃ (rad : ℝ) (K₀ : Set E) (θ : E → ℝ)
      (_hK₀ : IsCompact K₀)
      (_hK₀T : K₀ ⊆ (extChartAt I (C.centres n)).target)
      (_hK₀U : K₀ ⊆ ClosableManifold.chartU I (C.centres n))
      (_hθ : ContDiff ℝ ∞ θ),
      0 < rad ∧ HasCompactSupport θ ∧ tsupport θ ⊆ interior K₀ ∧
      let y₀ : ℝ × ℝ := L x
      let fPhysical : ℝ × ℝ → ℝ := fun y ↦
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm ((L).symm y))
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ y₀ ∈ U ∧
        ∃ r : (ℝ × ℝ) → ℝ, ContDiff ℝ 2 r ∧
          fPhysical =ᵐ[volume.restrict U] r ∧
          U ⊆ L '' ClosableManifold.chartU I (C.centres n) ∧
          (∀ y ∈ U, (L).symm y ∈ K₀) ∧
          (∀ y ∈ U, θ =ᶠ[𝓝 ((L).symm y)] fun _ ↦ 1) := by
  obtain ⟨rad, K₀, θ, hK₀, hK₀T, hK₀U, hθ, hrad, hθc, hθs, hlocal⟩ :=
    exists_on_chart I μ b C rho δ hE hrho hpos n x hx u load hload Hweak
  refine ⟨rad, K₀, θ, hK₀, hK₀T, hK₀U, hθ, hrad, hθc, hθs, ?_⟩
  dsimp only at hlocal ⊢
  obtain ⟨U, hU, hyU, r, hr, _hvalue, hphysical,
    hUchart, hUK, hθone⟩ := hlocal
  let V : Set (ℝ × ℝ) := EuclideanWeakHarmonic.fromPair ⁻¹' U
  let rPair : (ℝ × ℝ) → ℝ := r ∘ EuclideanWeakHarmonic.fromPair
  have hV : IsOpen V := hU.preimage EuclideanWeakHarmonic.fromPair.continuous
  have hyV : L x ∈ V := hyU
  have hrPair : ContDiff ℝ 2 rPair :=
    hr.comp EuclideanWeakHarmonic.fromPair.contDiff
  have hqmp : Measure.QuasiMeasurePreserving
      EuclideanWeakHarmonic.fromPair
      (volume : Measure (ℝ × ℝ)) (volume : Measure P) := by
    refine ⟨EuclideanWeakHarmonic.fromPair.continuous.measurable, ?_⟩
    have hm := AffineHaarWeakTransport.map_affine
      (volume : Measure (ℝ × ℝ)) (volume : Measure P)
        EuclideanWeakHarmonic.fromPair 0
    have haff : AffineHaarWeakTransport.affine
        EuclideanWeakHarmonic.fromPair 0 =
          EuclideanWeakHarmonic.fromPair.toHomeomorph := by
      apply Homeomorph.ext
      intro y
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [haff] at hm
    change Measure.map
      (⇑EuclideanWeakHarmonic.fromPair.toHomeomorph) volume ≪ volume
    rw [hm]
    exact Measure.smul_absolutelyContinuous
  have hphysical' : ∀ᵐ y ∂(volume : Measure P), y ∈ U →
      ((fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm ((L).symm z))) ∘
          EuclideanWeakHarmonic.fromPair.symm) y = r y :=
    ae_imp_of_ae_restrict hphysical
  have hpull := QuasiMeasurePreserving.ae hqmp hphysical'
  refine ⟨V, hV, hyV, rPair, hrPair, ?_, ?_, ?_, ?_⟩
  filter_upwards [ae_restrict_of_ae hpull,
    ae_restrict_mem hV.measurableSet] with y hy hyV'
  have heq := hy hyV'
  simpa only [rPair, Function.comp_apply,
    EuclideanWeakHarmonic.fromPair.symm_apply_apply] using heq
  · intro y hy
    simpa only [EuclideanWeakHarmonic.fromPair.symm_apply_apply] using
      hUchart (EuclideanWeakHarmonic.fromPair y) hy
  · intro y hy
    simpa only [EuclideanWeakHarmonic.fromPair.symm_apply_apply] using
      hUK (EuclideanWeakHarmonic.fromPair y) hy
  · intro y hy
    simpa only [EuclideanWeakHarmonic.fromPair.symm_apply_apply] using
      hθone (EuclideanWeakHarmonic.fromPair y) hy

end SteklovLean.RiemannianCompatibleLocalC2

/-- info: 'SteklovLean.RiemannianCompatibleLocalC2.exists_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalC2.exists_on_chart

/-- info: 'SteklovLean.RiemannianCompatibleLocalC2.exists_on_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCompatibleLocalC2.exists_on_chart_pair
