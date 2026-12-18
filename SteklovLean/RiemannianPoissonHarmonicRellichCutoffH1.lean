module

public import SteklovLean.BoundaryMeasureCutoffH1Localization
public import SteklovLean.BoundaryMeasureTangentialH1
public import SteklovLean.BoundaryH1WeakGraph
public import SteklovLean.BoundaryPatchCommonWindow
public import SteklovLean.HalfSpaceGreenTraceSupport
public import SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2
public import SteklovLean.RiemannianPoissonHarmonicRellichRemainder

@[expose] public section

/-!
# A bounded circle H¹ realization of one full Rellich cutoff

The physical L² localization of a retained Rellich packet has the same
literal reading as the arbitrary-cutoff H¹ range theorem.  A common compact
parameter window lets us combine the two constructions.  Thus every packet
cutoff is represented by one bounded operator from the physical boundary H¹
space to circle H¹, while its synthesized value is exactly the independently
constructed L² localization.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryParameter
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open RiemannianPoissonHarmonicRellichPatch HalfSpaceW22Extension
  HalfSpaceW22SeamClosure
open BoundaryLinePeriodization BoundaryRealL2
open FiniteCircleSobolevSynthesis
open BoundaryCircle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

theorem one_nonneg : (0 : ℝ) ≤ 1 := by norm_num

/-- The complete cutoff of one retained Rellich packet is a bounded physical
boundary H¹-to-circle-H¹ operator.  The returned L² operator retains its
literal physical reading, and synthesis of the H¹ output is exactly that L²
output. -/
theorem exists_packet_cutoff_h1_operator
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p) :
    ∃ (targetScale : ℝ)
      (L : BoundaryL2 e C metric hb →L[ℝ] CircleL2) (B : ℝ)
      (T : A.Space one_nonneg →L[ℝ]
        ConjugateSymmetricFiniteHs Unit 1),
      0 < targetScale ∧ 0 ≤ B ∧
      (∀ t, boundaryPoint t ∈ tsupport Ld.localization.a →
        |t| < targetScale * Real.pi / 2) ∧
      (∀ v, ‖L v‖ ≤ B * ‖v‖) ∧
      (∀ (v : BoundaryL2 e C metric hb) (q : M → ℝ),
        (v : M → ℝ) =ᵐ[boundaryMeasure e C metric hb] q →
        (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
            q (physicalPoint e Ld.base.P.modelPoint
              (C.centres Ld.base.P.chartIndex) (parameter targetScale θ))) ∧
      ∀ u, circleSynthesis one_nonneg (T u) =
        L (A.physical one_nonneg u) := by
  obtain ⟨base, hbase, _hzero, hwindow⟩ :=
    BoundaryPatchCommonWindow.exists_common_window e C
      (fun _ : Fin 1 ↦ Ld.supportTracePatch e) 0
  have htarget : 0 < 3 * base := by positivity
  have hmargin (t : ℝ)
      (ht : t ∈ FullChartBoundaryTransition.boundaryCoordinate
        e (Ld.supportTracePatch e).modelPoint
          (C.centres (Ld.supportTracePatch e).chartIndex) ''
            FullChartGlobalBoundaryMeasure.coreBoundary
              e C (Ld.supportTracePatch e)) :
      |t| < (3 * base) * Real.pi / 2 := by
    have h := hwindow 0 ht
    have hab : |t| ≤ base * Real.pi := by
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    nlinarith [mul_pos hbase Real.pi_pos]
  obtain ⟨L, B, hB, hbound, hread⟩ :=
    RiemannianPoissonHarmonicRellichCutoffL2.exists_packet_value_circleLocalization
      e metric C hb Ld htarget
  have hread' (v : BoundaryL2 e C metric hb) :
      (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ Ld.localization.a (boundaryPoint (parameter (3 * base) θ)) *
          (v : M → ℝ) (physicalPoint e (Ld.supportTracePatch e).modelPoint
            (C.centres (Ld.supportTracePatch e).chartIndex)
              (parameter (3 * base) θ)) := by
    simpa only [LocalizedData.supportTracePatch, Patch.modelPoint] using
      hread v (v : M → ℝ) Filter.EventuallyEq.rfl
  obtain ⟨T, hT⟩ :=
    BoundaryMeasureCutoffH1Localization.exists_cutoff_h1_operator
      (targetScale := 3 * base) A R (Ld.supportTracePatch e)
        (fun t : ℝ ↦ Ld.localization.a (boundaryPoint t))
        htarget hmargin (Ld.contDiff_cutoffLine e)
        (Ld.compact_cutoffLine e)
        (Ld.cutoffLine_support_subset_supportTraceCore e) L hread'
  have hcarrier (t : ℝ) (ht : boundaryPoint t ∈ tsupport Ld.localization.a) :
      |t| < (3 * base) * Real.pi / 2 :=
    hmargin t (Ld.boundaryCarrier_subset_supportTraceCore e ht)
  exact ⟨3 * base, L, B, T, htarget, hB, hcarrier, hbound, hread, hT⟩

/-- Once the packet value trace is identified with the same physical cutoff
as the bounded circle operator, weak derivative uniqueness identifies its
global tangential first-trace energy with the circle H¹ derivative energy. -/
theorem packet_firstTrace_energy_eq_circleDerivative
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    {targetScale : ℝ} (htarget : 0 < targetScale)
    (hcarrier : ∀ t, boundaryPoint t ∈ tsupport Ld.localization.a →
      |t| < targetScale * Real.pi / 2)
    (L : BoundaryL2 e C metric hb →L[ℝ] CircleL2)
    (hL : ∀ (v : BoundaryL2 e C metric hb) (q : M → ℝ),
      (v : M → ℝ) =ᵐ[boundaryMeasure e C metric hb] q →
      (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
          q (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) (parameter targetScale θ)))
    (T : A.Space one_nonneg →L[ℝ]
      ConjugateSymmetricFiniteHs Unit 1)
    (hT : ∀ u, circleSynthesis one_nonneg (T u) =
      L (A.physical one_nonneg u))
    (u : A.Space one_nonneg)
    (hpacket : Ld.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ Ld.localization.a (boundaryPoint t) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) t)) :
    (∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) =
      (2 * Real.pi / targetScale) *
        ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2 := by
  have hcircle :
      (circleSynthesis one_nonneg (T u) :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
          (A.physical one_nonneg u : M → ℝ)
            (physicalPoint e Ld.base.P.modelPoint
              (C.centres Ld.base.P.chartIndex) (parameter targetScale θ)) := by
    rw [hT u]
    exact hL _ _ Filter.EventuallyEq.rfl
  have hline :=
    QuasiMeasurePreserving.ae_eq_comp
      (BoundaryInverseParameter.angleParameter_quasiMeasurePreserving
        htarget Ioo_subset_Icc_self) hcircle
  have hvalue :
      (fun t ↦ circleSynthesis one_nonneg (T u)
        (BoundaryInverseParameter.angleParameter targetScale t)) =ᵐ[
          volume.restrict (Ioo (-targetScale * Real.pi)
            (targetScale * Real.pi))]
        Ld.localization.packet.valueTrace := by
    filter_upwards [hline, ae_restrict_of_ae hpacket,
      ae_restrict_mem measurableSet_Ioo] with t ht hp htI
    dsimp only [Function.comp_apply] at ht
    rw [SteklovLean.BoundaryInverseParameter.parameter_angleParameter htarget
      (Ioo_subset_Ioc_self htI)] at ht
    exact ht.trans hp.symm
  have hcircleWeak := BoundaryH1WeakGraph.derivative_weakLine (T u) htarget
  have hpacketWeak :=
    (RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine
      e Ld).restrict
        (V := Ioo (-targetScale * Real.pi) (targetScale * Real.pi))
        (subset_univ _)
  have hderiv :
      Ld.localization.packet.firstTrace 1 =ᵐ[
        volume.restrict (Ioo (-targetScale * Real.pi)
          (targetScale * Real.pi))]
        fun t ↦ targetScale⁻¹ *
          BoundaryH1WeakGraph.derivative (T u)
            (BoundaryInverseParameter.angleParameter targetScale t) := by
    have H := hcircleWeak.congr_ae_on
      ((ae_restrict_iff' measurableSet_Ioo).mp hvalue) (.of_forall fun _ _ ↦ rfl)
    exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (hpacketWeak.unique_on isOpen_Ioo H)
  have hzero : ∀ᵐ t ∂volume,
      t ∉ Ioo (-targetScale * Real.pi) (targetScale * Real.pi) →
        Ld.localization.packet.firstTrace 1 t = 0 := by
    have hz := HalfSpaceGreenTraceSupport.firstTrace_zero_off_closed
      Ld.localization.packet (isClosed_tsupport Ld.localization.a)
        Ld.localization.first_support Ld.localization.second_support 1
    filter_upwards [hz] with t ht htI
    apply ht
    intro hts
    have hm := abs_lt.mp (hcarrier t hts)
    have hpi := mul_pos htarget Real.pi_pos
    apply htI
    constructor <;> linarith [hm.1, hm.2]
  calc
    _ = ∫ t in Ioo (-targetScale * Real.pi) (targetScale * Real.pi),
        Ld.localization.packet.firstTrace 1 t ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hzero] with t ht htI
      rw [ht htI, zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ t in Ioo (-targetScale * Real.pi) (targetScale * Real.pi),
        (targetScale⁻¹ * BoundaryH1WeakGraph.derivative (T u)
          (BoundaryInverseParameter.angleParameter targetScale t)) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hderiv] with t ht
      rw [ht]
    _ = _ := BoundaryMeasureTangentialH1.integral_inverseScaleDerivative_sq
      htarget (BoundaryH1WeakGraph.derivative (T u))

/-- The same support and parameter window identify the packet value-trace
energy with the synthesized circle L² energy, including the exact normalized
Haar factor. -/
theorem packet_valueTrace_energy_eq_circleValue
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (_R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    {targetScale : ℝ} (htarget : 0 < targetScale)
    (hcarrier : ∀ t, boundaryPoint t ∈ tsupport Ld.localization.a →
      |t| < targetScale * Real.pi / 2)
    (L : BoundaryL2 e C metric hb →L[ℝ] CircleL2)
    (hL : ∀ (v : BoundaryL2 e C metric hb) (q : M → ℝ),
      (v : M → ℝ) =ᵐ[boundaryMeasure e C metric hb] q →
      (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
          q (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) (parameter targetScale θ)))
    (T : A.Space one_nonneg →L[ℝ] ConjugateSymmetricFiniteHs Unit 1)
    (hT : ∀ u, circleSynthesis one_nonneg (T u) =
      L (A.physical one_nonneg u))
    (u : A.Space one_nonneg)
    (hpacket : Ld.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ Ld.localization.a (boundaryPoint t) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) t)) :
    (∫ t, Ld.localization.packet.valueTrace t ^ 2) =
      (2 * Real.pi * targetScale) * ‖circleSynthesis one_nonneg (T u)‖ ^ 2 := by
  let V : CircleL2 := circleSynthesis one_nonneg (T u)
  have hcircle : (V : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) (parameter targetScale θ)) := by
    dsimp only [V]
    rw [hT u]
    exact hL _ _ Filter.EventuallyEq.rfl
  have hline :=
    QuasiMeasurePreserving.ae_eq_comp
      (BoundaryInverseParameter.angleParameter_quasiMeasurePreserving
        htarget Ioo_subset_Icc_self) hcircle
  have hvalue :
      (fun t ↦ V (BoundaryInverseParameter.angleParameter targetScale t)) =ᵐ[
        volume.restrict (Ioo (-targetScale * Real.pi) (targetScale * Real.pi))]
          Ld.localization.packet.valueTrace := by
    filter_upwards [hline, ae_restrict_of_ae hpacket,
      ae_restrict_mem measurableSet_Ioo] with t ht hp htI
    dsimp only [Function.comp_apply] at ht
    rw [SteklovLean.BoundaryInverseParameter.parameter_angleParameter htarget
      (Ioo_subset_Ioc_self htI)] at ht
    exact ht.trans hp.symm
  have hzero : ∀ᵐ t ∂volume,
      t ∉ Ioo (-targetScale * Real.pi) (targetScale * Real.pi) →
        Ld.localization.packet.valueTrace t = 0 := by
    filter_upwards [hpacket] with t ht htI
    rw [ht]
    have hnot : boundaryPoint t ∉ tsupport Ld.localization.a := by
      intro hs
      have hm := abs_lt.mp (hcarrier t hs)
      have hpi := mul_pos htarget Real.pi_pos
      apply htI
      constructor <;> linarith [hm.1, hm.2]
    have ha : Ld.localization.a (boundaryPoint t) = 0 :=
      notMem_support.mp (fun hs ↦ hnot (subset_tsupport _ hs))
    rw [ha, zero_mul]
  have hV : (∫ θ, (V θ) ^ 2 ∂CircleMeasure) = ‖V‖ ^ 2 := by
    rw [← MS.eLpNorm_toReal_sq (Lp.memLp V), Lp.norm_def]
  calc
    _ = ∫ t in Ioo (-targetScale * Real.pi) (targetScale * Real.pi),
        Ld.localization.packet.valueTrace t ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hzero] with t ht htI
      rw [ht htI, zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ t in Ioo (-targetScale * Real.pi) (targetScale * Real.pi),
        V (BoundaryInverseParameter.angleParameter targetScale t) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hvalue] with t ht
      rw [ht]
    _ = (2 * Real.pi * targetScale) *
        ∫ θ, V θ ^ 2 ∂CircleMeasure := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact BoundaryWeakParameter.integral_angleParameter_window htarget
        (fun θ ↦ V θ ^ 2) ((Lp.stronglyMeasurable V).measurable.pow_const 2)
    _ = _ := by rw [hV]

/-- Fixing the geometric patch and final cutoff fixes one tangential trace
constant for every later compatible Rellich packet.  A witness packet, when
one exists, constructs the common closed-graph operator; its literal reading
depends only on the prescribed patch and cutoff. -/
theorem exists_fixed_packet_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2}
    (P₀ : Patch (I e) C) (a : CoordinatePlane → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {S : Set M} {f : M → ℝ}
        {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} {p : M}
        (Ld : LocalizedData e C hE S f G p),
        Ld.base.P = P₀ → Ld.localization.a = a →
        ∀ (u : A.Space one_nonneg),
          Ld.localization.packet.valueTrace =ᵐ[volume]
            (fun t ↦ Ld.localization.a (boundaryPoint t) *
              (A.physical one_nonneg u : M → ℝ)
                (physicalPoint e Ld.base.P.modelPoint
                  (C.centres Ld.base.P.chartIndex) t)) →
          (∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) ≤
            K * ‖u‖ ^ 2 := by
  classical
  by_cases hex : ∃ (S : Set M) (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) (p : M)
      (Ld : LocalizedData e C hE S f G p),
      Ld.base.P = P₀ ∧ Ld.localization.a = a
  · obtain ⟨S₀, f₀, G₀, p₀, L₀, hL₀P, hL₀a⟩ := hex
    obtain ⟨targetScale, L, _B, T, htarget, _hB, hcarrier, _hLbound,
        hL, hT⟩ :=
      exists_packet_cutoff_h1_operator e metric C hb P Q R A L₀
    letI hnorm : NormedSpace ℝ (A.Space one_nonneg) := inferInstance
    letI : SeminormedAddCommGroup
        (A.Space one_nonneg →L[ℝ] ConjugateSymmetricFiniteHs Unit 1) :=
      @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (A.Space one_nonneg)
        (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
        inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ) inferInstance
    let K := (2 * Real.pi / targetScale) * ‖T‖ ^ 2
    have hfactor : 0 ≤ 2 * Real.pi / targetScale :=
      div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) htarget.le
    have hK : 0 ≤ K := mul_nonneg hfactor (sq_nonneg ‖T‖)
    refine ⟨K, hK, ?_⟩
    intro S f G p Ld hLdP hLda u hpacket
    have hcarrier' : ∀ t, boundaryPoint t ∈ tsupport Ld.localization.a →
        |t| < targetScale * Real.pi / 2 := by
      simpa only [hLda, hL₀a] using hcarrier
    have hL' : ∀ (v : BoundaryL2 e C metric hb) (q : M → ℝ),
        (v : M → ℝ) =ᵐ[boundaryMeasure e C metric hb] q →
        (L v : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
          fun θ ↦ Ld.localization.a (boundaryPoint (parameter targetScale θ)) *
            q (physicalPoint e Ld.base.P.modelPoint
              (C.centres Ld.base.P.chartIndex) (parameter targetScale θ)) := by
      simpa only [hLda, hL₀a, hLdP, hL₀P] using hL
    rw [packet_firstTrace_energy_eq_circleDerivative e metric C hb P Q R A Ld
      htarget hcarrier' L hL' T hT u hpacket]
    have hderiv : ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2 ≤
        ‖T u‖ ^ 2 := by
      rw [BoundaryH1WeakGraph.norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hle : ‖T u‖ ≤ ‖T‖ * ‖u‖ :=
      @ContinuousLinearMap.le_opNorm ℝ ℝ (A.Space one_nonneg)
        (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
        inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ)
        inferInstance T u
    have hTu : ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
      have hsquare : ‖T u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 :=
        (sq_le_sq₀ (a := ‖T u‖) (b := ‖T‖ * ‖u‖)
          (norm_nonneg (T u))
          (mul_nonneg (norm_nonneg T) (norm_nonneg u))).2 hle
      simpa only [mul_pow] using hsquare
    calc
      (2 * Real.pi / targetScale) *
          ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2
          ≤ (2 * Real.pi / targetScale) * ‖T u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hderiv hfactor
      _ ≤ (2 * Real.pi / targetScale) * (‖T‖ ^ 2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hTu hfactor
      _ = K * ‖u‖ ^ 2 := by ring
  · refine ⟨0, le_rfl, ?_⟩
    intro S f G p Ld hLdP hLda
    exact (hex ⟨S, f, G, p, Ld, hLdP, hLda⟩).elim

/-- All tangential trace constants for a fixed finite patch/cutoff family
are selected simultaneously before any harmonic datum. -/
theorem exists_fixed_family_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2}
    {s : ℕ} (P₀ : Fin s → Patch (I e) C)
    (a : Fin s → CoordinatePlane → ℝ) :
    ∃ K : Fin s → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ i {S : Set M} {f : M → ℝ}
        {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} {p : M}
        (Ld : LocalizedData e C hE S f G p),
        Ld.base.P = P₀ i → Ld.localization.a = a i →
        ∀ (u : A.Space one_nonneg),
          Ld.localization.packet.valueTrace =ᵐ[volume]
            (fun t ↦ Ld.localization.a (boundaryPoint t) *
              (A.physical one_nonneg u : M → ℝ)
                (physicalPoint e Ld.base.P.modelPoint
                  (C.centres Ld.base.P.chartIndex) t)) →
          (∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) ≤
            K i * ‖u‖ ^ 2 := by
  choose K hK hbound using fun i ↦
    exists_fixed_packet_firstTrace_energy_bound
      e metric C hb P Q R A (P₀ i) (a i)
  exact ⟨K, hK, hbound⟩

/-- Each retained packet has a uniform tangential trace bound with respect
to the physical boundary H¹ norm.  The constant is selected from the actual
closed-graph operator and is independent of the input field. -/
theorem exists_packet_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    (u : A.Space one_nonneg)
    (hpacket : Ld.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ Ld.localization.a (boundaryPoint t) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) t)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) ≤ K * ‖u‖ ^ 2 := by
  obtain ⟨targetScale, L, _B, T, htarget, _hB, hcarrier, _hLbound,
      hL, hT⟩ := exists_packet_cutoff_h1_operator e metric C hb P Q R A Ld
  letI hnorm : NormedSpace ℝ (A.Space one_nonneg) := inferInstance
  letI : SeminormedAddCommGroup
      (A.Space one_nonneg →L[ℝ] ConjugateSymmetricFiniteHs Unit 1) :=
    @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (A.Space one_nonneg)
      (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
      inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ) inferInstance
  let K := (2 * Real.pi / targetScale) * ‖T‖ ^ 2
  have hfactor : 0 ≤ 2 * Real.pi / targetScale :=
    div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) htarget.le
  have hK : 0 ≤ K := mul_nonneg hfactor (sq_nonneg ‖T‖)
  refine ⟨K, hK, ?_⟩
  rw [packet_firstTrace_energy_eq_circleDerivative e metric C hb P Q R A Ld
    htarget hcarrier L hL T hT u hpacket]
  have hderiv : ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
    rw [BoundaryH1WeakGraph.norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hle : ‖T u‖ ≤ ‖T‖ * ‖u‖ :=
    @ContinuousLinearMap.le_opNorm ℝ ℝ (A.Space one_nonneg)
      (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
      inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ)
      inferInstance T u
  have hTu : ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
    have hsquare : ‖T u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (a := ‖T u‖) (b := ‖T‖ * ‖u‖)
        (norm_nonneg (T u)) (mul_nonneg (norm_nonneg T) (norm_nonneg u))).2 hle
    simpa only [mul_pow] using hsquare
  calc
    (2 * Real.pi / targetScale) *
        ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2
        ≤ (2 * Real.pi / targetScale) * ‖T u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hderiv hfactor
    _ ≤ (2 * Real.pi / targetScale) * (‖T‖ ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hTu hfactor
    _ = K * ‖u‖ ^ 2 := by ring

/-- The packet value trace is likewise bounded by the physical boundary H¹
norm, using the independently constructed physical L² localizer. -/
theorem exists_packet_valueTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    (u : A.Space one_nonneg)
    (hpacket : Ld.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ Ld.localization.a (boundaryPoint t) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) t)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∫ t, Ld.localization.packet.valueTrace t ^ 2) ≤ K * ‖u‖ ^ 2 := by
  obtain ⟨targetScale, L, B, T, htarget, hB, hcarrier, hLbound,
      hL, hT⟩ := exists_packet_cutoff_h1_operator e metric C hb P Q R A Ld
  let K := (2 * Real.pi * targetScale) * B ^ 2
  have hfactor : 0 ≤ 2 * Real.pi * targetScale := by positivity
  have hK : 0 ≤ K := mul_nonneg hfactor (sq_nonneg B)
  refine ⟨K, hK, ?_⟩
  rw [packet_valueTrace_energy_eq_circleValue e metric C hb P Q R A Ld
    htarget hcarrier L hL T hT u hpacket]
  have hcircle : ‖circleSynthesis one_nonneg (T u)‖ ≤ B * ‖u‖ := by
    calc
      _ = ‖L (A.physical one_nonneg u)‖ := congrArg norm (hT u)
      _ ≤ B * ‖A.physical one_nonneg u‖ := hLbound _
      _ ≤ B * ‖u‖ :=
        mul_le_mul_of_nonneg_left (A.norm_physical_le one_nonneg u) hB
  have hsquare : ‖circleSynthesis one_nonneg (T u)‖ ^ 2 ≤
      B ^ 2 * ‖u‖ ^ 2 := by
    have H : ‖circleSynthesis one_nonneg (T u)‖ ^ 2 ≤ (B * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (a := ‖circleSynthesis one_nonneg (T u)‖)
        (b := B * ‖u‖) (norm_nonneg _)
          (mul_nonneg hB (norm_nonneg u))).2 hcircle
    simpa only [mul_pow] using H
  calc
    (2 * Real.pi * targetScale) * ‖circleSynthesis one_nonneg (T u)‖ ^ 2
        ≤ (2 * Real.pi * targetScale) * (B ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsquare hfactor
    _ = K * ‖u‖ ^ 2 := by ring

/-- Both line energies required by the physical H¹ assembly are controlled
simultaneously for one packet. -/
theorem exists_packet_value_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p)
    (u : A.Space one_nonneg)
    (hpacket : Ld.localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ Ld.localization.a (boundaryPoint t) *
        (A.physical one_nonneg u : M → ℝ)
          (physicalPoint e Ld.base.P.modelPoint
            (C.centres Ld.base.P.chartIndex) t)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ((∫ t, Ld.localization.packet.valueTrace t ^ 2) +
        ∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) ≤ K * ‖u‖ ^ 2 := by
  obtain ⟨Kv, hKv, hv⟩ := exists_packet_valueTrace_energy_bound
    e metric C hb P Q R A Ld u hpacket
  obtain ⟨Kd, hKd, hd⟩ := exists_packet_firstTrace_energy_bound
    e metric C hb P Q R A Ld u hpacket
  refine ⟨Kv + Kd, add_nonneg hKv hKd, ?_⟩
  calc
    _ ≤ Kv * ‖u‖ ^ 2 + Kd * ‖u‖ ^ 2 := add_le_add hv hd
    _ = (Kv + Kd) * ‖u‖ ^ 2 := by ring

/-- Uniform form of the two-energy estimate: the constant is chosen from
the geometric L² and H¹ operators before the boundary field. -/
theorem exists_uniform_packet_value_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M} (Ld : LocalizedData e C hE S f G p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : A.Space one_nonneg),
      Ld.localization.packet.valueTrace =ᵐ[volume]
        (fun t ↦ Ld.localization.a (boundaryPoint t) *
          (A.physical one_nonneg u : M → ℝ)
            (physicalPoint e Ld.base.P.modelPoint
              (C.centres Ld.base.P.chartIndex) t)) →
      ((∫ t, Ld.localization.packet.valueTrace t ^ 2) +
        ∫ t, Ld.localization.packet.firstTrace 1 t ^ 2) ≤ K * ‖u‖ ^ 2 := by
  obtain ⟨targetScale, L, B, T, htarget, hB, hcarrier, hLbound,
      hL, hT⟩ := exists_packet_cutoff_h1_operator e metric C hb P Q R A Ld
  let Kv := (2 * Real.pi * targetScale) * B ^ 2
  letI hnorm : NormedSpace ℝ (A.Space one_nonneg) := inferInstance
  letI : SeminormedAddCommGroup
      (A.Space one_nonneg →L[ℝ] ConjugateSymmetricFiniteHs Unit 1) :=
    @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ (A.Space one_nonneg)
      (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
      inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ) inferInstance
  let Kd := (2 * Real.pi / targetScale) * ‖T‖ ^ 2
  let K := Kv + Kd
  have hvfactor : 0 ≤ 2 * Real.pi * targetScale := by positivity
  have hdfactor : 0 ≤ 2 * Real.pi / targetScale :=
    div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) htarget.le
  have hKv : 0 ≤ Kv := mul_nonneg hvfactor (sq_nonneg B)
  have hKd : 0 ≤ Kd := mul_nonneg hdfactor (sq_nonneg ‖T‖)
  refine ⟨K, add_nonneg hKv hKd, ?_⟩
  intro u hpacket
  rw [packet_valueTrace_energy_eq_circleValue e metric C hb P Q R A Ld
      htarget hcarrier L hL T hT u hpacket,
    packet_firstTrace_energy_eq_circleDerivative e metric C hb P Q R A Ld
      htarget hcarrier L hL T hT u hpacket]
  have hcircle : ‖circleSynthesis one_nonneg (T u)‖ ≤ B * ‖u‖ := by
    calc
      _ = ‖L (A.physical one_nonneg u)‖ := congrArg norm (hT u)
      _ ≤ B * ‖A.physical one_nonneg u‖ := hLbound _
      _ ≤ B * ‖u‖ :=
        mul_le_mul_of_nonneg_left (A.norm_physical_le one_nonneg u) hB
  have hcircleSq : ‖circleSynthesis one_nonneg (T u)‖ ^ 2 ≤
      B ^ 2 * ‖u‖ ^ 2 := by
    have H : ‖circleSynthesis one_nonneg (T u)‖ ^ 2 ≤ (B * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (a := ‖circleSynthesis one_nonneg (T u)‖)
        (b := B * ‖u‖) (norm_nonneg _)
          (mul_nonneg hB (norm_nonneg u))).2 hcircle
    simpa only [mul_pow] using H
  have hderiv : ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
    rw [BoundaryH1WeakGraph.norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hle : ‖T u‖ ≤ ‖T‖ * ‖u‖ :=
    @ContinuousLinearMap.le_opNorm ℝ ℝ (A.Space one_nonneg)
      (ConjugateSymmetricFiniteHs Unit 1) inferInstance inferInstance
      inferInstance inferInstance hnorm inferInstance (RingHom.id ℝ)
      inferInstance T u
  have hTu : ‖T u‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 := by
    have H : ‖T u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (a := ‖T u‖) (b := ‖T‖ * ‖u‖)
        (norm_nonneg (T u)) (mul_nonneg (norm_nonneg T) (norm_nonneg u))).2 hle
    simpa only [mul_pow] using H
  calc
    (2 * Real.pi * targetScale) * ‖circleSynthesis one_nonneg (T u)‖ ^ 2 +
        (2 * Real.pi / targetScale) *
          ‖BoundaryH1WeakGraph.derivative (T u)‖ ^ 2
        ≤ (2 * Real.pi * targetScale) * (B ^ 2 * ‖u‖ ^ 2) +
          (2 * Real.pi / targetScale) * (‖T‖ ^ 2 * ‖u‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hcircleSq hvfactor)
        (mul_le_mul_of_nonneg_left (hderiv.trans hTu) hdfactor)
    _ = K * ‖u‖ ^ 2 := by ring

end SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_fixed_packet_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_fixed_packet_firstTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_fixed_family_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_fixed_family_firstTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_cutoff_h1_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_cutoff_h1_operator

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.packet_firstTrace_energy_eq_circleDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.packet_firstTrace_energy_eq_circleDerivative

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.packet_valueTrace_energy_eq_circleValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.packet_valueTrace_energy_eq_circleValue

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_firstTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_valueTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_valueTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_value_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_value_firstTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_uniform_packet_value_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1.exists_uniform_packet_value_firstTrace_energy_bound
