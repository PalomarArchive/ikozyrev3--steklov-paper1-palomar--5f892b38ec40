module

public import SteklovLean.FullChartBoundaryTraceSupport
public import SteklovLean.FullChartBoundaryJetTrace
public import SteklovLean.FullChartConormalMultiplier

@[expose] public section

/-!
# The actual local metric conormal trace on the compatible completion

The genuine geometric first traces and the metric coefficient multipliers
are assembled at a common scale. Green locality removes the auxiliary
coefficient cutoff from the actual L² reading. The result uses the original
compatible geometric completion and a bound chosen before its input.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartConormalTrace

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open FullChartBoundaryBuffer FullChartBoundaryParameter FullChartBoundaryTraceOperator
open FullChartBoundaryTraceSupport FullChartBoundaryJetTrace FullChartConormalMultiplier
open BoundaryLineFourierReading BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryLinePeriodization BoundaryRealL2 ImmersionChartConormal

/-- The zero-order Fourier identity identifies the actual H¹/² synthesis
with the genuine periodized line L² class. -/
theorem synthesis_eq_periodize {scale : ℝ} (hscale : 0 < scale)
    (f : B12 Unit) (v : LineL2)
    (hf : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) f =
      lineFourier hscale v) :
    i12 f () = periodize hscale v := by
  change ((boundaryFourierRealEquiv (κ := Unit)).symm
    (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) f)) () = _
  rw [hf, synthesis_lineFourier]
  rfl

/-- The same identity holds for the actual line representative, almost everywhere. -/
theorem synthesis_coe_ae {scale : ℝ} (hscale : 0 < scale)
    (f : B12 Unit) (v : LineL2)
    (hf : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) f =
      lineFourier hscale v) :
    (i12 f () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ (v : ℝ → ℝ) (parameter scale θ) := by
  rw [synthesis_eq_periodize hscale f v hf]
  exact periodize_coe_ae hscale v Filter.EventuallyEq.rfl

/-- The real L² reading uniquely determines this fractional trace. -/
theorem eq_of_synthesis_ae (f g : B12 Unit)
    (h : (i12 f () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      (i12 g () : AddCircle (2 * Real.pi) → ℝ)) : f = g := by
  have hL : i12 f = i12 g := by
    apply PiLp.ext
    intro u
    cases u
    exact Lp.ext h
  apply conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply (boundaryFourierRealEquiv (κ := Unit)).symm.injective
  exact hL

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

variable (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- The actual local conormal reading, expressed solely through the metric
of the original immersion and the two genuine first boundary traces.
There is no auxiliary coefficient cutoff in this field. -/
def conormalField (scale : ℝ)
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    AddCircle (2 * Real.pi) → ℝ := fun θ ↦
  ∑ i : Fin 2, conormalCoeff F (halfSpaceBasis e) (C.centres n) i
    (physicalPoint e z (C.centres n) (parameter scale θ)) *
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ)
      (parameter scale θ)

/-- On the genuine first trace, a coefficient cutoff equal to one on the
physical boundary buffer can be removed almost everywhere. The zero outside
that buffer is derived from the actual interior jet and Green identities. -/
theorem coefficient_product_ae {scale : ℝ} (hscale : 0 < scale)
    (χ : ℝ → ℝ) (hχ : ∀ t ∈ boundaryParameters e z K, χ t = 1) (i : Fin 2)
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    (f : B12 Unit)
    (hf : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) f =
      lineFourier hscale
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) :
    (fun θ ↦ circleCoeff e z (C.centres n) F χ scale i θ *
      (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ) =ᵐ[AddCircle.haarAddCircle]
      fun θ ↦ conormalCoeff F (halfSpaceBasis e) (C.centres n) i
        (physicalPoint e z (C.centres n) (parameter scale θ)) *
        (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ)
          (parameter scale θ) := by
  have hs := (parameter_quasiMeasurePreserving hscale).ae
    (coordinateFirstTrace_zero_off_buffer e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz i)
  filter_upwards [synthesis_coe_ae hscale f _ hf, hs] with θ hfθ hsθ
  rw [hfθ]
  by_cases hθ : parameter scale θ ∈ boundaryParameters e z K
  · rw [circleCoeff_eq_actual e z (C.centres n) F χ scale i θ (hχ _ hθ)]
  · rw [hsθ hθ, mul_zero, mul_zero]


set_option maxHeartbeats 1600000 in
/-- Compact geometry gives a threshold beyond which every scale supports
the original bounded value, first, and metric conormal traces together.
The conormal reading uses the uncut geometric coefficients. -/
theorem exists_local_conormal_operators_above :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ lower : ℝ, 0 < lower ∧ ∀ (scale : ℝ), lower < scale →
      ∃ (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
      ∃ (T : X →L[ℝ] B32 Unit) (G : Fin 2 → X →L[ℝ] B12 Unit) (N : X →L[ℝ] B12 Unit),
        G 1 = (BoundaryTangentialDerivative.tangentialDerivative scale).comp T ∧
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
          ((i12 (N x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
            conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x) ∧
          ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 + ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨χ, _, _, _, hχone, Rχ, hRχ, _, hM⟩ :=
    exists_geometric_conormal_multipliers e z (C.centres n) F hz
      (isCompact_boundaryParameters e z hK) (boundaryParameters_subset_domain e z (C.centres n) hKT)
  obtain ⟨R, _, hstrip⟩ := exists_common_coordinate_strip e μ C F rho δ hE n hK ψ z
  let lower := (max (R + 1) Rχ + 1) / Real.pi
  have hlower : 0 < lower := div_pos (by linarith [le_max_right (R + 1) Rχ]) Real.pi_pos
  refine ⟨lower, hlower, fun scale habove ↦ ?_⟩
  have hscale : 0 < scale := hlower.trans habove
  have hsize : max (R + 1) Rχ + 1 < scale * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp habove
  have hfit : R + 1 < scale * Real.pi := by linarith [le_max_left (R + 1) Rχ]
  have hfitχ : Rχ < scale * Real.pi := by linarith [le_max_right (R + 1) Rχ]
  obtain ⟨B, hB, T, G, hG, H⟩ := fractional_jet_operators_of_strip
    e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
    (fun x ↦ (hstrip x).2) hfit hscale
  obtain ⟨M0, C0, hC0, HM0⟩ := hM scale hfitχ 0
  obtain ⟨M1, C1, hC1, HM1⟩ := hM scale hfitχ 1
  let N := (M0.comp (G 0)) + (M1.comp (G 1))
  have hNnorm x : ‖N x‖ ^ 2 ≤ (2 * (C0 + C1) * B) * ‖x‖ ^ 2 := by
    have hJ := (H x).2.2
    simp only [Fin.sum_univ_two] at hJ
    have h0 : ‖G 0 x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
      nlinarith only [hJ, sq_nonneg ‖T x‖, sq_nonneg ‖G 1 x‖]
    have h1 : ‖G 1 x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
      nlinarith only [hJ, sq_nonneg ‖T x‖, sq_nonneg ‖G 0 x‖]
    have hm0 := (HM0 (G 0 x)).1.trans (mul_le_mul_of_nonneg_left h0 hC0)
    have hm1 := (HM1 (G 1 x)).1.trans (mul_le_mul_of_nonneg_left h1 hC1)
    change ‖M0 (G 0 x) + M1 (G 1 x)‖ ^ 2 ≤ _
    calc
      _ ≤ (‖M0 (G 0 x)‖ + ‖M1 (G 1 x)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖M0 (G 0 x)‖ ^ 2 + ‖M1 (G 1 x)‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖M0 (G 0 x)‖ - ‖M1 (G 1 x)‖)]
      _ ≤ 2 * (C0 * (B * ‖x‖ ^ 2) + C1 * (B * ‖x‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hm0 hm1) (by norm_num)
      _ = _ := by ring
  refine ⟨hscale, B + 2 * (C0 + C1) * B, by positivity, T, G, N, hG, ?_⟩
  intro x
  refine ⟨(H x).1, (H x).2.1, ?_, ?_⟩
  · have h0 := ((HM0 (G 0 x)).2).trans
      (coefficient_product_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
        hscale χ hχone.self_of_nhdsSet 0 x (G 0 x) ((H x).2.1 0))
    have h1 := ((HM1 (G 1 x)).2).trans
      (coefficient_product_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
        hscale χ hχone.self_of_nhdsSet 1 x (G 1 x) ((H x).2.1 1))
    have hsum : i12 (N x) () = i12 (M0 (G 0 x)) () + i12 (M1 (G 1 x)) () := by
      change i12 (M0 (G 0 x) + M1 (G 1 x)) () = _
      rw [map_add]
      rfl
    rw [hsum]
    filter_upwards [Lp.coeFn_add (i12 (M0 (G 0 x)) ()) (i12 (M1 (G 1 x)) ()), h0, h1]
      with θ hsum h0 h1
    simpa only [conormalField, Fin.sum_univ_two, Pi.add_apply, h0, h1] using hsum
  · calc
      _ ≤ B * ‖x‖ ^ 2 + (2 * (C0 + C1) * B) * ‖x‖ ^ 2 := add_le_add (H x).2.2 (hNnorm x)
      _ = _ := by ring

/-- The original existential-scale construction follows by taking any
scale above the threshold supplied by compact geometry. -/
theorem exists_local_conormal_operators :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (scale : ℝ) (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
      ∃ (T : X →L[ℝ] B32 Unit) (G : Fin 2 → X →L[ℝ] B12 Unit) (N : X →L[ℝ] B12 Unit),
        G 1 = (BoundaryTangentialDerivative.tangentialDerivative scale).comp T ∧
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
          ((i12 (N x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
            conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x) ∧
          ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 + ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨lower, _, H⟩ := exists_local_conormal_operators_above
    e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
  exact ⟨lower + 1, H (lower + 1) (by linarith)⟩

/-- A full chart and an actual boundary point determine the spatial cutoff,
compact buffer, common scale and all local trace operators from geometry. -/
theorem exists_boundary_conormal_operators
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ)
      (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      ∃ (scale : ℝ) (hscale : 0 < scale) (B : ℝ), 0 ≤ B ∧
      ∃ (T : X →L[ℝ] B32 Unit) (G : Fin 2 → X →L[ℝ] B12 Unit) (N : X →L[ℝ] B12 Unit),
        G 1 = (BoundaryTangentialDerivative.tangentialDerivative scale).comp T ∧
        ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (T x) =
            lineFourier hscale
              (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) ∧
          (∀ i, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (G i x) =
            lineFourier hscale
              (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)) ∧
          ((i12 (N x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
            conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x) ∧
          ‖T x‖ ^ 2 + ∑ i : Fin 2, ‖G i x‖ ^ 2 + ‖N x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hcut⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcut, hcs, hone,
    exists_local_conormal_operators e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz⟩

/-- At fixed spatial localization and scale, the actual conormal reading
uniquely determines the operator. In particular, choices of auxiliary metric
coefficient cutoffs cannot change the constructed trace. -/
theorem conormal_operator_unique (scale : ℝ)
    (N P : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
      →L[ℝ] B12 Unit)
    (hN : ∀ x, (i12 (N x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x)
    (hP : ∀ x, (i12 (P x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
      conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x) : N = P := by
  apply ContinuousLinearMap.ext
  intro x
  exact eq_of_synthesis_ae (N x) (P x) ((hN x).trans (hP x).symm)

end SteklovLean.FullChartConormalTrace

section AxiomCheck

/-- info: 'SteklovLean.FullChartConormalTrace.synthesis_eq_periodize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.synthesis_eq_periodize

/-- info: 'SteklovLean.FullChartConormalTrace.synthesis_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.synthesis_coe_ae

/-- info: 'SteklovLean.FullChartConormalTrace.eq_of_synthesis_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.eq_of_synthesis_ae

/-- info: 'SteklovLean.FullChartConormalTrace.conormalField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.conormalField

/-- info: 'SteklovLean.FullChartConormalTrace.coefficient_product_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.coefficient_product_ae

/-- info: 'SteklovLean.FullChartConormalTrace.exists_local_conormal_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.exists_local_conormal_operators

/-- info: 'SteklovLean.FullChartConormalTrace.exists_boundary_conormal_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.exists_boundary_conormal_operators

/-- info: 'SteklovLean.FullChartConormalTrace.conormal_operator_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.conormal_operator_unique

/-- info: 'SteklovLean.FullChartConormalTrace.exists_local_conormal_operators_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTrace.exists_local_conormal_operators_above

end AxiomCheck
