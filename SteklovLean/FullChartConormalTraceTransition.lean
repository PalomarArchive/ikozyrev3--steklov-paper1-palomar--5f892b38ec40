module

public import SteklovLean.FullChartConormalTransition
public import SteklovLean.FullChartBoundaryTraceTransition
public import SteklovLean.FullChartConormalTrace
public import SteklovLean.FullChartBoundaryLengthMeasure

@[expose] public section

/-!
# Local chart compatibility of the genuine weak metric conormal reading

All first traces belong to the original compatible completion. The line
field is precisely the unperiodized reading of the existing bounded H12
conormal operator. Its local equality in induced length measure follows
from the actual covector trace law and geometric conormal invariance.
-/

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartConormalTraceTransition

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open FullChartBoundaryParameter FullChartBoundaryTransition FullChartBoundaryPullbackApprox
open FullChartBoundaryBuffer
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure
open FullChartBoundaryTraceOperator FullChartConormalTransition FullChartBoundaryLengthMeasure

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

/-- The actual metric contraction of both original first boundary traces
in the physical line parameter, with no auxiliary coefficient cutoff. -/
def conormalLineField
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))
    (t : ℝ) : ℝ :=
  ∑ i : Fin 2, lineCoeff e z (C.centres n) F i t *
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) t

/-- This is literally the field used to identify the L² synthesis of the
previously constructed bounded H12 conormal operator. -/
theorem conormalField_eq_lineField (scale : ℝ)
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    FullChartConormalTrace.conormalField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz scale x =
      conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x ∘
        BoundaryLinePeriodization.parameter scale := rfl

/-- The actual conormal reading is L² on each compact valid parameter set. -/
theorem memLp_conormalLineField_on {P : Set ℝ} (hP : IsCompact P)
    (hPD : P ⊆ parameterDomain e z (C.centres n))
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    MemLp (conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) 2
      (volume.restrict P) := by
  apply memLp_finsetSum
  intro i _
  have hc : ContinuousOn (lineCoeff e z (C.centres n) F i) P := fun t ht ↦
    (contDiffAt_lineCoeff e z (C.centres n) F hz (hPD ht) i).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hP.exists_bound_of_continuousOn hc
  have htop : MemLp (lineCoeff e z (C.centres n) F i) ⊤ (volume.restrict P) :=
    memLp_top_of_bound (hc.aestronglyMeasurable hP.measurableSet) B
      ((ae_restrict_mem hP.measurableSet).mono fun t ht ↦ hB t ht)
  exact htop.fun_mul (r := 2) ((MeasureTheory.Lp.memLp
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x)).restrict P)

/-- Green locality for the original first traces makes the actual metric
contraction vanish almost everywhere outside the physical boundary buffer. -/
theorem conormalLineField_zero_off_buffer
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∉ boundaryParameters e z K →
      conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x t = 0 := by
  filter_upwards [FullChartBoundaryTraceSupport.coordinateFirstTrace_zero_off_buffer
    e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz 0,
    FullChartBoundaryTraceSupport.coordinateFirstTrace_zero_off_buffer
      e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz 1] with t h₀ h₁
  intro ht
  simp only [conormalLineField, Fin.sum_univ_two, h₀ ht, h₁ ht, mul_zero, add_zero]

/-- Compact coefficient control and the derived zero outside the buffer
place the uncut physical conormal reading in global line L². -/
theorem memLp_conormalLineField
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    MemLp (conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) 2
      (volume : Measure ℝ) := by
  let f := conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x
  have hP := FullChartBoundaryBuffer.isCompact_boundaryParameters e z hK
  have hloc := memLp_conormalLineField_on e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz
    hP (boundaryParameters_subset_domain e z (C.centres n) hKT) x
  have hm : MemLp ((boundaryParameters e z K).indicator f) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict hP.measurableSet.nullMeasurableSet).mpr hloc
  apply MemLp.ae_eq (g := f) ?_ hm
  filter_upwards [conormalLineField_zero_off_buffer e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x]
    with t ht
  by_cases h : t ∈ boundaryParameters e z K
  · exact indicator_of_mem h f
  · exact (indicator_of_notMem h f).trans (ht h).symm

/-- The actual global line L² class of the geometric metric conormal. -/
def conormalLineL2
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    BoundaryLinePeriodization.LineL2 :=
  (memLp_conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x).toLp _

/-- The chosen line L² representative has the literal metric reading almost everywhere. -/
theorem conormalLineL2_coe_ae
    (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)) :
    (conormalLineL2 e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x : ℝ → ℝ) =ᵐ[volume]
      conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x :=
  (memLp_conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x).coeFn_toLp

variable (m : ℕ) {L : Set E} (hL : IsCompact L)
  (hLT : L ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres m)).target)
  (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (w : E)
  (hcut' : tsupport φ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior L)
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- One compact neighborhood, chosen before the completed input, carries
identical actual metric conormal readings through the physical parameter
change. The almost-everywhere law uses the induced boundary length measure. -/
theorem conormalLineField_change_chart {t : ℝ}
    (ht : t ∈ overlap e z (C.centres n) (C.centres m))
    (hψone : ψ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t))] 1)
    (hφone : φ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
      (planeTransition e z w (C.centres n) (C.centres m) (boundaryPoint t)))] 1) :
    ∃ P : Set ℝ, IsCompact P ∧ P ∈ 𝓝 t ∧ P ⊆ overlap e z (C.centres n) (C.centres m) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
        MemLp (conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x) 2
          (lengthMeasure e z (C.centres n) F P) ∧
        (conormalLineField e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x =ᵐ[
          lengthMeasure e z (C.centres n) F P]
            (conormalLineField e μ C F rho δ hE hrho hpos m hL hLT φ hφ w hcut' hw x ∘
              transition e z w (C.centres n) (C.centres m))) := by
  obtain ⟨P, hP, htP, hPO, H⟩ := FullChartBoundaryTraceTransition.coordinate_traces_change_chart
    e μ C F rho δ hE hrho hpos n m hK hL hKT hLT ψ φ hψ hφ z w hcut hcut' hz hw ht hψone hφone
  refine ⟨P, hP, htP, hPO, fun x ↦ ?_⟩
  have hPD : P ⊆ parameterDomain e z (C.centres n) := fun _ hs ↦ (hPO hs).1
  refine ⟨(memLp_lengthMeasure_iff e z (C.centres n) F hz hP hPD).mpr
    (memLp_conormalLineField_on e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz hP hPD x), ?_⟩
  apply (ae_lengthMeasure_iff e z (C.centres n) F hz hP.measurableSet hPD _).mpr
  filter_upwards [H x, ae_restrict_mem hP.measurableSet] with s hs hsP
  change (∑ i, lineCoeff e z (C.centres n) F i s *
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) s) = _
  calc
    _ = ∑ i, lineCoeff e z (C.centres n) F i s *
        (∑ k, (fderivWithin ℝ (planeTransition e z w (C.centres n) (C.centres m)) upperHalfPlane
          (boundaryPoint s) (coordinateAxis i)) k *
            (coordinateFirstTrace e μ C F rho δ hE hrho hpos m hL hLT φ hφ w hcut' hw k x : ℝ → ℝ)
              (transition e z w (C.centres n) (C.centres m) s)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs.2 i]
    _ = _ := conormal_reading_transition e F z w (C.centres n) (C.centres m) hz hw (hPO hsP) _

end SteklovLean.FullChartConormalTraceTransition

section AxiomCheck

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalLineField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalLineField

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalField_eq_lineField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalField_eq_lineField

/-- info: 'SteklovLean.FullChartConormalTraceTransition.memLp_conormalLineField_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.memLp_conormalLineField_on

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalLineField_change_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalLineField_change_chart

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalLineField_zero_off_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalLineField_zero_off_buffer

/-- info: 'SteklovLean.FullChartConormalTraceTransition.memLp_conormalLineField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.memLp_conormalLineField

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalLineL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalLineL2

/-- info: 'SteklovLean.FullChartConormalTraceTransition.conormalLineL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalTraceTransition.conormalLineL2_coe_ae

end AxiomCheck
