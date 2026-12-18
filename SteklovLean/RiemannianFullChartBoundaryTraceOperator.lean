module

public import SteklovLean.RiemannianFullChartBoundaryGreen
public import SteklovLean.HalfSpaceL2TraceClosure

@[expose] public section

/-!
# The intrinsic local value trace as a bounded linear operator

The intrinsic metric-compatible completion already has a genuine local Green
trace, obtained from smooth interior approximation.  Here that trace is
realized as a bounded linear operator on the completed carrier.  This is the
continuity input needed to compare it with the canonical weak `W¹,²` trace.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartBoundaryTraceOperator

open GenuineWeakW22 InvariantWeakW22
open BoundaryInteriorAtlas RiemannianFullChartAffineWeakJet
open RiemannianFullChartBoundaryDensity RiemannianFullChartBoundaryGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits HalfSpaceL2TraceClosure HalfSpaceWeakTraceOperator

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)
abbrev PlaneJet := PlaneL2 × (Fin 2 → PlaneL2) × (Fin 2 → Fin 2 → PlaneL2)

def restrictUpper : PlaneL2 →L[ℝ] L2up :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self)

private theorem restrictUpper_eq {q : CoordinatePlane → ℝ} (v : PlaneL2)
    (hq : MemLp q 2 (volume.restrict upperHalfPlane))
    (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    restrictUpper v = hq.toLp q := by
  apply Lp.ext
  have hv' : (v : CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane] q :=
    ae_restrict_of_ae hv
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using Measure.restrict_le_self) v).trans
      (hv'.trans hq.coeFn_toLp.symm)

def firstSlot (i : Fin 2) : PlaneJet →L[ℝ] PlaneL2 :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def valuePairReading : PlaneJet →L[ℝ] L2up × L2up :=
  (restrictUpper.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (restrictUpper.comp (firstSlot 0))

private theorem valuePairReading_apply (v : PlaneJet) :
    valuePairReading v = (restrictUpper v.1, restrictUpper (v.2.1 0)) := rfl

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
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

abbrev RawHS :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ hE
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev X := UniformSpace.Completion (RawHS e μ C rho δ hE)

variable (x : X e μ C rho δ hE)
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- The actual local value and its normal derivative, read as an ambient
`L² × L²` pair from the intrinsic completed jet. -/
def coordinateValuePair : X e μ C rho δ hE →L[ℝ] L2up × L2up :=
  valuePairReading.comp
    (RiemannianFullChartAffineWeakJet.coordinateJet
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z)

private theorem coordinateValuePair_eq :
    let A := RiemannianFullChartBoundaryDensity.coordinateInteriorApprox
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    let v := RiemannianFullChartAffineWeakJet.coordinateJet
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    coordinateValuePair e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x =
      (A.value_memLp.toLp
          (RiemannianFullChartBoundaryDensity.coordinateValue
            e μ C rho δ hE hrho hpos n (K := K) ψ z x),
        (A.first_memLp 0).toLp (v.2.1 0)) := by
  let A := RiemannianFullChartBoundaryDensity.coordinateInteriorApprox
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  dsimp only
  change valuePairReading _ = _
  rw [valuePairReading_apply]
  exact Prod.ext
    (restrictUpper_eq _ A.value_memLp
      (RiemannianFullChartBoundaryDensity.coordinateValue_ae
        e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x))
    (restrictUpper_eq _ (A.first_memLp 0) .rfl)

include hs hz in
/-- The value/normal pair lies in the closed normal `H¹` graph. -/
theorem coordinateValuePair_mem :
    coordinateValuePair e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x ∈ energyClosure := by
  rw [coordinateValuePair_eq e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz]
  exact valuePair_mem
    (RiemannianFullChartBoundaryDensity.coordinateInteriorApprox
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz)

/-- The intrinsic local value trace on the entire compatible completion. -/
def coordinateTrace : X e μ C rho δ hE →L[ℝ] L2bd :=
  closureTrace.comp
    ((coordinateValuePair e μ C rho δ hE hrho hpos n hK hKT ψ hψ z).codRestrict
      energyClosure
      (fun x ↦ coordinateValuePair_mem
        e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz))

/-- The bounded linear trace is the value trace in the canonical Green data. -/
theorem coordinateTrace_eq :
    let G := RiemannianFullChartBoundaryGreen.coordinateGreen
      e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    coordinateTrace e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x =
      G.valueTrace_memLp.toLp G.valueTrace := by
  let A := RiemannianFullChartBoundaryDensity.coordinateInteriorApprox
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  have he := coordinateValuePair_eq
    e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  calc
    _ = closureTrace ⟨(A.value_memLp.toLp _, (A.first_memLp 0).toLp _), valuePair_mem A⟩ :=
      congrArg closureTrace (Subtype.ext he)
    _ = _ := closureTrace_valuePair A

/-- The trace class has the same boundary representative almost everywhere
as the value trace retained by the intrinsic Green packet. -/
theorem coordinateTrace_coe_ae :
    (coordinateTrace e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x : ℝ → ℝ)
      =ᵐ[volume]
        (RiemannianFullChartBoundaryGreen.coordinateGreen
          e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).valueTrace := by
  rw [coordinateTrace_eq]
  exact MemLp.coeFn_toLp _

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianFullChartBoundaryTraceOperator.coordinateValuePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValuePair

/-- info: 'SteklovLean.RiemannianFullChartBoundaryTraceOperator.coordinateValuePair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValuePair_mem

/-- info: 'SteklovLean.RiemannianFullChartBoundaryTraceOperator.coordinateTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace

/-- info: 'SteklovLean.RiemannianFullChartBoundaryTraceOperator.coordinateTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_eq

/-- info: 'SteklovLean.RiemannianFullChartBoundaryTraceOperator.coordinateTrace_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_coe_ae

end SteklovLean.RiemannianFullChartBoundaryTraceOperator
