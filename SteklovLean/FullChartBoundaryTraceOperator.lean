module

public import SteklovLean.FullChartBoundaryGreen
public import SteklovLean.HalfSpaceL2TraceClosure

@[expose] public section

/-!
# Bounded linear local boundary traces on the compatible geometric carrier

The actual geometric L² reading is restricted to the upper half-plane and
lifted into the closed normal H¹ graph using the proved smooth density.
Composition with its bounded linear trace produces operators on the same
completed carrier as the geometric Laplacian. Their outputs are identified
with the previously derived boundary limits and Green data.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryTraceOperator

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity FullChartBoundaryGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits HalfSpaceL2TraceClosure HalfSpaceWeakTraceOperator

abbrev PlaneL2 := Lp ℝ 2 (volume : Measure CoordinatePlane)
abbrev PlaneJet := PlaneL2 × (Fin 2 → PlaneL2) × (Fin 2 → Fin 2 → PlaneL2)

def restrictUpper : PlaneL2 →L[ℝ] L2up :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using Measure.restrict_le_self)

private theorem restrictUpper_eq {q : CoordinatePlane → ℝ} (v : PlaneL2)
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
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

def secondSlot (i j : Fin 2) : PlaneJet →L[ℝ] PlaneL2 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlaneL2) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → PlaneL2) i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

def valuePairReading : PlaneJet →L[ℝ] L2up × L2up :=
  (restrictUpper.comp (ContinuousLinearMap.fst ℝ _ _)).prod (restrictUpper.comp (firstSlot 0))

def firstPairReading (i : Fin 2) : PlaneJet →L[ℝ] L2up × L2up :=
  (restrictUpper.comp (firstSlot i)).prod (restrictUpper.comp (secondSlot i 0))

private theorem valuePairReading_apply (v : PlaneJet) :
    valuePairReading v = (restrictUpper v.1, restrictUpper (v.2.1 0)) := rfl

private theorem firstPairReading_apply (v : PlaneJet) (i : Fin 2) :
    firstPairReading i v = (restrictUpper (v.2.1 i), restrictUpper (v.2.2 i 0)) := rfl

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

variable (x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
  (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE))

variable
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))


/-- The actual local value and normal derivative as a bounded linear
map into the ambient L² pair space. -/
def coordinateValuePair :
    UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE) →L[ℝ]
      L2up × L2up :=
  valuePairReading.comp (coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)

/-- The actual local first slot and its normal derivative as a bounded
linear map into the ambient L² pair space. -/
def coordinateFirstPair (i : Fin 2) :
    UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE) →L[ℝ]
      L2up × L2up :=
  (firstPairReading i).comp (coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)

private theorem coordinateValuePair_eq :
    let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    coordinateValuePair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x =
      (A.value_memLp.toLp (coordinateValue e μ C F rho δ hE n (K := K) ψ z x),
        (A.first_memLp 0).toLp (v.2.1 0)) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  dsimp only
  change valuePairReading _ = _
  rw [valuePairReading_apply]
  exact Prod.ext
    (restrictUpper_eq _ A.value_memLp
      (coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x))
    (restrictUpper_eq _ (A.first_memLp 0) .rfl)

private theorem coordinateFirstPair_eq (i : Fin 2) :
    let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    coordinateFirstPair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x =
      ((A.first_memLp i).toLp (v.2.1 i), (A.second_memLp i 0).toLp (v.2.2 i 0)) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  dsimp only
  change firstPairReading i _ = _
  rw [firstPairReading_apply]
  exact Prod.ext (restrictUpper_eq _ (A.first_memLp i) .rfl)
    (restrictUpper_eq _ (A.second_memLp i 0) .rfl)

include hs hz in
/-- The value/normal pair lies in the true graph closure by geometric density. -/
theorem coordinateValuePair_mem :
    coordinateValuePair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x ∈ energyClosure := by
  rw [coordinateValuePair_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz]
  exact valuePair_mem (coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz)

include hs hz in
/-- Each first/normal-second pair lies in the same true graph closure. -/
theorem coordinateFirstPair_mem (i : Fin 2) :
    coordinateFirstPair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x ∈ energyClosure := by
  rw [coordinateFirstPair_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz i]
  exact firstPair_mem (coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz) i

/-- The local boundary value trace on the entire compatible completion,
constructed as a bounded linear map. -/
def coordinateTrace :
    UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE) →L[ℝ] L2bd :=
  closureTrace.comp
    ((coordinateValuePair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z).codRestrict energyClosure
      (fun x ↦ coordinateValuePair_mem e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz))

/-- The two local first derivative traces are bounded linear maps on
the same completion. Metric conormal coefficients will be applied separately. -/
def coordinateFirstTrace (i : Fin 2) :
    UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE) →L[ℝ] L2bd :=
  closureTrace.comp
    ((coordinateFirstPair e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i).codRestrict energyClosure
      (fun x ↦ coordinateFirstPair_mem e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz i))

/-- The linear value trace represents precisely the previously constructed
boundary L² limit appearing in the genuine Green data. -/
theorem coordinateTrace_eq :
    let G := coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x =
      G.valueTrace_memLp.toLp G.valueTrace := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  have he := coordinateValuePair_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  calc
    _ = closureTrace ⟨(A.value_memLp.toLp _, (A.first_memLp 0).toLp _), valuePair_mem A⟩ :=
      congrArg closureTrace (Subtype.ext he)
    _ = _ := closureTrace_valuePair A

/-- Each linear first trace represents exactly its derived Green boundary field. -/
theorem coordinateFirstTrace_eq (i : Fin 2) :
    let G := coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz i x =
      (G.firstTrace_memLp i).toLp (G.firstTrace i) := by
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  have he := coordinateFirstPair_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz i
  calc
    _ = closureTrace ⟨((A.first_memLp i).toLp _, (A.second_memLp i 0).toLp _), firstPair_mem A i⟩ :=
      congrArg closureTrace (Subtype.ext he)
    _ = _ := closureTrace_firstPair A i

/-- The value trace class has the same boundary representative almost everywhere. -/
theorem coordinateTrace_coe_ae :
    (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x : ℝ → ℝ) =ᵐ[volume]
      (coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).valueTrace := by
  rw [coordinateTrace_eq]
  exact MemLp.coeFn_toLp _

/-- The first trace classes have the same Green representatives almost everywhere. -/
theorem coordinateFirstTrace_coe_ae (i : Fin 2) :
    (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz i x : ℝ → ℝ) =ᵐ[volume]
      (coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).firstTrace i := by
  rw [coordinateFirstTrace_eq]
  exact MemLp.coeFn_toLp _

/-- The squared L² norms of the three output classes recover exactly the
boundary energy already bounded by the global geometric graph norm. -/
theorem coordinateTrace_energy_eq :
    ‖coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x‖ ^ 2 +
      (∑ i, ‖coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz i x‖ ^ 2) =
      coordinateTraceEnergy e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz := by
  simp only [coordinateTrace_eq, coordinateFirstTrace_eq, Lp.norm_toLp, coordinateTraceEnergy]
  let G := coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  apply congrArg₂ (· + ·)
  · exact HalfSpaceMollifierApprox.toReal_eLpNorm_sq G.valueTrace_memLp
  · exact Finset.sum_congr rfl (fun i _ ↦
      HalfSpaceMollifierApprox.toReal_eLpNorm_sq (G.firstTrace_memLp i))

/-- The actual bounded linear traces obey the previously derived global
geometric energy estimate, with no new bound supplied as an input. -/
theorem coordinateTrace_energy_le :
    let c := ((AffineHaarWeakTransport.haarFactor μ (volume : Measure CoordinatePlane)
      (coordinateFrame e))⁻¹).toReal ^ (1 / (2 : ℝ))
    ‖coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x‖ ^ 2 +
      (∑ i, ‖coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz i x‖ ^ 2) ≤
      2 * (c ^ 2 * (3 * ∑ i, ∑ j, ‖FullChartWeakLocalization.localizedReadingsToHaarL2
        ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos
          n i j hK hKT ψ hψ‖ ^ 2) * ‖x‖ ^ 2) := by
  rw [coordinateTrace_energy_eq]
  exact coordinateTraceEnergy_le e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz

include hz in
/-- At any physical full-chart boundary point, geometry supplies the
cutoff and all three bounded linear traces, identified with genuine Green
boundary fields for every compatible completed element. -/
theorem exists_boundary_trace_operators
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ)
      (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      let X := UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE)
      ∃ (T : X →L[ℝ] L2bd) (T1 : Fin 2 → X →L[ℝ] L2bd), ∀ x : X,
        let G := coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
        (T x : ℝ → ℝ) =ᵐ[volume] G.valueTrace ∧
          (∀ i, (T1 i x : ℝ → ℝ) =ᵐ[volume] G.firstTrace i) ∧
          ‖T x‖ ^ 2 + (∑ i, ‖T1 i x‖ ^ 2) =
            coordinateTraceEnergy e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hs⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hs, hcs, hone,
    coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz,
    coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz,
    fun x ↦ ⟨coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz,
      coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz,
      coordinateTrace_energy_eq e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz⟩⟩

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateValuePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValuePair

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateFirstPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFirstPair

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateValuePair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValuePair_mem

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateFirstPair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFirstPair_mem

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateFirstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFirstTrace

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_eq

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateFirstTrace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFirstTrace_eq

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateTrace_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateFirstTrace_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFirstTrace_coe_ae

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateTrace_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_energy_eq

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.coordinateTrace_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTrace_energy_le

/-- info: 'SteklovLean.FullChartBoundaryTraceOperator.exists_boundary_trace_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_trace_operators

end SteklovLean.FullChartBoundaryTraceOperator
