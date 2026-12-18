module

public import SteklovLean.FullChartBoundaryBuffer
public import SteklovLean.FullChartBoundaryTraceOperator
public import SteklovLean.HalfSpaceTraceLocality

@[expose] public section

/-!
# Compact support of the actual geometric boundary traces

All seven interior slots are genuine zero extensions of the compact chart
readings. Their vanishing outside the buffer is transported through the
actual affine map. The proved Green identities then force the boundary
traces to vanish outside the compact physical boundary portion of that buffer.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTraceSupport

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open FullChartBoundaryBuffer FullChartBoundaryParameter FullChartBoundaryTraceOperator
open FullChartBoundaryGreen FullChartWeakLocalization RestrictedL2ZeroExtension
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTraceLocality
open AffineHaarWeakTransport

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

/-- Every actual interior jet slot vanishes almost everywhere outside
the affine image of the physical compact chart buffer. -/
theorem coordinateJet_zero_off_buffer :
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    ∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∉ T '' K →
      v.1 q = 0 ∧ (∀ i : Fin 2, v.2.1 i q = 0) ∧
        ∀ i j : Fin 2, v.2.2 i j q = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let Q := fun i j ↦ completedLocalizedReadingsToHaarL2
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C F rho δ hE hrho hpos
      n i j hK hKT ψ hψ x
  let Z := fun f : Lp ℝ 2 (μ.restrict K) ↦
    transportL2 μ (volume : Measure CoordinatePlane) (coordinateFrame e) (-coordinateFrame e z)
      (zeroExtension μ hK.measurableSet f)
  have hJ : coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x =
      (Z (Q 0 0).1, (fun i ↦ Z (Q i 0).2.1), (fun i j ↦ Z (Q i j).2.2)) := by
    rfl
  have hZ (f : Lp ℝ 2 (μ.restrict K)) :
      ∀ᵐ q ∂(volume : Measure CoordinatePlane), q ∉ T '' K → (Z f : CoordinatePlane → ℝ) q = 0 := by
    have H := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e z) (zeroExtension μ hK.measurableSet f)
      (zeroExtension_coe_ae μ hK.measurableSet f Filter.EventuallyEq.rfl)
    filter_upwards [H] with q hq hnot
    have hqK : T.symm q ∉ K := fun h ↦ hnot ⟨T.symm q, h, T.apply_symm_apply q⟩
    exact hq.trans (indicator_of_notMem hqK _)
  dsimp only
  rw [hJ]
  filter_upwards [hZ (Q 0 0).1, ae_all_iff.mpr (fun i ↦ hZ (Q i 0).2.1),
    ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (fun j ↦ hZ (Q i j).2.2))]
    with q h0 h1 h2 hnot
  exact ⟨h0 hnot, fun i ↦ h1 i hnot, fun i j ↦ h2 i j hnot⟩

/-- The genuine first traces are supported in the actual compact
boundary part of the model buffer, as a consequence of Green locality. -/
theorem coordinateFirstTrace_zero_off_buffer
    (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (i : Fin 2) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∉ boundaryParameters e z K →
      (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) t = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let U := (T '' K)ᶜ
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
  let G := coordinateGreen e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz
  have hU : IsOpen U := (hK.image T.continuous).isClosed.isOpen_compl
  have hzup : ∀ᵐ q ∂(volume.restrict upperHalfPlane), q ∈ U →
      J.1 q = 0 ∧ (∀ i : Fin 2, J.2.1 i q = 0) ∧ ∀ i j : Fin 2, J.2.2 i j q = 0 :=
    ae_restrict_of_ae (coordinateJet_zero_off_buffer e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
  have ht := trace_ae_eq_on_of_green
    (f' := fun _ : CoordinatePlane ↦ 0) (g' := fun _ : CoordinatePlane ↦ 0)
    (b' := fun _ : ℝ ↦ 0) (G.firstTrace_memLp i) MemLp.zero'
    (fun φ hφ hφc ↦ by
      have H := G.secondGreen i 0 φ hφ hφc
      simp only [ite_true] at H
      exact H)
    (fun φ _ _ ↦ by simp [boundaryPairing]) hU
    (hzup.mono (fun _ hq hqu ↦ (hq hqu).2.1 i))
    (hzup.mono (fun _ hq hqu ↦ (hq hqu).2.2 i 0))
  filter_upwards [ht,
    coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hcut hz i]
    with t ht htr hnot
  have htu : boundaryPoint t ∈ U := by
    rintro ⟨q, hq, hqt⟩
    apply hnot
    change linePoint e z t ∈ K
    rw [linePoint_eq_inverse_affine]
    change T.symm (boundaryPoint t) ∈ K
    rw [← hqt, T.symm_apply_apply]
    exact hq
  exact htr.trans (ht htu)

end SteklovLean.FullChartBoundaryTraceSupport

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryTraceSupport.coordinateJet_zero_off_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTraceSupport.coordinateJet_zero_off_buffer

/-- info: 'SteklovLean.FullChartBoundaryTraceSupport.coordinateFirstTrace_zero_off_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryTraceSupport.coordinateFirstTrace_zero_off_buffer

end AxiomCheck
