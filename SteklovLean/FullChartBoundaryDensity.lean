module

public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.HalfSpaceInwardMollifier
public import SteklovLean.HalfSpaceInwardSupport
public import SteklovLean.SmoothBoundaryFourierReading

@[expose] public section

/-!
# Smooth approximation of actual compatible geometric boundary data

The scalar is the original completed global value, localized in its full chart
and transported by the actual affine coordinate map. Only this scalar needs a
compact representative. Its genuine weak jet supplies the derivative limits.
No boundary trace or approximation hypothesis is an input.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryDensity

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier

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

/-- The actual localized completed scalar in centered half-plane coordinates. -/
def coordinateValue : CoordinatePlane → ℝ :=
  (K.indicator (fun y ↦ ψ y *
    (show Lp ℝ 2 (MS.mu0 ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) from
      CompatibleWeakLaplacian.completedValueToW02 ((𝓡∂ 2).transContinuousLinearEquiv e)
        μ (halfSpaceBasis e) C F rho δ hE x)
      ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm y))) ∘
    (affine (coordinateFrame e) (-coordinateFrame e z)).symm

/-- The chosen scalar represents exactly the transported geometric value class. -/
theorem coordinateValue_ae :
    ((coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x).1 : CoordinatePlane → ℝ)
      =ᵐ[volume] coordinateValue e μ C F rho δ hE n (K := K) ψ z x :=
  transportedJet_value_ae ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
    C F rho δ hE hrho hpos n hK hKT ψ hψ volume (coordinateFrame e) (-coordinateFrame e z) x

include hK in
/-- Compactness comes from the actual compact chart buffer, without any
regularity assumption on the completed scalar representative. -/
theorem coordinateValue_hasCompactSupport :
    HasCompactSupport (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) := by
  apply HasCompactSupport.comp_homeomorph
  exact HasCompactSupport.intro hK (fun y hy ↦ Set.indicator_of_notMem hy _)

include hrho hpos hK hKT hψ in
/-- The global L² value estimate survives the choice of compact representative. -/
theorem coordinateValue_memLp :
    MemLp (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) 2 volume :=
  (memLp_congr_ae (coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)).mp
    (Lp.memLp _)

include hK in
/-- The support lies in the image of the fixed chart buffer, independently
of the completed scalar representative. -/
theorem coordinateValue_tsupport_subset :
    tsupport (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) ⊆
      affine (coordinateFrame e) (-coordinateFrame e z) '' K := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  intro y hy
  have hy' := tsupport_comp_subset_preimage _ T.symm.continuous hy
  have hK' : T.symm y ∈ K :=
    closure_minimal support_indicator_subset hK.isClosed hy'
  exact ⟨T.symm y, hK', T.apply_symm_apply y⟩

include hK in
/-- One positive tangential bound works for every completed element and
every approximation index, on this same geometric boundary chart. -/
theorem exists_common_coordinate_strip :
    ∃ R : ℝ, 0 < R ∧ ∀ x : UniformSpace.Completion
      (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
        F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
      tsupport (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
        ⊆ {y | |y 1| ≤ R} ∧
      ∀ k : ℕ, tsupport
        (smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k)
          ⊆ {y | |y 1| ≤ R + 1} := by
  obtain ⟨R, hR, hbound⟩ := HalfSpaceInwardSupport.exists_common_strip
    (hK.image (affine (coordinateFrame e) (-coordinateFrame e z)).continuous)
  refine ⟨R, hR, fun x ↦ ?_⟩
  have hx := hbound _ (coordinateValue_tsupport_subset e μ C F rho δ hE n hK ψ z x)
  exact ⟨hx, HalfSpaceInwardSupport.tsupport_smoothSeq_subset_strip hx⟩

include hrho hpos hK hKT hψ in
/-- Every actual geometric smooth approximation is read on the same
Fourier circle. The scale is chosen from the chart buffer, independently
of the completed input, approximation index, and normal coordinate. -/
theorem exists_common_fourier_reading :
    ∃ scale : ℝ, 0 < scale ∧ ∀ x : UniformSpace.Completion
      (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e) (halfSpaceBasis e)
        F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
      ∀ (k : ℕ) (s : ℝ),
      let f := smoothSeq (coordinateValue e μ C F rho δ hE n (K := K) ψ z x) k
      let u := SmoothBoundaryFourierReading.slice f scale s
      let v := SmoothBoundaryFourierReading.circleSlice f scale s
      Continuous v ∧ MemLp v 2 AddCircle.haarAddCircle ∧ ∀ m : ℤ,
        fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (deriv u)) m =
          Complex.I * (m : ℂ) * fourierCoeff v m ∧
        fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 (deriv (deriv u))) m =
          -((m : ℂ) ^ 2) * fourierCoeff v m := by
  obtain ⟨R, hR, hbound⟩ := exists_common_coordinate_strip e μ C F rho δ hE n hK ψ z
  refine ⟨(R + 2) / Real.pi, div_pos (by linarith) Real.pi_pos, ?_⟩
  have hscale : R + 1 < (R + 2) / Real.pi * Real.pi := by
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    linarith
  intro x k s
  have hf := smoothSeq_contDiff
    (coordinateValue_memLp e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) k
  have hs := (hbound x).2 k
  exact ⟨SmoothBoundaryFourierReading.circleSlice_continuous hf hs hscale s,
    SmoothBoundaryFourierReading.circleSlice_memLp hf hs hscale s,
    fun m ↦ ⟨SmoothBoundaryFourierReading.fourierCoeff_angular_deriv hf hs hscale s m,
      SmoothBoundaryFourierReading.fourierCoeff_angular_second hf hs hscale s m⟩⟩

/-- All four weak pairs belong to this same compact scalar; replacing its
L² representative does not change the local distributional identities. -/
theorem coordinateValue_weak
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) (i j : Fin 2) :
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    HasWeakSecondLineDerivAtOn volume (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
      (v.2.1 i) (v.2.2 i j) (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane := by
  have H := (coordinateJet_weak e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x i j).1
  exact ⟨H.1.congr_ae_on
    ((coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x).mono
      (fun _ hx _ ↦ hx)) (.of_forall fun _ _ ↦ rfl), H.2⟩

/-- Genuine smooth compact approximation of all seven slots of every
compatible completed geometric element at a physical boundary chart. The
construction uses no supplied trace, density witness, or global weak extension. -/
def coordinateInteriorApprox
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
    InteriorApprox (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
      (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j) :=
  interiorApprox (coordinateValue_memLp e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
    (coordinateValue_hasCompactSupport e μ C F rho δ hE n hK ψ z x)
    (fun _ ↦ Lp.memLp _) (fun _ _ ↦ Lp.memLp _)
    (coordinateValue_weak e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz)

/-- The geometric boundary-chart cutoff theorem supplies every local
input to smooth density, simultaneously for the entire compatible completion. -/
theorem exists_boundary_interior_approx
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
        let v := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
        Nonempty (InteriorApprox (coordinateValue e μ C F rho δ hE n (K := K) ψ z x)
          (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j)) := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hs⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs,
    fun x ↦ ⟨coordinateInteriorApprox e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz⟩⟩

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_ae

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_hasCompactSupport

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_memLp

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_weak

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateValue_tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateValue_tsupport_subset

/-- info: 'SteklovLean.FullChartBoundaryDensity.exists_common_coordinate_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_coordinate_strip

/-- info: 'SteklovLean.FullChartBoundaryDensity.exists_common_fourier_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_fourier_reading

/-- info: 'SteklovLean.FullChartBoundaryDensity.coordinateInteriorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateInteriorApprox

/-- info: 'SteklovLean.FullChartBoundaryDensity.exists_boundary_interior_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_interior_approx

end SteklovLean.FullChartBoundaryDensity
