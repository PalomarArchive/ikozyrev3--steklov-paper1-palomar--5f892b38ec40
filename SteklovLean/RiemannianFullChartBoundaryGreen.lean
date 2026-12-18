module

public import SteklovLean.RiemannianFullChartBoundaryDensity
public import SteklovLean.HalfSpaceBoundaryLimits

@[expose] public section

/-!
# Derived boundary traces and weak Green data for geometric completed fields

The actual boundary-chart approximation produces L² traces and both one-sided
Green identities. Their quantitative bounds depend on the actual seven-slot
geometric jet. Reflection now gives a genuine whole-plane weak extension,
with the original value and derivatives retained on the physical half-plane.
The retained L² representatives may have arbitrary values on the measure-zero
boundary; boundary traces are the separately derived L² limits.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFullChartBoundaryGreen

open GenuineWeakW22 InvariantWeakW22
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport RiemannianFullChartAffineWeakJet
open RiemannianFullChartBoundaryDensity HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits HalfSpaceMollifierApprox

private theorem integral_sq_upper_le_norm_sq {q : CoordinatePlane → ℝ}
    (v : Lp ℝ 2 (volume : Measure CoordinatePlane)) (hv : (v : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    ∫ x, q x ^ 2 ∂(volume.restrict upperHalfPlane) ≤ ‖v‖ ^ 2 := by
  have hq := (memLp_congr_ae hv).mp (Lp.memLp v)
  have he : eLpNorm q 2 (volume.restrict upperHalfPlane) ≤ eLpNorm v 2 volume := by
    rw [eLpNorm_congr_ae hv]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [← toReal_eLpNorm_sq (hq.restrict upperHalfPlane), Lp.norm_def]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) he) 2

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

variable (x : UniformSpace.Completion (RawHS e μ C rho δ hE))

variable
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- Actual weak Green data on the physical half-plane, derived for
all completed geometric elements from the constructed smooth density. -/
def coordinateGreen :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    UpperGreenW22Data (coordinateValue e μ C rho δ hE hrho hpos n (K := K) ψ z x)
      (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j) :=
  HalfSpaceBoundaryLimits.toUpperGreenW22Data
    (coordinateInteriorApprox e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz)

/-- The true weak extension across the boundary uses the derived Green
identities and the existing seam-cancelling reflection. -/
def coordinateExtension : WholePlaneWeakW22 :=
  (coordinateGreen e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).toWholePlaneWeakW22

/-- The extension retains the actual scalar and all derivative slots on
the closed physical half-plane. -/
theorem coordinateExtension_on_upper {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    let w := coordinateExtension e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    w.value y = coordinateValue e μ C rho δ hE hrho hpos n (K := K) ψ z x y ∧
      (∀ i, w.first i y = v.2.1 i y) ∧ (∀ i j, w.second i j y = v.2.2 i j y) := by
  let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
  exact ⟨extendValueJet_eq_on_upper
    (coordinateValue e μ C rho δ hE hrho hpos n (K := K) ψ z x) hy,
    (fun i ↦ extendFirstJet_eq_on_upper (fun j ↦ (v.2.1 j : CoordinatePlane → ℝ)) i hy),
    (fun i j ↦ extendSecondJet_eq_on_upper
      (fun k l ↦ (v.2.2 k l : CoordinatePlane → ℝ)) i j hy)⟩

/-- The constructed value trace is bounded by the actual value and normal
first-derivative L² classes of the geometric jet. -/
theorem coordinateGreen_valueTrace_sq_le :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    let G := coordinateGreen e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    ∫ t, G.valueTrace t ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2.1 0‖ ^ 2 := by
  have H := valueTrace_sq_le
    (coordinateInteriorApprox e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz)
  exact H.trans (add_le_add
    (integral_sq_upper_le_norm_sq _ (coordinateValue_ae e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x))
    (integral_sq_upper_le_norm_sq _ .rfl))

/-- Each constructed first trace is bounded by its actual first slot
and normal second slot of the same geometric jet. -/
theorem coordinateGreen_firstTrace_sq_le (i : Fin 2) :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    let G := coordinateGreen e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
    ∫ t, G.firstTrace i t ^ 2 ≤ ‖v.2.1 i‖ ^ 2 + ‖v.2.2 i 0‖ ^ 2 := by
  have H := firstTrace_sq_le
    (coordinateInteriorApprox e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz) i
  exact H.trans (add_le_add (integral_sq_upper_le_norm_sq _ .rfl)
    (integral_sq_upper_le_norm_sq _ .rfl))

/-- Sum of the three derived boundary L² energies. -/
def coordinateTraceEnergy : ℝ :=
  let G := coordinateGreen e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  (∫ t, G.valueTrace t ^ 2) + ∑ i, ∫ t, G.firstTrace i t ^ 2

/-- The value and both first traces are jointly controlled by twice the
seven-slot geometric L² energy. -/
theorem coordinateTraceEnergy_le_jet :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    coordinateTraceEnergy e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz ≤
      2 * (‖v.1‖ ^ 2 + (∑ i, ‖v.2.1 i‖ ^ 2) + (∑ i, ∑ j, ‖v.2.2 i j‖ ^ 2)) := by
  have hv := coordinateGreen_valueTrace_sq_le e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz
  have h0 := coordinateGreen_firstTrace_sq_le e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz 0
  have h1 := coordinateGreen_firstTrace_sq_le e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz 1
  dsimp only at hv h0 h1 ⊢
  simp only [coordinateTraceEnergy, Fin.sum_univ_two]
  nlinarith [sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).1‖,
    sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).2.1 1‖,
    sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).2.2 0 0‖,
    sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).2.2 0 1‖,
    sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).2.2 1 0‖,
    sq_nonneg ‖(coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x).2.2 1 1‖]

/-- The three actual boundary L² energies have a global graph-norm bound
with the already derived chart and Haar constants. -/
theorem coordinateTraceEnergy_le :
    let c := ((haarFactor μ (volume : Measure CoordinatePlane) (coordinateFrame e))⁻¹).toReal ^
      (1 / (2 : ℝ))
    coordinateTraceEnergy e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz ≤
      2 * (c ^ 2 * (3 * ∑ i, ∑ j, ‖RiemannianFullChartWeakLocalization.localizedReadingsToHaarL2
        ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C rho δ hE hrho hpos
          n i j hK hKT ψ hψ‖ ^ 2) * ‖x‖ ^ 2) :=
  (coordinateTraceEnergy_le_jet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz).trans
    (mul_le_mul_of_nonneg_left
      (transportedJet_energy_le ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        C rho δ hE hrho hpos n hK hKT ψ hψ volume (coordinateFrame e) (-coordinateFrame e z) x)
      (by norm_num))

include hz in
/-- The full geometric boundary-chart constructor supplies genuine Green
data for every compatible completed element, with no trace or Green premise. -/
theorem exists_boundary_green
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K ∧
      tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K ∧
      ∀ x : UniformSpace.Completion (RawHS e μ C rho δ hE),
        let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
        Nonempty (UpperGreenW22Data (coordinateValue e μ C rho δ hE hrho hpos n (K := K) ψ z x)
          (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j)) := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, hsr, hs⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcs, hone, hsr, hs,
    fun x ↦ ⟨coordinateGreen e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x hs hz⟩⟩

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateGreen

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateExtension

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateExtension_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateExtension_on_upper

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateGreen_valueTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateGreen_valueTrace_sq_le

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateGreen_firstTrace_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateGreen_firstTrace_sq_le

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateTraceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTraceEnergy

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateTraceEnergy_le_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTraceEnergy_le_jet

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.coordinateTraceEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateTraceEnergy_le

/-- info: 'SteklovLean.RiemannianFullChartBoundaryGreen.exists_boundary_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_green

end SteklovLean.RiemannianFullChartBoundaryGreen
