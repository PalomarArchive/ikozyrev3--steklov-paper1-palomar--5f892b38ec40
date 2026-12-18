module

public import SteklovLean.FullChartGeometricPullback
public import SteklovLean.FullChartBoundaryPullbackTrace

@[expose] public section

/-!
# Genuine geometric boundary traces under a change of chart

One compact neighborhood is chosen from the physical overlap before the
completed input. On it the actual value operators obey scalar pullback,
and both first operators obey the full two-dimensional covector law.
All auxiliary cutoff terms are removed by their proved local constancy.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTraceTransition

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryDensity
open AffineHaarWeakTransport FullChartBoundaryTransition FullChartBoundaryPullbackApprox
open FullChartGeometricPullback FullChartPlanePullbackWeak FullChartBoundaryPullbackTrace
open FullChartBoundaryTraceOperator HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceBoundaryLimits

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
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n m : ℕ)
  {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (hLT : L ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres m)).target)
  (ψ φ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (z w : E)
  (hcut : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hcut' : tsupport φ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior L)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hK hL hKT hLT hψ hφ hrho hpos hcut hcut' hz hw in
/-- Actual local geometric trace operators agree through the real
boundary parameter change and its full covector Jacobian. No boundary
compatibility, scalar equality or derivative identity is an input. -/
theorem coordinate_traces_change_chart {t : ℝ}
    (ht : t ∈ overlap e z (C.centres n) (C.centres m))
    (hψone : ψ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e z)).symm (boundaryPoint t))] 1)
    (hφone : φ =ᶠ[𝓝 ((affine (coordinateFrame e) (-coordinateFrame e w)).symm
      (planeTransition e z w (C.centres n) (C.centres m) (boundaryPoint t)))] 1) :
    ∃ P : Set ℝ, IsCompact P ∧ P ∈ 𝓝 t ∧ P ⊆ overlap e z (C.centres n) (C.centres m) ∧
      ∀ x : UniformSpace.Completion (CompatibleWeakW22 ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e) F (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) μ rho δ hE),
        ∀ᵐ s ∂(volume.restrict P),
          (coordinateTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz x : ℝ → ℝ) s =
            (coordinateTrace e μ C F rho δ hE hrho hpos m hL hLT φ hφ w hcut' hw x : ℝ → ℝ)
              (transition e z w (C.centres n) (C.centres m) s) ∧
          ∀ i : Fin 2,
            (coordinateFirstTrace e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hcut hz i x : ℝ → ℝ) s =
              ∑ k, (fderivWithin ℝ (planeTransition e z w (C.centres n) (C.centres m)) upperHalfPlane
                (boundaryPoint s) (coordinateAxis i)) k *
                (coordinateFirstTrace e μ C F rho δ hE hrho hpos m hL hLT φ hφ w hcut' hw k x : ℝ → ℝ)
                  (transition e z w (C.centres n) (C.centres m) s) := by
  obtain ⟨χ, hχ, hχc, hχU, hχone, U, hU, htU, htr⟩ :=
    coordinate_traces_eq_pullback_trace_near_boundary e μ C F rho δ hE hrho hpos n m hK hL hKT hLT
      ψ φ hψ hφ z w hcut hcut' hz hw ht hψone hφone
  obtain ⟨V, hχV, hV, htV⟩ := eventually_nhds_iff.mp hχone
  have hdχ : ∀ q ∈ V, fderiv ℝ χ q = 0 := by
    intro q hq
    have he : χ =ᶠ[𝓝 q] fun _ ↦ 1 := by
      filter_upwards [hV.mem_nhds hq] with a ha
      exact hχV a ha
    rw [he.fderiv_eq]
    simp
  let W : Set ℝ := boundaryPoint ⁻¹' (U ∩ V) ∩ overlap e z (C.centres n) (C.centres m)
  have hW : IsOpen W := ((hU.inter hV).preimage HalfSpaceWeakTraceOperator.continuous_boundaryPoint).inter
    (isOpen_overlap e z (C.centres n) (C.centres m) hz)
  have htW : t ∈ W := ⟨⟨htU, htV⟩, ht⟩
  obtain ⟨P, hP, htP, hPW⟩ := exists_compact_between (isCompact_singleton (x := t)) hW
    (singleton_subset_iff.mpr htW)
  have hPO : P ⊆ overlap e z (C.centres n) (C.centres m) := fun s hs ↦ (hPW hs).2
  refine ⟨P, hP, mem_interior_iff_mem_nhds.mp (htP (mem_singleton t)), hPO, ?_⟩
  intro x
  let A := coordinateInteriorApprox e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw
  have hv := valueTrace_pullback_ae_on e z w (C.centres n) (C.centres m) hz hw hP hPO hχ hχc hχU A
  have hd := fun i ↦ firstTrace_pullback_ae_on e z w (C.centres n) (C.centres m) hz hw hP hPO hχ hχc hχU A i
  have hsrcv := FullChartBoundaryTransitionLimits.ae_eq_pullback e z w (C.centres n) (C.centres m)
    hz hw hP hPO (coordinateTrace_coe_ae e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw)
  have hsrcd := fun k ↦ FullChartBoundaryTransitionLimits.ae_eq_pullback e z w (C.centres n) (C.centres m)
    hz hw hP hPO (coordinateFirstTrace_coe_ae e μ C F rho δ hE hrho hpos m hL hLT φ hφ w x hcut' hw k)
  filter_upwards [ae_restrict_of_ae (htr x), hv, ae_all_iff.mpr hd, hsrcv,
    ae_all_iff.mpr hsrcd, ae_restrict_mem hP.measurableSet] with s htr hv hd hsrcv hsrcd hs
  have hsU := (hPW hs).1.1
  have hsV := (hPW hs).1.2
  have hχs : χ (boundaryPoint s) = 1 := hχV _ hsV
  refine ⟨(htr hsU).1.trans (hv.trans ?_), fun i ↦ (htr hsU).2 i |>.trans ((hd i).trans ?_)⟩
  · change χ (boundaryPoint s) * valueTrace A (transition e z w (C.centres n) (C.centres m) s) = _
    rw [hχs, one_mul]
    exact hsrcv.symm
  · simp only [firstReading, hdχ _ hsV, zero_apply, zero_mul, hχs, one_mul, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact (hsrcd k).symm

/-- info: 'SteklovLean.FullChartBoundaryTraceTransition.coordinate_traces_change_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_traces_change_chart

end SteklovLean.FullChartBoundaryTraceTransition
