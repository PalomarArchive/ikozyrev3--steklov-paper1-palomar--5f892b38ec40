module

public import SteklovLean.RiemannianFullChartBoundaryDensity
public import SteklovLean.CompactChartL2Transport
public import SteklovLean.WeakW12LocalTraceClassical

@[expose] public section

/-!
# Physical scalar reading of the intrinsic full-chart packet

The completed intrinsic `W²,²` value is represented by a canonical weighted
`L²` class.  If that class agrees with a physical scalar, the actual
full-chart boundary packet reads the cutoff of that scalar almost everywhere
in the centered half-plane.  This is the representative bridge needed to
compare the intrinsic Poisson packet with its regular correction.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartScalarReading

open GenuineWeakW22 BoundaryInteriorAtlas
open WeakDeriv
open AffineHaarWeakTransport RiemannianFullChartAffineWeakJet
open RiemannianFullChartBoundaryDensity
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinApprox

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt
    ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) (z : E)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    (I e) μ (b e) rho delta hE (C.fullAtlas (I e))
abbrev X := UniformSpace.Completion (Raw e μ C rho delta hE)

/-- The literal cutoff of a physical scalar in centered chart coordinates. -/
def scalar (f : M → ℝ) (q : CoordinatePlane) : ℝ :=
  let y := (affine (coordinateFrame e) (-coordinateFrame e z)).symm q
  psi y * f ((extChartAt (I e) (C.centres n)).symm y)

include hrho hpos hK hKT hpsi in
/-- A global weighted-a.e. scalar identification becomes the literal local
centered scalar identification on the physical half-plane. -/
theorem coordinateValue_ae_scalar
    (x : X e μ C rho delta hE) (f : M → ℝ)
    (hx : ((show Lp ℝ 2 (MS.mu0 (I e) μ (b e) rho delta) from
      RiemannianCompatibleWeakToW12.valueToW02
        (I e) μ (b e) C rho delta hE hrho hpos x) : M → ℝ)
          =ᵐ[MS.mu0 (I e) μ (b e) rho delta] f)
    (hs : tsupport psi ∩ interior (range (I e)) ⊆ interior K)
    (hz : z ∈ frontier (range (I e))) :
    coordinateValue e μ C rho delta hE hrho hpos n (K := K) psi z x
      =ᵐ[volume.restrict upperHalfPlane] scalar e C n psi z f := by
  let J := RiemannianFullChartCoherentWeakJet.coherentJet
    (I e) μ (b e) C rho delta hE hrho hpos n hK hKT psi hpsi x
  have hJ := RiemannianFullChartCoherentWeakJet.coherentJet_value_ae
    (I e) μ (b e) C rho delta hE hrho hpos n hK hKT psi hpsi x
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    (I e) μ (b e) (C.centres n) hrho hpos (2 * delta) hK hKT
      (ae_restrict_of_ae hx)
  have hi := (ae_eq_restrict_iff_indicator_ae_eq hK.measurableSet).mp
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.rfl (f := psi)) hp)
  have ht := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e z) J.1 (hJ.trans hi)
  have hv := coordinateValue_ae e μ C rho delta hE hrho hpos n hK hKT
    psi hpsi z x
  have he : coordinateValue e μ C rho delta hE hrho hpos n (K := K)
      psi z x =ᵐ[volume]
        (K.indicator (fun y ↦ psi y *
          f ((extChartAt (I e) (C.centres n)).symm y))) ∘
            (affine (coordinateFrame e) (-coordinateFrame e z)).symm :=
    hv.symm.trans ht
  have hup : ∀ᵐ q ∂volume.restrict upperHalfPlane,
      q ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [ae_restrict_of_ae he, hup] with q hq hqu
  rw [hq]
  dsimp only [Function.comp_apply, scalar]
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let y := T.symm q
  have hq' : q ∈ T '' interior (range (I e)) := by
    rw [coordinateFrame_image_model_interior e z
      (coordinate_zero_of_model_boundary e z hz)]
    exact hqu
  have hyI : y ∈ interior (range (I e)) := by
    obtain ⟨w, hw, rfl⟩ := hq'
    simpa [y] using hw
  by_cases hyK : y ∈ K
  · exact indicator_of_mem hyK _
  · rw [indicator_of_notMem hyK]
    have hzero : psi y = 0 := by
      by_contra hne
      exact hyK (interior_subset (hs ⟨subset_tsupport psi hne, hyI⟩))
    change psi (T.symm q) = 0 at hzero
    rw [hzero, zero_mul]

include hrho hpos hK hKT hpsi in
/-- If a raw weak `W¹,²` carrier represents the forgotten intrinsic carrier,
then every first slot of the intrinsic full-chart jet is the corresponding
first slot constructed directly from that same raw carrier.  The conclusion
is forced by equality of the scalar readings and uniqueness of weak
derivatives. -/
theorem coordinateFirst_ae_carrier
    (x : X e μ C rho delta hE)
    (u : WeakW12Carrier.Carrier (I e) μ (b e) rho delta)
    (hx : ((show Lp ℝ 2 (MS.mu0 (I e) μ (b e) rho delta) from
      RiemannianCompatibleWeakToW12.valueToW02
        (I e) μ (b e) C rho delta hE hrho hpos x) : M → ℝ)
          =ᵐ[MS.mu0 (I e) μ (b e) rho delta]
        (WeakW12Carrier.raw (I e) μ (b e) u).1)
    (hsr : tsupport psi ∩ range (I e) ⊆ K)
    (hs : tsupport psi ∩ interior (range (I e)) ⊆ interior K)
    (hz : z ∈ frontier (range (I e))) (i : Fin 2) :
    ((RiemannianFullChartAffineWeakJet.coordinateJet
      e μ C rho delta hE hrho hpos n hK hKT psi hpsi z x).2.1 i :
        CoordinatePlane → ℝ) =ᵐ[volume.restrict upperHalfPlane]
      (WeakW12BoundaryCoordinates.coordinateFirstClass
        e μ (C.centres n) hrho hpos hK hKT psi hpsi z i u :
          CoordinatePlane → ℝ) := by
  let J := RiemannianFullChartAffineWeakJet.coordinateJet
    e μ C rho delta hE hrho hpos n hK hKT psi hpsi z x
  let fv := coordinateValue e μ C rho delta hE hrho hpos n
    (K := K) psi z x
  let fw := WeakW12BoundaryCoordinates.coordinateValue
    e μ (C.centres n) (K := K) psi z u
  let gw : CoordinatePlane → ℝ :=
    (WeakW12BoundaryCoordinates.coordinateFirstClass
      e μ (C.centres n) hrho hpos hK hKT psi hpsi z i u :
        CoordinatePlane → ℝ)
  have hv := coordinateValue_ae_scalar e μ C rho delta hE hrho hpos n
    hK hKT psi hpsi z x (WeakW12Carrier.raw (I e) μ (b e) u).1
      hx hs hz
  have hw := WeakW12LocalTraceClassical.coordinateValue_ae_scalar
    e μ (C.centres n) hrho hpos hK hKT psi hpsi z hsr hz u
      (WeakW12Carrier.raw (I e) μ (b e) u).1 Filter.EventuallyEq.rfl
  have hvw : fv =ᵐ[volume.restrict upperHalfPlane] fw := hv.trans hw.symm
  have hvwOpen : ∀ᵐ q ∂(volume : Measure CoordinatePlane),
      q ∈ openUpperHalfPlane → fv q = fw q :=
    (ae_imp_of_ae_restrict hvw).mono fun q hq hqu ↦ hq (open_upper_subset hqu)
  have HI0 := RiemannianFullChartBoundaryDensity.coordinateValue_weak
    e μ C rho delta hE hrho hpos n hK hKT psi hpsi z x hs hz i i
  have HI : HasWeakLineDerivAtOnLocallyL2 volume fv (J.2.1 i)
      (coordinateAxis i) openUpperHalfPlane := by
    refine ⟨HI0.1, ?_⟩
    intro L hL hLU
    exact ⟨(coordinateValue_memLp e μ C rho delta hE hrho hpos n
      hK hKT psi hpsi z x).restrict L, (Lp.memLp (J.2.1 i)).restrict L⟩
  have HW : HasWeakLineDerivAtOnLocallyL2 volume fw gw
      (coordinateAxis i) openUpperHalfPlane := by
    refine ⟨WeakW12BoundaryCoordinates.coordinateValue_weak
      e μ (C.centres n) hrho hpos hK hKT psi hpsi z hs hz i u, ?_⟩
    intro L hL hLU
    exact ⟨(WeakW12BoundaryCoordinates.coordinateValue_memLp
      e μ (C.centres n) hrho hpos hK hKT psi hpsi z u).restrict L,
      (Lp.memLp (WeakW12BoundaryCoordinates.coordinateFirstClass
        e μ (C.centres n) hrho hpos hK hKT psi hpsi z i u)).restrict L⟩
  have he := (HI.congr_ae_on hvwOpen
    (Filter.Eventually.of_forall fun _ _ ↦ rfl)).unique_on isOpen_upper HW
  rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
  filter_upwards [ae_restrict_of_ae he,
    ae_restrict_mem isOpen_upper.measurableSet] with q hq hqu
  exact hq hqu

end SteklovLean.RiemannianFullChartScalarReading

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianFullChartScalarReading.coordinateValue_ae_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartScalarReading.coordinateValue_ae_scalar

/-- info: 'SteklovLean.RiemannianFullChartScalarReading.coordinateFirst_ae_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartScalarReading.coordinateFirst_ae_carrier
