module

public import SteklovLean.RiemannianPoissonCommonBoundaryGreen
public import SteklovLean.RiemannianCompatiblePhysicalLaplacian

@[expose] public section

/-!
# A local source-free Green packet for the physical harmonic difference

This file performs the existential assembly left implicit by the lower-level
common-cutoff construction.  It keeps one representative of the intrinsic
Poisson carrier, the correction attached to that representative, and one
cutoff subordinate both to the correction plateau and to the physical chart.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPoissonHarmonicDifferenceGreen

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open BoundaryInteriorAtlas
open RiemannianPoissonBoundaryGreenBridge
open RiemannianPoissonCommonBoundaryGreen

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

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := RiemannianFullChartAffineWeakJet.halfSpaceBasis e

def centeredMap (z : E) : E ≃ₜ CoordinatePlane :=
  AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e z)

def poissonSource
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) {S : Set M} {f : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z) : M → ℝ :=
  fun p ↦ -((show Lp ℝ 2
      (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
        (fun _ : M ↦ 1) (0 + 2)) from
    RiemannianCompatibleWeakW22.laplacian
      (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
        (C.fullAtlas (I e)) D.u) : M → ℝ) p

def correctionValue (C : CountableChartCover (M := M) (I e))
    (n : ℕ) (z : E) (fc : M → ℝ) : CoordinatePlane → ℝ :=
  fun q ↦ fc ((extChartAt (I e) (C.centres n)).symm
    ((centeredMap e z).symm q))

def correctionFirst (C : CountableChartCover (M := M) (I e))
    (n : ℕ) (z : E)
    (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) :
    Fin 2 → CoordinatePlane → ℝ :=
  fun i q ↦ InvariantFieldChartLimits.gradientFieldChartReading
    (I e) (b e) (C.centres n) Gc i ((centeredMap e z).symm q)

def fluxCoefficient (C : CountableChartCover (M := M) (I e))
    (n : ℕ) (z : E) (eta : CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j q ↦ eta q * RiemannianChartFlux.fluxCoeff
    (I e) (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) i j
      ((extChartAt (I e) (C.centres n)).symm ((centeredMap e z).symm q))

/-- All witnesses needed to regard the retained Poisson/correction
difference as the original physical harmonic field near one boundary point.
The source-free equation and the two physical reading identifications refer
to exactly the same representatives and cutoff. -/
structure Data
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (n : ℕ) (z : E) (D : PairedBoundaryGreen e C hE S f G n z) where
  vp : WeakW12Carrier.Carrier
    (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0
  fc : M → ℝ
  Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ
  value_decomposition :
    f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc
  first_decomposition :
    G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc
  radius : ℝ
  Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
    e (C.centres n) z S (poissonSource e C hE D) Gc
      (correctionValue e C n z fc) (correctionFirst e C n z Gc)
      (centeredMap e z z) radius
  R : CommonBoundaryCutoff D.psi (centeredMap e z) z Qc.U
  chartRegion : Set CoordinatePlane
  chartRegion_open : IsOpen chartRegion
  eta_support_chart : tsupport R.eta ⊆ chartRegion
  unitRegion_chart : R.U ⊆ chartRegion
  chart_target : ∀ q ∈ chartRegion ∩ upperHalfPlane,
    (centeredMap e z).symm q ∈ (extChartAt (I e) (C.centres n)).target
  sourceFree : HasSourceFreeGreen
    (HalfSpaceGreenLinear.UpperGreenW22Data.sub
      (D.poissonGreen) Qc.Q)
    (fluxCoefficient e C n z R.eta) R.U
  coefficient_regular : ∀ i j,
    ContDiffOn ℝ 1 (fluxCoefficient e C n z R.eta i j) upperHalfPlane
  coefficient_compact : ∀ i j,
    HasCompactSupport (fluxCoefficient e C n z R.eta i j)
  value_ae :
    HalfSpaceGreenMultiplier.mulValue R.eta
      (RiemannianFullChartBoundaryDensity.coordinateValue
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n
              (K := D.K) D.psi z D.u -
        fun q ↦ Qc.χ q * correctionValue e C n z fc q)
      =ᵐ[volume.restrict upperHalfPlane]
        HalfSpaceGreenMultiplier.mulValue R.eta
          (RiemannianFullChartScalarReading.scalar e C n D.psi z f)
  first_ae : ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane),
    q ∈ tsupport R.eta →
      ((RiemannianFullChartAffineWeakJet.coordinateJet
        e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
            D.psi D.psi_smooth z D.u).2.1 i : CoordinatePlane → ℝ) q -
          LocalWeakSecondCutoff.first Qc.χ
            (correctionValue e C n z fc) (correctionFirst e C n z Gc i)
              (coordinateAxis i) q =
        InvariantFieldChartLimits.gradientFieldChartReading
          (I e) (b e) (C.centres n) G i ((centeredMap e z).symm q)

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Assemble the harmonic-difference packet while retaining both an explicit
correction Green packet and an explicit common cutoff.  In particular, the
coefficient cutoff and its chart-valid region may be selected before the
later harmonic datum. -/
theorem exists_data_of_explicit_correction_and_cutoff
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range (I e)) →
    ∀ (D : PairedBoundaryGreen e C hE S f G n z)
      (vp : WeakW12Carrier.Carrier
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc →
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc →
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
        (poissonSource e C hE D)
        (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 →
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
              D.psi D.psi_smooth z D.u).2.1 i : CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (b e).addHaar (C.centres n) continuous_const
                (fun _ ↦ zero_lt_one) D.K_compact D.K_target
                  D.psi D.psi_smooth z i vp : CoordinatePlane → ℝ)) →
      (fun q ↦
        RiemannianFullChartBoundaryDensity.coordinateValue
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) n
                (K := D.K) D.psi z D.u q -
          RiemannianFullChartScalarReading.scalar e C n D.psi z fc q)
        =ᵐ[volume.restrict upperHalfPlane]
          RiemannianFullChartScalarReading.scalar e C n D.psi z f →
    ∀ (radius : ℝ)
      (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
        e (C.centres n) z S (poissonSource e C hE D) Gc
          (correctionValue e C n z fc) (correctionFirst e C n z Gc)
          (centeredMap e z z) radius)
      (Uvalid : Set CoordinatePlane)
      (R : CommonBoundaryCutoff D.psi (centeredMap e z) z Qc.U),
      IsOpen Uvalid → tsupport R.eta ⊆ Uvalid → R.U ⊆ Uvalid →
      (∀ y ∈ range (I e), centeredMap e z y ∈ Uvalid →
        y ∈ (extChartAt (I e) (C.centres n)).target) →
      ∃ data : Data e C hE S f G n z D,
        data.radius = radius ∧
          data.Qc.χ = Qc.χ ∧ data.Qc.O = Qc.O ∧
          data.Qc.a = Qc.a ∧ data.Qc.U = Qc.U ∧
          data.R.eta = R.eta ∧ data.R.U = R.U ∧
          data.chartRegion = Uvalid := by
  intro instMetric instContinuous instContDiff C hE S hS f G n z hz D
    vp fc Gc hvalueDecomp hfirstDecomp hphys hfirst hvalue radius Qc
      Uvalid R hUvalid hRsupport hRvalid hchart
  let dA : Measure M := Pointwise.riemannianMeasure (M := M)
    (I e) (b e).addHaar (b e)
  have hsource : MemLp (poissonSource e C hE D) 2 (dA.restrict S) := by
    have hmeasure :
        MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2) = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (b e).addHaar (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2
      (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
        (fun _ : M ↦ 1) (0 + 2)) from
      RiemannianCompatibleWeakW22.laplacian
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) D.u)).neg.mono_measure Measure.restrict_le_self
  have hsf := R.harmonic_difference_green e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst Qc
      Uvalid hUvalid hRsupport hRvalid hchart
  have hp := R.poisson_formula e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst
      Qc.U Uvalid hUvalid hRsupport hRvalid hchart
  have hv := R.poisson_sub_correction_value_ae e D Qc hvalue
  have hfirstPhysical :=
    R.poisson_sub_correction_first_ae e D vp Qc _ hz hfirst hfirstDecomp
  exact ⟨{
    vp := vp
    fc := fc
    Gc := Gc
    value_decomposition := hvalueDecomp
    first_decomposition := hfirstDecomp
    radius := radius
    Qc := Qc
    R := R
    chartRegion := Uvalid
    chartRegion_open := hUvalid
    eta_support_chart := hRsupport
    unitRegion_chart := hRvalid
    chart_target := fun q hq ↦ by
      have hqU : centeredMap e z ((centeredMap e z).symm q) ∈ Uvalid := by
        rw [Homeomorph.apply_symm_apply]
        exact hq.1
      exact hchart _
        (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq.2) hqU
    sourceFree := hsf
    coefficient_regular := hp.1
    coefficient_compact := hp.2.1
    value_ae := by
      simpa only [correctionValue, centeredMap] using hv
    first_ae := hfirstPhysical
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- At every genuine boundary chart point, the paired local decomposition
canonically supplies `Data`; no correction, validity region, or common cutoff
is left as a hypothesis. -/
theorem exists_data
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) (C.centres n)).target →
    ∀ D : PairedBoundaryGreen e C hE S f G n z,
      Nonempty (Data e C hE S f G n z D) := by
  intro instMetric instContinuous instContDiff C hE S hS f G n z hz hzT D
  obtain ⟨vp, fc, Gc, _hvp, hvalueDecomp, hfirstDecomp, hphys, hcorr,
    _hcoord, hfirst,
    hvalue⟩ := D.exists_local_scalar_decomposition e hz hzT
  obtain ⟨radius, _hradius, _hhessian, _htrace, _hgreen, hQc⟩ := hcorr
  obtain ⟨Qc⟩ := hQc
  obtain ⟨_r, _D0, _K, Uvalid, eta, _hr, _hD0, _hK, _hconv, _hKT,
    hUvalid, _heta, _hetac, heta_support, heta_one, _heta_bounds,
      _heta_deriv, hchart, _hshift⟩ :=
    BoundaryEnergyCutoffRegion.exists_region e (C.centres n) z hzT hz
  have hzValid : centeredMap e z z ∈ Uvalid := by
    apply heta_support
    apply subset_tsupport eta
    have hηone : eta (centeredMap e z z) = 1 := by
      simpa only [centeredMap] using heta_one.eq_of_nhds
    exact Function.mem_support.mpr (by rw [hηone]; norm_num)
  obtain ⟨R, hRsupport, hRvalid⟩ :=
    exists_common_cutoff_with_region D.psi (centeredMap e z) z D.psi_one
      Qc.U Uvalid Qc.U_open hUvalid Qc.center_mem_U hzValid
  let dA : Measure M := Pointwise.riemannianMeasure (M := M)
    (I e) (b e).addHaar (b e)
  have hsource : MemLp (poissonSource e C hE D) 2 (dA.restrict S) := by
    have hmeasure :
        MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2) = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (b e).addHaar (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2
      (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
        (fun _ : M ↦ 1) (0 + 2)) from
      RiemannianCompatibleWeakW22.laplacian
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) D.u)).neg.mono_measure Measure.restrict_le_self
  have hsf := R.harmonic_difference_green e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst Qc
      Uvalid hUvalid hRsupport hRvalid hchart
  have hp := R.poisson_formula e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst
      Qc.U Uvalid hUvalid hRsupport hRvalid hchart
  have hv := R.poisson_sub_correction_value_ae e D Qc hvalue
  have hfirstPhysical :=
    R.poisson_sub_correction_first_ae e D vp Qc _ hz hfirst hfirstDecomp
  exact ⟨{
    vp := vp
    fc := fc
    Gc := Gc
    value_decomposition := hvalueDecomp
    first_decomposition := hfirstDecomp
    radius := radius
    Qc := Qc
    R := R
    chartRegion := Uvalid
    chartRegion_open := hUvalid
    eta_support_chart := hRsupport
    unitRegion_chart := hRvalid
    chart_target := fun q hq ↦ by
      have hqU : centeredMap e z ((centeredMap e z).symm q) ∈ Uvalid := by
        rw [Homeomorph.apply_symm_apply]
        exact hq.1
      exact hchart _
        (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq.2) hqU
    sourceFree := hsf
    coefficient_regular := hp.1
    coefficient_compact := hp.2.1
    value_ae := by
      simpa only [correctionValue, centeredMap] using hv
    first_ae := hfirstPhysical
  }⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- Assemble the harmonic-difference packet from an explicitly supplied
correction Green packet.  Unlike `exists_data_at_radius`, this constructor
does not unpack an existential `PoissonGreenConormalOn`, so callers retain
literal control of the correction cutoffs. -/
theorem exists_data_at_radius_of_explicit_correction
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) (C.centres n)).target →
    ∀ (D : PairedBoundaryGreen e C hE S f G n z)
      (vp : WeakW12Carrier.Carrier
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc →
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc →
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
        (poissonSource e C hE D)
        (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 →
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
              D.psi D.psi_smooth z D.u).2.1 i : CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (b e).addHaar (C.centres n) continuous_const
                (fun _ ↦ zero_lt_one) D.K_compact D.K_target
                  D.psi D.psi_smooth z i vp : CoordinatePlane → ℝ)) →
      (fun q ↦
        RiemannianFullChartBoundaryDensity.coordinateValue
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) n
                (K := D.K) D.psi z D.u q -
          RiemannianFullChartScalarReading.scalar e C n D.psi z fc q)
        =ᵐ[volume.restrict upperHalfPlane]
          RiemannianFullChartScalarReading.scalar e C n D.psi z f →
    ∀ (radius : ℝ)
      (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
        e (C.centres n) z S (poissonSource e C hE D) Gc
          (correctionValue e C n z fc) (correctionFirst e C n z Gc)
          (centeredMap e z z) radius),
      ∃ data : Data e C hE S f G n z D,
        data.radius = radius ∧ data.Qc.χ = Qc.χ ∧ data.Qc.O = Qc.O ∧
          data.Qc.a = Qc.a ∧ data.Qc.U = Qc.U := by
  intro instMetric instContinuous instContDiff C hE S hS f G n z hz hzT D
    vp fc Gc hvalueDecomp hfirstDecomp hphys hfirst hvalue radius Qc
  obtain ⟨_r, _D0, _K, Uvalid, eta, _hr, _hD0, _hK, _hconv, _hKT,
    hUvalid, _heta, _hetac, heta_support, heta_one, _heta_bounds,
      _heta_deriv, hchart, _hshift⟩ :=
    BoundaryEnergyCutoffRegion.exists_region e (C.centres n) z hzT hz
  have hzValid : centeredMap e z z ∈ Uvalid := by
    apply heta_support
    apply subset_tsupport eta
    have hηone : eta (centeredMap e z z) = 1 := by
      simpa only [centeredMap] using heta_one.eq_of_nhds
    exact Function.mem_support.mpr (by rw [hηone]; norm_num)
  obtain ⟨R, hRsupport, hRvalid⟩ :=
    exists_common_cutoff_with_region D.psi (centeredMap e z) z D.psi_one
      Qc.U Uvalid Qc.U_open hUvalid Qc.center_mem_U hzValid
  let dA : Measure M := Pointwise.riemannianMeasure (M := M)
    (I e) (b e).addHaar (b e)
  have hsource : MemLp (poissonSource e C hE D) 2 (dA.restrict S) := by
    have hmeasure :
        MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2) = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (b e).addHaar (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2
      (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
        (fun _ : M ↦ 1) (0 + 2)) from
      RiemannianCompatibleWeakW22.laplacian
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) D.u)).neg.mono_measure Measure.restrict_le_self
  have hsf := R.harmonic_difference_green e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst Qc
      Uvalid hUvalid hRsupport hRvalid hchart
  have hp := R.poisson_formula e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst
      Qc.U Uvalid hUvalid hRsupport hRvalid hchart
  have hv := R.poisson_sub_correction_value_ae e D Qc hvalue
  have hfirstPhysical :=
    R.poisson_sub_correction_first_ae e D vp Qc _ hz hfirst hfirstDecomp
  exact ⟨{
    vp := vp
    fc := fc
    Gc := Gc
    value_decomposition := hvalueDecomp
    first_decomposition := hfirstDecomp
    radius := radius
    Qc := Qc
    R := R
    chartRegion := Uvalid
    chartRegion_open := hUvalid
    eta_support_chart := hRsupport
    unitRegion_chart := hRvalid
    chart_target := fun q hq ↦ by
      have hqU : centeredMap e z ((centeredMap e z).symm q) ∈ Uvalid := by
        rw [Homeomorph.apply_symm_apply]
        exact hq.1
      exact hchart _
        (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq.2) hqU
    sourceFree := hsf
    coefficient_regular := hp.1
    coefficient_compact := hp.2.1
    value_ae := by
      simpa only [correctionValue, centeredMap] using hv
    first_ae := hfirstPhysical
  }, rfl, rfl, rfl, rfl, rfl⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- If the paired carrier retains a prescribed correction radius, the full
harmonic-difference packet is built with that same radius.  In particular,
the common cutoff construction does not reselect the regularity scale. -/
theorem exists_data_at_radius
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) (C.centres n)).target →
    ∀ (D : PairedBoundaryGreen e C hE S f G n z) (radius : ℝ),
      IsPoissonCarrierAtRadius
        e C hE S f G D.u (C.centres n) z radius →
      ∃ data : Data e C hE S f G n z D, data.radius = radius := by
  intro instMetric instContinuous instContDiff C hE S hS f G n z hz hzT D
    radius hfixed
  obtain ⟨vp, fc, Gc, _hvp, hvalueDecomp, hfirstDecomp, hphys, hcorr,
    _hcoord, hfirst,
    hvalue⟩ := D.exists_local_scalar_decomposition_at_radius
      e radius hfixed hz
  obtain ⟨_hradius, _hhessian, _htrace, _hgreen, hQc⟩ := hcorr
  obtain ⟨Qc⟩ := hQc
  obtain ⟨_r, _D0, _K, Uvalid, eta, _hr, _hD0, _hK, _hconv, _hKT,
    hUvalid, _heta, _hetac, heta_support, heta_one, _heta_bounds,
      _heta_deriv, hchart, _hshift⟩ :=
    BoundaryEnergyCutoffRegion.exists_region e (C.centres n) z hzT hz
  have hzValid : centeredMap e z z ∈ Uvalid := by
    apply heta_support
    apply subset_tsupport eta
    have hηone : eta (centeredMap e z z) = 1 := by
      simpa only [centeredMap] using heta_one.eq_of_nhds
    exact Function.mem_support.mpr (by rw [hηone]; norm_num)
  obtain ⟨R, hRsupport, hRvalid⟩ :=
    exists_common_cutoff_with_region D.psi (centeredMap e z) z D.psi_one
      Qc.U Uvalid Qc.U_open hUvalid Qc.center_mem_U hzValid
  let dA : Measure M := Pointwise.riemannianMeasure (M := M)
    (I e) (b e).addHaar (b e)
  have hsource : MemLp (poissonSource e C hE D) 2 (dA.restrict S) := by
    have hmeasure :
        MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2) = dA :=
      RiemannianCompatiblePhysicalLaplacian.unit_measure
        (I e) (b e).addHaar (b e) (0 + 2)
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2
      (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
        (fun _ : M ↦ 1) (0 + 2)) from
      RiemannianCompatibleWeakW22.laplacian
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)) D.u)).neg.mono_measure Measure.restrict_le_self
  have hsf := R.harmonic_difference_green e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst Qc
      Uvalid hUvalid hRsupport hRvalid hchart
  have hp := R.poisson_formula e g S hS
    (poissonSource e C hE D) hsource C hE f G n z hz D vp hphys hfirst
      Qc.U Uvalid hUvalid hRsupport hRvalid hchart
  have hv := R.poisson_sub_correction_value_ae e D Qc hvalue
  have hfirstPhysical :=
    R.poisson_sub_correction_first_ae e D vp Qc _ hz hfirst hfirstDecomp
  exact ⟨{
    vp := vp
    fc := fc
    Gc := Gc
    value_decomposition := hvalueDecomp
    first_decomposition := hfirstDecomp
    radius := radius
    Qc := Qc
    R := R
    chartRegion := Uvalid
    chartRegion_open := hUvalid
    eta_support_chart := hRsupport
    unitRegion_chart := hRvalid
    chart_target := fun q hq ↦ by
      have hqU : centeredMap e z ((centeredMap e z).symm q) ∈ Uvalid := by
        rw [Homeomorph.apply_symm_apply]
        exact hq.1
      exact hchart _
        (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hq.2) hqU
    sourceFree := hsf
    coefficient_regular := hp.1
    coefficient_compact := hp.2.1
    value_ae := by
      simpa only [correctionValue, centeredMap] using hv
    first_ae := hfirstPhysical
  }, rfl⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)] in
/-- The exact-radius carrier produced by the global harmonic construction
admits a paired local Green packet and a source-free harmonic-difference
packet on that literal radius.  Neither the completed carrier nor the
regularity scale is reselected. -/
theorem exists_data_of_isBoundaryGreenCarrierAtRadius
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) (C.centres n)).target →
    ∀ (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)))) (radius : ℝ),
      RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius
        e C hE S f G u (C.centres n) z radius →
      ∃ (D : PairedBoundaryGreen e C hE S f G n z)
        (data : Data e C hE S f G n z D),
        D.u = u ∧ data.radius = radius := by
  intro instMetric instContinuous instContDiff C hE S hS f G n z hz hzT
    u radius hfixed
  have hpublic : IsPoissonCarrierAtRadius
      e C hE S f G u (C.centres n) z radius :=
    isPoissonCarrierAtRadius_of_isBoundaryGreenCarrierAtRadius e hfixed
  have hordinary : IsPoissonCarrier e C hE S f G u := by
    change RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrier
      e C hE S f G u
    exact hfixed.to_isBoundaryGreenCarrier
  obtain ⟨D, hDu⟩ := exists_paired_boundary_green_of_carrier
    e C hE S f G u hordinary n z hzT hz
  have hpublicD : IsPoissonCarrierAtRadius
      e C hE S f G D.u (C.centres n) z radius := by
    rw [hDu]
    exact hpublic
  obtain ⟨data, hdata⟩ := exists_data_at_radius
    e g C hE S hS f G n z hz hzT D radius hpublicD
  exact ⟨D, data, hDu, hdata⟩

end SteklovLean.RiemannianPoissonHarmonicDifferenceGreen

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data

/-- info: 'SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_of_explicit_correction_and_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_of_explicit_correction_and_cutoff

/-- info: 'SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_at_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_at_radius

/-- info: 'SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_at_radius_of_explicit_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_at_radius_of_explicit_correction

/-- info: 'SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_of_isBoundaryGreenCarrierAtRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicDifferenceGreen.exists_data_of_isBoundaryGreenCarrierAtRadius
