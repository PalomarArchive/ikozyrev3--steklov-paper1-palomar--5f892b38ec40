module

public import SteklovLean.RiemannianPoissonBoundaryGreenBridge
public import SteklovLean.RiemannianPoissonGreenFormula
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceGreenCompactCutoff
public import SteklovLean.HalfSpaceGreenLinear
public import SteklovLean.HalfSpaceFluxCutoffSource

@[expose] public section

/-!
# A common inner cutoff for two boundary Green constructions

The intrinsic Poisson packet has an ambient cutoff equal to one near the
physical boundary point.  A correction Green packet supplies an open region
around the corresponding centered point.  This file constructs one smooth
compact multiplier supported where both conditions hold.
-/

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Topology Manifold

namespace SteklovLean.RiemannianPoissonCommonBoundaryGreen

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open BoundaryInteriorAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth compact multiplier and an open plateau around a centered point,
simultaneously subordinate to a prescribed correction region and to the
pullback of an ambient Poisson cutoff plateau. -/
structure CommonBoundaryCutoff
    (psi : E → ℝ) (T : E ≃ₜ CoordinatePlane)
    (z : E) (Ucorrection : Set CoordinatePlane) where
  eta : CoordinatePlane → ℝ
  eta_smooth : ContDiff ℝ ∞ eta
  eta_compact : HasCompactSupport eta
  eta_range : ∀ q, 0 ≤ eta q ∧ eta q ≤ 1 ∧ (eta q)^2 ≤ 1
  eta_support : tsupport eta ⊆ Ucorrection ∩
    {q | psi (T.symm q) = 1}
  psi_eventually_one : ∀ q ∈ tsupport eta,
    psi =ᶠ[𝓝 (T.symm q)] fun _ ↦ 1
  U : Set CoordinatePlane
  U_open : IsOpen U
  center_mem : T z ∈ U
  U_subset_correction : U ⊆ Ucorrection
  psi_one : ∀ q ∈ U, psi (T.symm q) = 1
  eta_one : ∀ q ∈ U, eta q = 1

/-- A neighborhood plateau at `z` and any open correction region containing
the centered point `T z` admit a common normalized smooth compact cutoff. -/
theorem exists_common_cutoff
    (psi : E → ℝ) (T : E ≃ₜ CoordinatePlane) (z : E)
    (hpsi : psi =ᶠ[𝓝 z] fun _ ↦ 1)
    (Ucorrection : Set CoordinatePlane) (hU : IsOpen Ucorrection)
    (hzU : T z ∈ Ucorrection) :
    Nonempty (CommonBoundaryCutoff psi T z Ucorrection) := by
  obtain ⟨P, hPone, hPopen, hzP⟩ := eventually_nhds_iff.mp hpsi
  let W := Ucorrection ∩ T.symm ⁻¹' P
  have hWopen : IsOpen W := hU.inter (hPopen.preimage T.symm.continuous)
  have hcenterW : T z ∈ W := by
    refine ⟨hzU, ?_⟩
    change T.symm (T z) ∈ P
    rw [T.symm_apply_apply]
    exact hzP
  obtain ⟨eta, _B, heta, hetac, hetaW, hetaone, hetarange, _hB, _hdeta⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := T z)) hWopen
        (singleton_subset_iff.mpr hcenterW)
  let U := interior {q | eta q = 1} ∩ W
  have hUopen : IsOpen U := isOpen_interior.inter hWopen
  have hcenterU : T z ∈ U := by
    refine ⟨mem_interior_iff_mem_nhds.mpr
      (hetaone (T z) (mem_singleton _)), hcenterW⟩
  have hUcorrection : U ⊆ Ucorrection := fun _ hq ↦ hq.2.1
  have hpsiU (q : CoordinatePlane) (hq : q ∈ U) :
      psi (T.symm q) = 1 := hPone _ hq.2.2
  have hetaU (q : CoordinatePlane) (hq : q ∈ U) : eta q = 1 :=
    show q ∈ {r | eta r = 1} from interior_subset hq.1
  have hetaSupport : tsupport eta ⊆ Ucorrection ∩
      {q | psi (T.symm q) = 1} := by
    intro q hq
    have hqW := hetaW hq
    exact ⟨hqW.1, hPone _ hqW.2⟩
  have hpsiSupport (q : CoordinatePlane) (hq : q ∈ tsupport eta) :
      psi =ᶠ[𝓝 (T.symm q)] fun _ ↦ 1 := by
    have hqP : T.symm q ∈ P := (hetaW hq).2
    filter_upwards [hPopen.mem_nhds hqP] with y hy
    exact hPone y hy
  exact ⟨{
    eta := eta
    eta_smooth := heta
    eta_compact := hetac
    eta_range := hetarange
    eta_support := hetaSupport
    psi_eventually_one := hpsiSupport
    U := U
    U_open := hUopen
    center_mem := hcenterU
    U_subset_correction := hUcorrection
    psi_one := hpsiU
    eta_one := hetaU
  }⟩

/-- The common cutoff may simultaneously be required to lie in one more
open validity region.  The returned object keeps the correction region as
its public parameter, while the two extra conclusions retain the stronger
support and plateau inclusions needed by a physical chart formula. -/
theorem exists_common_cutoff_with_region
    (psi : E → ℝ) (T : E ≃ₜ CoordinatePlane) (z : E)
    (hpsi : psi =ᶠ[𝓝 z] fun _ ↦ 1)
    (Ucorrection Uvalid : Set CoordinatePlane)
    (hUcorrection : IsOpen Ucorrection) (hUvalid : IsOpen Uvalid)
    (hzCorrection : T z ∈ Ucorrection) (hzValid : T z ∈ Uvalid) :
    ∃ R : CommonBoundaryCutoff psi T z Ucorrection,
      tsupport R.eta ⊆ Uvalid ∧ R.U ⊆ Uvalid := by
  obtain ⟨R⟩ := exists_common_cutoff psi T z hpsi
    (Ucorrection ∩ Uvalid) (hUcorrection.inter hUvalid)
      ⟨hzCorrection, hzValid⟩
  let R' : CommonBoundaryCutoff psi T z Ucorrection := {
    eta := R.eta
    eta_smooth := R.eta_smooth
    eta_compact := R.eta_compact
    eta_range := R.eta_range
    eta_support := fun q hq ↦
      ⟨(R.eta_support hq).1.1, (R.eta_support hq).2⟩
    psi_eventually_one := R.psi_eventually_one
    U := R.U
    U_open := R.U_open
    center_mem := R.center_mem
    U_subset_correction := fun q hq ↦ (R.U_subset_correction hq).1
    psi_one := R.psi_one
    eta_one := R.eta_one
  }
  exact ⟨R',
    fun q hq ↦ (R.eta_support hq).1.2,
    fun q hq ↦ (R.U_subset_correction hq).2⟩

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E]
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

/-- Specialization to the actual ambient cutoff retained by a paired Poisson
boundary packet.  A correction packet can pass its open field `U` and its
`center_mem_U` proof directly to this theorem. -/
theorem paired_common_cutoff
    {C : CountableChartCover (M := M)
      ((𝓡∂ 2).transContinuousLinearEquiv e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ}
    {G : ∀ p : M,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
      e C hE S f G n z)
    (Ucorrection : Set CoordinatePlane) (hU : IsOpen Ucorrection)
    (hzU : (AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z)) z ∈ Ucorrection) :
    Nonempty (CommonBoundaryCutoff D.psi
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)) z Ucorrection) :=
  exists_common_cutoff D.psi _ z D.psi_one Ucorrection hU hzU

/-- On the support of a common cutoff, the first coordinate class of the
retained raw Poisson carrier loses both its compact-buffer indicator and all
derivatives of the ambient cutoff.  What remains is the literal chart
reading of the raw covector field. -/
theorem CommonBoundaryCutoff.coordinateFirstClass_ae_raw_on_support
    {C : CountableChartCover (M := M)
      ((𝓡∂ 2).transContinuousLinearEquiv e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ}
    {G : ∀ p : M,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E} {Ucorrection : Set CoordinatePlane}
    (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
      e C hE S f G n z)
    (R : CommonBoundaryCutoff D.psi
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)) z Ucorrection)
    (vp : WeakW12Carrier.Carrier
      ((𝓡∂ 2).transContinuousLinearEquiv e)
        (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
        (FullChartAffineWeakJet.halfSpaceBasis e) (fun _ : M ↦ 1) 0)
    (hz : z ∈ frontier
      (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport R.eta →
        (WeakW12BoundaryCoordinates.coordinateFirstClass
          e (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (C.centres n) continuous_const (fun _ ↦ zero_lt_one)
              D.K_compact D.K_target D.psi D.psi_smooth z i vp :
                CoordinatePlane → ℝ) q =
          InvariantFieldChartLimits.gradientFieldChartReading
            ((𝓡∂ 2).transContinuousLinearEquiv e)
              (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
                (WeakW12Carrier.raw
                  ((𝓡∂ 2).transContinuousLinearEquiv e)
                    (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
                    (FullChartAffineWeakJet.halfSpaceBasis e) vp).2 i
              ((AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z)).symm q) := by
  intro i
  have hclass := WeakW12BoundaryCoordinates.coordinateFirstClass_ae
    e (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
      (C.centres n) continuous_const (fun _ ↦ zero_lt_one)
        D.K_compact D.K_target D.psi D.psi_smooth z i vp
  filter_upwards [ae_restrict_of_ae hclass,
    ae_restrict_mem measurableSet_upperHalfPlane] with q hq hqu
  intro hsupport
  rw [hq]
  let y := (AffineHaarWeakTransport.affine
    (FullChartAffineWeakJet.coordinateFrame e)
    (-FullChartAffineWeakJet.coordinateFrame e z)).symm q
  have hplateau := R.psi_eventually_one q hsupport
  have hpsi : D.psi y = 1 := hplateau.eq_of_nhds
  have hdpsi : fderiv ℝ D.psi y = 0 := by
    simpa using hplateau.fderiv_eq
  have hyr : y ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e) :=
    FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hqu
  have hyS : y ∈ tsupport D.psi := by
    apply subset_tsupport D.psi
    show D.psi y ≠ 0
    rw [hpsi]
    norm_num
  have hyK := D.support_range ⟨hyS, hyr⟩
  dsimp only [y] at hpsi hdpsi hyK ⊢
  simp only [Function.comp_apply, indicator_of_mem hyK, hpsi, one_mul,
    hdpsi, zero_apply, mul_zero, add_zero]

/-- Pairing the preceding Poisson reading with the correction packet's
stored first reading cancels the two raw covector fields and leaves the
physical harmonic covector. -/
theorem CommonBoundaryCutoff.poisson_sub_correction_first_ae
    {C : CountableChartCover (M := M)
      ((𝓡∂ 2).transContinuousLinearEquiv e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f fc : M → ℝ}
    {G Gc : ∀ p : M,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E} {rho : M → ℝ} {radius : ℝ}
    (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
      e C hE S f G n z)
    (vp : WeakW12Carrier.Carrier
      ((𝓡∂ 2).transContinuousLinearEquiv e)
        (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
        (FullChartAffineWeakJet.halfSpaceBasis e) (fun _ : M ↦ 1) 0)
    (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
      e (C.centres n) z S rho Gc
        (fun q ↦ fc ((extChartAt
          ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm q)))
        (fun i q ↦ InvariantFieldChartLimits.gradientFieldChartReading
          ((𝓡∂ 2).transContinuousLinearEquiv e)
            (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) Gc i
              ((AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z)).symm q))
        ((AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) z) radius)
    (R : CommonBoundaryCutoff D.psi
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)) z Qc.U)
    (poissonFirst : Fin 2 → CoordinatePlane → ℝ)
    (hz : z ∈ frontier
      (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hpoisson : ∀ i, poissonFirst i
      =ᵐ[volume.restrict upperHalfPlane]
        (WeakW12BoundaryCoordinates.coordinateFirstClass
          e (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (C.centres n) continuous_const (fun _ ↦ zero_lt_one)
              D.K_compact D.K_target D.psi D.psi_smooth z i vp :
                CoordinatePlane → ℝ))
    (hG : G = (WeakW12Carrier.raw
      ((𝓡∂ 2).transContinuousLinearEquiv e)
        (FullChartAffineWeakJet.halfSpaceBasis e).addHaar
        (FullChartAffineWeakJet.halfSpaceBasis e) vp).2 - Gc) :
    ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport R.eta →
        poissonFirst i q -
            LocalWeakSecondCutoff.first Qc.χ
              (fun x ↦ fc ((extChartAt
                ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm
                  ((AffineHaarWeakTransport.affine
                    (FullChartAffineWeakJet.coordinateFrame e)
                    (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)))
              (fun x ↦ InvariantFieldChartLimits.gradientFieldChartReading
                ((𝓡∂ 2).transContinuousLinearEquiv e)
                  (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
                    Gc i ((AffineHaarWeakTransport.affine
                      (FullChartAffineWeakJet.coordinateFrame e)
                      (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
              (coordinateAxis i) q =
          InvariantFieldChartLimits.gradientFieldChartReading
            ((𝓡∂ 2).transContinuousLinearEquiv e)
              (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) G i
                ((AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)).symm q) := by
  have hraw := CommonBoundaryCutoff.coordinateFirstClass_ae_raw_on_support
    e D R vp hz
  intro i
  filter_upwards [hpoisson i, hraw i,
    ae_restrict_mem measurableSet_upperHalfPlane] with q hp hr hqu
  intro hsupport
  rw [hp, hr hsupport]
  rw [Qc.first_reading q ⟨(R.eta_support hsupport).1, hqu⟩ i]
  rw [hG]
  simp only [Pi.sub_apply, ContinuousLinearMap.sub_apply,
    InvariantFieldChartLimits.gradientFieldChartReading]

omit [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)] in
/-- The intrinsic Green packet of the retained Poisson carrier satisfies a
sourced Green formula with the common multiplier as coefficient cutoff.
The validity region is kept explicit: this is what lets a later construction
choose the multiplier simultaneously inside the correction plateau and an
actual ambient coordinate domain. -/
theorem CommonBoundaryCutoff.poisson_formula
    (g : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) p)) :
    let _ : RiemannianBundle
        (fun p : M ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle
        ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
        (fun p : M ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure
      ((𝓡∂ 2).transContinuousLinearEquiv e)
      (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
      (RiemannianFullChartAffineWeakJet.halfSpaceBasis e)
    ∀ (S : Set M), IsCompact S → ∀ rho : M → ℝ,
      MemLp rho 2 (dA.restrict S) →
    ∀ (C : CountableChartCover (M := M)
        ((𝓡∂ 2).transContinuousLinearEquiv e))
      (hE : Module.finrank ℝ E = 2) (f : M → ℝ)
      (G : ∀ p : M,
        TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)) →
    ∀ (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
        e C hE S f G n z)
      (vp : WeakW12Carrier.Carrier
        ((𝓡∂ 2).transContinuousLinearEquiv e)
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) (fun _ : M ↦ 1) 0),
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e dA S rho
        (WeakW12Carrier.raw
          ((𝓡∂ 2).transContinuousLinearEquiv e)
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) vp).2 →
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
            (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
              n D.K_compact D.K_target D.psi D.psi_smooth z D.u).2.1 i :
            CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
                (C.centres n) continuous_const (fun _ ↦ zero_lt_one)
                  D.K_compact D.K_target D.psi D.psi_smooth z i vp :
                    CoordinatePlane → ℝ)) →
    ∀ (Ucorrection Uvalid : Set CoordinatePlane)
      (R : CommonBoundaryCutoff D.psi
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) z Ucorrection),
      IsOpen Uvalid → tsupport R.eta ⊆ Uvalid → R.U ⊆ Uvalid →
      (∀ y ∈ range ((𝓡∂ 2).transContinuousLinearEquiv e),
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) y ∈ Uvalid →
        y ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres n)).target) →
      let v := RiemannianFullChartBoundaryDensity.coordinateValue
        e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
          (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
            n (K := D.K) D.psi z D.u
      let jet := RiemannianFullChartAffineWeakJet.coordinateJet
        e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
          (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
            n D.K_compact D.K_target D.psi D.psi_smooth z D.u
      let J := fun i ↦ (jet.2.1 i : CoordinatePlane → ℝ)
      let H := fun i j ↦ (jet.2.2 i j : CoordinatePlane → ℝ)
      let K := tsupport R.eta ∩ upperHalfPlane
      let A := fun i j x ↦ R.eta x * RiemannianChartFlux.fluxCoeff
        ((𝓡∂ 2).transContinuousLinearEquiv e)
          (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) i j
            ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
              (C.centres n)).symm
                ((AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
      let rawSource := fun x ↦ RiemannianChartArea.area
        ((𝓡∂ 2).transContinuousLinearEquiv e)
          (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
            ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
              (C.centres n)).symm
                ((AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)) *
        (S.indicator rho)
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
            (C.centres n)).symm
              ((AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
      let source := K.indicator (fun x ↦ R.eta x * rawSource x)
      (∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane) ∧
      (∀ i j, HasCompactSupport (A i j)) ∧
      MemLp source 2 (volume.restrict upperHalfPlane) ∧
      (∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ R.U →
        HalfSpaceLocalFluxDivergence.divergence A J H x = -source x) ∧
      ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ R.U →
        (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x
          ∂(volume.restrict upperHalfPlane)) =
          (∫ t, (- (∑ j, A 0 j (boundaryPoint t) *
            (D.poissonGreen).firstTrace j t)) *
              φ (boundaryPoint t)) +
            ∫ x, source x * φ x ∂(volume.restrict upperHalfPlane) := by
  intro instMetric instContinuous instContDiff dA S hS rho hRho C hE f G n z hz
    D vp hphys hfirst Ucorrection Uvalid R hUvalid hsupport hRvalid hchart
  let Q := D.poissonGreen
  have htarget (x : CoordinatePlane) (hx : x ∈ Uvalid ∩ upperHalfPlane) :
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)).symm x ∈
          (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
            (C.centres n)).target := by
    apply hchart _
    · exact FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2
    · simpa only [Homeomorph.apply_symm_apply] using hx.1
  have hraw := R.coordinateFirstClass_ae_raw_on_support e D vp hz
  have hread : ∀ i, ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ R.U →
      (RiemannianFullChartAffineWeakJet.coordinateJet
        e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
          (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
            n D.K_compact D.K_target D.psi D.psi_smooth z D.u).2.1 i x =
        InvariantFieldChartLimits.gradientFieldChartReading
          ((𝓡∂ 2).transContinuousLinearEquiv e)
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
              (WeakW12Carrier.raw
                ((𝓡∂ 2).transContinuousLinearEquiv e)
                  (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
                  (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) vp).2 i
                ((AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)).symm x) := by
    intro i
    filter_upwards [hfirst i, hraw i] with x hxi hxr
    intro hxU
    rw [hxi]
    apply hxr
    apply subset_tsupport R.eta
    exact Function.mem_support.mpr (by rw [R.eta_one x hxU]; norm_num)
  have hformula := RiemannianPoissonGreenFormula.of_physical_solution
    (E := E) (M := M) e g S hS rho (C.centres n) z hz hRho
      (WeakW12Carrier.raw
        ((𝓡∂ 2).transContinuousLinearEquiv e)
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) vp).2 hphys
      (Q := Q) (W := Uvalid) (O := R.U) hUvalid R.U_open hRvalid
        htarget R.eta R.eta_smooth R.eta_compact hsupport R.eta_one hread
  let K := tsupport R.eta ∩ upperHalfPlane
  have hK : IsCompact K :=
    R.eta_compact.inter_right HalfSpaceWithinGreen.isClosed_upper
  have hKT : (AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z)).symm '' K ⊆
        (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres n)).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact htarget x ⟨hsupport hx.1, hx.2⟩
  let rawSource := fun x ↦ RiemannianChartArea.area
    ((𝓡∂ 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)) *
      (S.indicator rho)
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  have hrawSource : MemLp rawSource 2 (volume.restrict K) :=
    RiemannianCenteredLoadL2.on_compact e hS hRho (C.centres n) z hK hKT
  have hsourceLocal : MemLp (fun x ↦ R.eta x * rawSource x) 2
      (volume.restrict K) :=
    WeakDeriv.memLp_mul_continuous_restrict_compact
      hrawSource hK R.eta_smooth.continuous
  have hsourceVolume : MemLp
      (K.indicator (fun x ↦ R.eta x * rawSource x)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hsourceLocal
  have hsource : MemLp
      (K.indicator (fun x ↦ R.eta x * rawSource x)) 2
        (volume.restrict upperHalfPlane) :=
    hsourceVolume.restrict upperHalfPlane
  let A := fun i j x ↦ R.eta x * RiemannianChartFlux.fluxCoeff
    ((𝓡∂ 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) i j
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    RiemannianRobinGreenLocalization.coefficient_regular
      e (C.centres n) z hUvalid htarget R.eta R.eta_smooth hsupport i j
  have hAc (i j : Fin 2) : HasCompactSupport (A i j) :=
    R.eta_compact.mul_right
  exact ⟨hA, hAc, hsource,
    by simpa only [Q, K, A, rawSource] using hformula.2⟩

/-- Coefficient cutoffs which are both one on the support of a smooth test
give the same bulk Green integral. -/
private theorem bulk_integral_cutoff_congr
    (a₁ a₂ : CoordinatePlane → ℝ)
    (coeff : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ)
    (U : Set CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφU : tsupport φ ⊆ U)
    (ha₁ : ∀ x ∈ U, a₁ x = 1) (ha₂ : ∀ x ∈ U, a₂ x = 1) :
    (∫ x, ∑ i, ∑ j, (a₁ x * coeff i j x) * J j x *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      ∫ x, ∑ i, ∑ j, (a₂ x * coeff i j x) * J j x *
        withinPartial φ i x ∂(volume.restrict upperHalfPlane) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  by_cases hxs : x ∈ tsupport φ
  · rw [ha₁ x (hφU hxs), ha₂ x (hφU hxs)]
  · have hd (i : Fin 2) : withinPartial φ i x = 0 := by
      unfold withinPartial
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_upper x hx)
        (hφ.differentiable (by norm_num)).differentiableAt]
      rw [fderiv_of_notMem_tsupport ℝ hxs, zero_apply]
    simp only [hd, mul_zero, Finset.sum_const_zero]

/-- The same plateau observation identifies the boundary terms of two
coefficient cutoffs. -/
private theorem boundary_integral_cutoff_congr
    (a₁ a₂ : CoordinatePlane → ℝ)
    (coeff : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (trace : Fin 2 → ℝ → ℝ)
    (U : Set CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφU : tsupport φ ⊆ U)
    (ha₁ : ∀ x ∈ U, a₁ x = 1) (ha₂ : ∀ x ∈ U, a₂ x = 1) :
    (∫ t, (- (∑ j, (a₁ (boundaryPoint t) * coeff 0 j (boundaryPoint t)) *
        trace j t)) * φ (boundaryPoint t)) =
      ∫ t, (- (∑ j, (a₂ (boundaryPoint t) * coeff 0 j (boundaryPoint t)) *
        trace j t)) * φ (boundaryPoint t) := by
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases hzero : φ (boundaryPoint t) = 0
  · simp only [hzero, mul_zero]
  · have hs : boundaryPoint t ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr hzero)
    rw [ha₁ _ (hφU hs), ha₂ _ (hφU hs)]

/-- Indicator-localized source terms agree after multiplication by a test
supported where both cutoffs are one. -/
private theorem source_integral_cutoff_congr
    (a₁ a₂ rawSource : CoordinatePlane → ℝ)
    (U : Set CoordinatePlane) (φ : CoordinatePlane → ℝ)
    (hφU : tsupport φ ⊆ U)
    (ha₁ : ∀ x ∈ U, a₁ x = 1) (ha₂ : ∀ x ∈ U, a₂ x = 1) :
    (∫ x, ((tsupport a₁ ∩ upperHalfPlane).indicator
        (fun y ↦ a₁ y * rawSource y)) x * φ x
          ∂(volume.restrict upperHalfPlane)) =
      ∫ x, ((tsupport a₂ ∩ upperHalfPlane).indicator
        (fun y ↦ a₂ y * rawSource y)) x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  by_cases hzero : φ x = 0
  · simp only [hzero, mul_zero]
  · have hs : x ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.mpr hzero)
    have hU := hφU hs
    have ha₁x := ha₁ x hU
    have ha₂x := ha₂ x hU
    have hs₁ : x ∈ tsupport a₁ :=
      subset_tsupport a₁ (Function.mem_support.mpr (by rw [ha₁x]; norm_num))
    have hs₂ : x ∈ tsupport a₂ :=
      subset_tsupport a₂ (Function.mem_support.mpr (by rw [ha₂x]; norm_num))
    rw [indicator_of_mem (s := tsupport a₁ ∩ upperHalfPlane) ⟨hs₁, hx⟩,
      indicator_of_mem (s := tsupport a₂ ∩ upperHalfPlane) ⟨hs₂, hx⟩]
    rw [ha₁x, ha₂x]

/-- The correction Green formula can be rewritten with the common cutoff.
This puts its coefficient and source terms in exactly the same normalization
as `poisson_formula`, while retaining the correction packet's own trace. -/
theorem CommonBoundaryCutoff.correction_formula
    {c : M} {z : E} {S : Set M} {rho : M → ℝ}
    {Gc : ∀ p : M,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {radius : ℝ}
    (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
      e c z S rho Gc v J z₀ radius)
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Qc.U)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ R.U) :
    let q := fun i ↦ LocalWeakSecondCutoff.first Qc.χ v (J i) (coordinateAxis i)
    let K := tsupport R.eta ∩ upperHalfPlane
    let A := fun i j x ↦ R.eta x * RiemannianChartFlux.fluxCoeff
      ((𝓡∂ 2).transContinuousLinearEquiv e)
        (FullChartAffineWeakJet.halfSpaceBasis e) c i j
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
    let rawSource := fun x ↦ RiemannianChartArea.area
      ((𝓡∂ 2).transContinuousLinearEquiv e)
        (FullChartAffineWeakJet.halfSpaceBasis e) c
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)) *
        (S.indicator rho)
          ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
    let source := K.indicator (fun x ↦ R.eta x * rawSource x)
    (∫ x, ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x
      ∂(volume.restrict upperHalfPlane)) =
      (∫ t, (- (∑ j, A 0 j (boundaryPoint t) * Qc.Q.firstTrace j t)) *
        φ (boundaryPoint t)) +
        ∫ x, source x * φ x ∂(volume.restrict upperHalfPlane) := by
  have hformula := Qc.formula
  dsimp only at hformula
  have hbase := hformula.2 φ hφ hφc
    (hφU.trans R.U_subset_correction)
  dsimp only at hbase ⊢
  let coeff := fun i j x ↦ RiemannianChartFlux.fluxCoeff
    ((𝓡∂ 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) c i j
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
          ((AffineHaarWeakTransport.affine
            (FullChartAffineWeakJet.coordinateFrame e)
            (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  let rawSource := fun x ↦ RiemannianChartArea.area
    ((𝓡∂ 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) c
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
          ((AffineHaarWeakTransport.affine
            (FullChartAffineWeakJet.coordinateFrame e)
            (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)) *
      (S.indicator rho)
        ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm
          ((AffineHaarWeakTransport.affine
            (FullChartAffineWeakJet.coordinateFrame e)
            (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  have ha (x : CoordinatePlane) (hx : x ∈ R.U) : Qc.a x = 1 :=
    Qc.a_one x (R.U_subset_correction hx)
  have hbulk := bulk_integral_cutoff_congr Qc.a R.eta coeff
    (fun i ↦ LocalWeakSecondCutoff.first Qc.χ v (J i) (coordinateAxis i))
      R.U φ hφ hφU ha R.eta_one
  have hboundary := boundary_integral_cutoff_congr Qc.a R.eta coeff
    Qc.Q.firstTrace R.U φ hφU ha R.eta_one
  have hsource := source_integral_cutoff_congr Qc.a R.eta rawSource
    R.U φ hφU ha R.eta_one
  change (∫ x, ∑ i, ∑ j,
      (R.eta x * coeff i j x) *
        LocalWeakSecondCutoff.first Qc.χ v (J j) (coordinateAxis j) x *
          withinPartial φ i x ∂(volume.restrict upperHalfPlane)) = _
  rw [← hbulk, hbase, hboundary, hsource]

open HalfSpaceGreenMultiplier

variable {f₁ f₂ : CoordinatePlane → ℝ}
  {J₁ J₂ : Fin 2 → CoordinatePlane → ℝ}
  {H₁ H₂ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- A genuine weak `W²,²` packet whose metric flux is source-free on
an open boundary neighborhood, together with its Green identity for compact
`C¹` tests there. -/
def HasSourceFreeGreen {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (U : Set CoordinatePlane) : Prop :=
  (∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U →
    HalfSpaceLocalFluxDivergence.divergence A J H x = 0) ∧
  ∀ φ : CoordinatePlane → ℝ, ContDiffOn ℝ 1 φ upperHalfPlane →
    HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x
      ∂(volume.restrict upperHalfPlane)) =
      ∫ t, (- (∑ j, A 0 j (boundaryPoint t) * Q.firstTrace j t)) *
        φ (boundaryPoint t)

/-- Restrict the open region on which a source-free packet is read. -/
theorem HasSourceFreeGreen.mono
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U V : Set CoordinatePlane} (h : HasSourceFreeGreen Q A U)
    (hVU : V ⊆ U) : HasSourceFreeGreen Q A V := by
  refine ⟨h.1.mono (fun x hx hxV ↦ hx (hVU hxV)), ?_⟩
  intro φ hφ hφc hφV
  exact h.2 φ hφ hφc (hφV.trans hVU)

/-- A source-free Green packet on an open neighborhood admits a compact
localization which is identically one near every point of a prescribed
compact subset.  Its new full divergence is the cutoff commutator and is
bounded using only the original value and first-order masses; no Hessian
norm enters the estimate. -/
theorem HasSourceFreeGreen.exists_compact_localization_on
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hgreen : HasSourceFreeGreen Q A U)
    (hU : IsOpen U)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (a : CoordinatePlane → ℝ) (C : ℝ),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U ∧
      (∀ x ∈ K, a =ᶠ[𝓝 x] fun _ ↦ 1) ∧ 0 ≤ C ∧
      Nonempty (UpperGreenW22Data
        (HalfSpaceGreenMultiplier.mulValue a f)
        (HalfSpaceGreenMultiplier.mulFirst a f J)
        (HalfSpaceGreenMultiplier.mulSecond a f J H)) ∧
      tsupport (HalfSpaceGreenMultiplier.mulValue a f) ⊆ tsupport a ∧
      (∀ i, tsupport (HalfSpaceGreenMultiplier.mulFirst a f J i) ⊆ tsupport a) ∧
      (∀ i j, tsupport (HalfSpaceGreenMultiplier.mulSecond a f J H i j) ⊆
        tsupport a) ∧
      MemLp (HalfSpaceLocalFluxDivergence.divergence A
        (HalfSpaceGreenMultiplier.mulFirst a f J)
        (HalfSpaceGreenMultiplier.mulSecond a f J H)) 2
          (volume.restrict upperHalfPlane) ∧
      (∫ x, (HalfSpaceLocalFluxDivergence.divergence A
          (HalfSpaceGreenMultiplier.mulFirst a f J)
          (HalfSpaceGreenMultiplier.mulSecond a f J H) x) ^ 2
            ∂(volume.restrict upperHalfPlane)) ≤
        C * ((∫ x in tsupport a, (f x) ^ 2
              ∂(volume.restrict upperHalfPlane)) +
          ∑ i, ∫ x in tsupport a, (J i x) ^ 2
              ∂(volume.restrict upperHalfPlane)) := by
  obtain ⟨a, _D, ha, hac, haU, haone, _harange, _hD, _hderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hU hKU
  obtain ⟨C, hC, hbound⟩ :=
    HalfSpaceFluxCutoffSource.exists_uniform_bound A hA a ha hac
  obtain ⟨hvalueSupport, hfirstSupport, hsecondSupport⟩ :=
    HalfSpaceGreenCompactCutoff.support a f J H
  obtain ⟨hsource, hsourceBound⟩ := hbound f J H
    Q.value_memLp Q.first_memLp U haU hgreen.1
  exact ⟨a, C, ha, hac, haU, haone, hC,
    ⟨HalfSpaceGreenCompactCutoff.of_compact Q a ha hac⟩,
    hvalueSupport, hfirstSupport, hsecondSupport, hsource, hsourceBound⟩

/-- A source-free Green packet on an open neighborhood admits a compact
localization there.  Its new full divergence is the cutoff commutator and
is bounded using only the original value and first-order masses; no Hessian
norm enters the estimate. -/
theorem HasSourceFreeGreen.exists_compact_localization
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hgreen : HasSourceFreeGreen Q A U)
    (hU : IsOpen U)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    {x₀ : CoordinatePlane} (hx₀ : x₀ ∈ U) :
    ∃ (a : CoordinatePlane → ℝ) (C : ℝ),
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U ∧
      (a =ᶠ[𝓝 x₀] fun _ ↦ 1) ∧ 0 ≤ C ∧
      Nonempty (UpperGreenW22Data
        (HalfSpaceGreenMultiplier.mulValue a f)
        (HalfSpaceGreenMultiplier.mulFirst a f J)
        (HalfSpaceGreenMultiplier.mulSecond a f J H)) ∧
      tsupport (HalfSpaceGreenMultiplier.mulValue a f) ⊆ tsupport a ∧
      (∀ i, tsupport (HalfSpaceGreenMultiplier.mulFirst a f J i) ⊆ tsupport a) ∧
      (∀ i j, tsupport (HalfSpaceGreenMultiplier.mulSecond a f J H i j) ⊆
        tsupport a) ∧
      MemLp (HalfSpaceLocalFluxDivergence.divergence A
        (HalfSpaceGreenMultiplier.mulFirst a f J)
        (HalfSpaceGreenMultiplier.mulSecond a f J H)) 2
          (volume.restrict upperHalfPlane) ∧
      (∫ x, (HalfSpaceLocalFluxDivergence.divergence A
          (HalfSpaceGreenMultiplier.mulFirst a f J)
          (HalfSpaceGreenMultiplier.mulSecond a f J H) x) ^ 2
            ∂(volume.restrict upperHalfPlane)) ≤
        C * ((∫ x in tsupport a, (f x) ^ 2
              ∂(volume.restrict upperHalfPlane)) +
          ∑ i, ∫ x in tsupport a, (J i x) ^ 2
              ∂(volume.restrict upperHalfPlane)) := by
  obtain ⟨a, _D, ha, hac, haU, haone, _harange, _hD, _hderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := x₀))
      hU (singleton_subset_iff.mpr hx₀)
  obtain ⟨C, hC, hbound⟩ :=
    HalfSpaceFluxCutoffSource.exists_uniform_bound A hA a ha hac
  obtain ⟨hvalueSupport, hfirstSupport, hsecondSupport⟩ :=
    HalfSpaceGreenCompactCutoff.support a f J H
  obtain ⟨hsource, hsourceBound⟩ := hbound f J H
    Q.value_memLp Q.first_memLp U haU hgreen.1
  exact ⟨a, C, ha, hac, haU, haone x₀ (mem_singleton x₀), hC,
    ⟨HalfSpaceGreenCompactCutoff.of_compact Q a ha hac⟩,
    hvalueSupport, hfirstSupport, hsecondSupport, hsource, hsourceBound⟩

/-- Named form of the compact localization output, convenient for retaining
the exact localized Green witness through later coordinate normalization. -/
structure CompactLocalization
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (U : Set CoordinatePlane) (x₀ : CoordinatePlane) where
  a : CoordinatePlane → ℝ
  C : ℝ
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  support_region : tsupport a ⊆ U
  one_near : a =ᶠ[𝓝 x₀] fun _ ↦ 1
  constant_nonneg : 0 ≤ C
  packet : UpperGreenW22Data
    (HalfSpaceGreenMultiplier.mulValue a f)
    (HalfSpaceGreenMultiplier.mulFirst a f J)
    (HalfSpaceGreenMultiplier.mulSecond a f J H)
  packet_eq : packet = HalfSpaceGreenCompactCutoff.of_compact Q a smooth compact
  value_support : tsupport (HalfSpaceGreenMultiplier.mulValue a f) ⊆ tsupport a
  first_support : ∀ i,
    tsupport (HalfSpaceGreenMultiplier.mulFirst a f J i) ⊆ tsupport a
  second_support : ∀ i j,
    tsupport (HalfSpaceGreenMultiplier.mulSecond a f J H i j) ⊆ tsupport a
  source_mem : MemLp (HalfSpaceLocalFluxDivergence.divergence A
    (HalfSpaceGreenMultiplier.mulFirst a f J)
    (HalfSpaceGreenMultiplier.mulSecond a f J H)) 2
      (volume.restrict upperHalfPlane)
  source_bound :
    (∫ x, (HalfSpaceLocalFluxDivergence.divergence A
      (HalfSpaceGreenMultiplier.mulFirst a f J)
      (HalfSpaceGreenMultiplier.mulSecond a f J H) x) ^ 2
        ∂(volume.restrict upperHalfPlane)) ≤
      C * ((∫ x in tsupport a, (f x) ^ 2
            ∂(volume.restrict upperHalfPlane)) +
        ∑ i, ∫ x in tsupport a, (J i x) ^ 2
          ∂(volume.restrict upperHalfPlane))

/-- Fixing the coefficient field and cutoff fixes one source constant before
the Green packet.  Every source-free packet on a region containing the same
cutoff support then receives a `CompactLocalization` with literally that
cutoff and constant.  This is the quantifier order needed for uniform finite
Rellich families. -/
theorem exists_uniform_compactLocalization_of_cutoff
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : CoordinatePlane → ℝ}
        {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
        (Q : UpperGreenW22Data f J H) {U : Set CoordinatePlane}
        {x₀ : CoordinatePlane},
        HasSourceFreeGreen Q A U → tsupport a ⊆ U →
        a =ᶠ[𝓝 x₀] (fun _ ↦ 1) →
        ∃ L : CompactLocalization Q A U x₀, L.a = a ∧ L.C = C := by
  obtain ⟨C, hC, hbound⟩ :=
    HalfSpaceFluxCutoffSource.exists_uniform_bound A hA a ha hac
  refine ⟨C, hC, ?_⟩
  intro f J H Q U x₀ hgreen haU haone
  obtain ⟨hvalueSupport, hfirstSupport, hsecondSupport⟩ :=
    HalfSpaceGreenCompactCutoff.support a f J H
  obtain ⟨hsource, hsourceBound⟩ := hbound f J H
    Q.value_memLp Q.first_memLp U haU hgreen.1
  let L : CompactLocalization Q A U x₀ := {
    a := a
    C := C
    smooth := ha
    compact := hac
    support_region := haU
    one_near := haone
    constant_nonneg := hC
    packet := HalfSpaceGreenCompactCutoff.of_compact Q a ha hac
    packet_eq := rfl
    value_support := hvalueSupport
    first_support := hfirstSupport
    second_support := hsecondSupport
    source_mem := hsource
    source_bound := hsourceBound
  }
  exact ⟨L, rfl, rfl⟩

/-- A finite geometric family of coefficient fields and cutoffs admits all
source constants simultaneously before any member of the later Green-packet
family is supplied. -/
theorem exists_uniform_compactLocalization_family_of_cutoff
    {r : ℕ}
    (A : Fin r → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ k i j, ContDiffOn ℝ 1 (A k i j) upperHalfPlane)
    (a : Fin r → CoordinatePlane → ℝ)
    (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hac : ∀ k, HasCompactSupport (a k)) :
    ∃ C : Fin r → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ k {f : CoordinatePlane → ℝ}
        {J : Fin 2 → CoordinatePlane → ℝ}
        {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
        (Q : UpperGreenW22Data f J H) {U : Set CoordinatePlane}
        {x₀ : CoordinatePlane},
        HasSourceFreeGreen Q (A k) U → tsupport (a k) ⊆ U →
        a k =ᶠ[𝓝 x₀] (fun _ ↦ 1) →
        ∃ L : CompactLocalization Q (A k) U x₀,
          L.a = a k ∧ L.C = C k := by
  choose C hC hlocalize using fun k ↦
    exists_uniform_compactLocalization_of_cutoff
      (A k) (hA k) (a k) (ha k) (hac k)
  exact ⟨C, hC, hlocalize⟩

namespace CompactLocalization

/-- The retained Green packet is the actual cutoff packet, rather than an
unrelated witness with the same interior fields.  Keeping this identity in
the interface is essential when later arguments read its boundary traces. -/
theorem packet_eq_of_compact
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) :
    L.packet = HalfSpaceGreenCompactCutoff.of_compact Q L.a L.smooth L.compact :=
  L.packet_eq

/-- Exact value-trace reading of a retained compact localization. -/
theorem packet_valueTrace
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) (t : ℝ) :
    L.packet.valueTrace t = L.a (boundaryPoint t) * Q.valueTrace t := by
  rw [L.packet_eq]
  rfl

/-- Exact first-trace product rule of a retained compact localization. -/
theorem packet_firstTrace
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) (i : Fin 2) (t : ℝ) :
    L.packet.firstTrace i t =
      L.a (boundaryPoint t) * Q.firstTrace i t +
        fderiv ℝ L.a (boundaryPoint t) (coordinateAxis i) * Q.valueTrace t := by
  rw [L.packet_eq]
  rfl

/-- The unlocalized value field from which a compact localization was built. -/
abbrev originalValue
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (_L : CompactLocalization Q A U x₀) : CoordinatePlane → ℝ := f

/-- The unlocalized first field from which a compact localization was built. -/
abbrev originalFirst
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (_L : CompactLocalization Q A U x₀) : Fin 2 → CoordinatePlane → ℝ := J

/-- The unlocalized second field from which a compact localization was built. -/
abbrev originalSecond
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (_L : CompactLocalization Q A U x₀) :
      Fin 2 → Fin 2 → CoordinatePlane → ℝ := H

/-- The value field carried by a retained compact localization. -/
abbrev value
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) : CoordinatePlane → ℝ :=
  HalfSpaceGreenMultiplier.mulValue L.a f

/-- The first field carried by a retained compact localization. -/
abbrev first
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) : Fin 2 → CoordinatePlane → ℝ :=
  HalfSpaceGreenMultiplier.mulFirst L.a f J

/-- The ordered second field carried by a retained compact localization. -/
abbrev second
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {Q : UpperGreenW22Data f J H}
    {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {x₀ : CoordinatePlane}
    (L : CompactLocalization Q A U x₀) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  HalfSpaceGreenMultiplier.mulSecond L.a f J H

end CompactLocalization

/-- Package `exists_compact_localization` as one retained object. -/
theorem HasSourceFreeGreen.exists_compactLocalization
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hgreen : HasSourceFreeGreen Q A U)
    (hU : IsOpen U)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    {x₀ : CoordinatePlane} (hx₀ : x₀ ∈ U) :
    Nonempty (CompactLocalization Q A U x₀) := by
  obtain ⟨a, C, ha, hac, haU, haone, hC, _hpacket,
    hvalueSupport, hfirstSupport, hsecondSupport, hsource, hsourceBound⟩ :=
    hgreen.exists_compact_localization Q A hU hA hx₀
  exact ⟨{
    a := a
    C := C
    smooth := ha
    compact := hac
    support_region := haU
    one_near := haone
    constant_nonneg := hC
    packet := HalfSpaceGreenCompactCutoff.of_compact Q a ha hac
    packet_eq := rfl
    value_support := hvalueSupport
    first_support := hfirstSupport
    second_support := hsecondSupport
    source_mem := hsource
    source_bound := hsourceBound
  }⟩

/-- Package a compact localization which is identically one near every
point of a prescribed compact set.  The distinguished point only anchors
the retained `CompactLocalization`; its whole compact plateau is returned. -/
theorem HasSourceFreeGreen.exists_compactLocalization_on
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hgreen : HasSourceFreeGreen Q A U)
    (hU : IsOpen U)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ U)
    {x₀ : CoordinatePlane} (hx₀ : x₀ ∈ K) :
    ∃ L : CompactLocalization Q A U x₀,
      ∀ x ∈ K, L.a =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨a, C, ha, hac, haU, haone, hC, _hpacket,
    hvalueSupport, hfirstSupport, hsecondSupport, hsource, hsourceBound⟩ :=
    hgreen.exists_compact_localization_on Q A hU hA hK hKU
  let L : CompactLocalization Q A U x₀ := {
    a := a
    C := C
    smooth := ha
    compact := hac
    support_region := haU
    one_near := haone x₀ hx₀
    constant_nonneg := hC
    packet := HalfSpaceGreenCompactCutoff.of_compact Q a ha hac
    packet_eq := rfl
    value_support := hvalueSupport
    first_support := hfirstSupport
    second_support := hsecondSupport
    source_mem := hsource
    source_bound := hsourceBound
  }
  exact ⟨L, haone⟩

/-- If two genuine Green packets have the same localized source, their
difference has zero flux divergence and the corresponding source-free Green
formula.  The second divergence is recovered from its full Green formula,
so no subtraction of conditionally defined integrals is used. -/
theorem same_source_sub_green
    (Q₁ : UpperGreenW22Data f₁ J₁ H₁)
    (Q₂ : UpperGreenW22Data f₂ J₂ H₂)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (source : CoordinatePlane → ℝ) (U : Set CoordinatePlane)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (hsource : MemLp source 2 (volume.restrict upperHalfPlane))
    (hU : IsOpen U)
    (hdiv₁ : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U →
      HalfSpaceLocalFluxDivergence.divergence A J₁ H₁ x = -source x)
    (hgreen₂ : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J₂ j x * withinPartial φ i x
        ∂(volume.restrict upperHalfPlane)) =
        (∫ t, (- (∑ j, A 0 j (boundaryPoint t) * Q₂.firstTrace j t)) *
          φ (boundaryPoint t)) +
          ∫ x, source x * φ x ∂(volume.restrict upperHalfPlane)) :
    HasSourceFreeGreen
      (HalfSpaceGreenLinear.UpperGreenW22Data.sub Q₁ Q₂) A U := by
  let Q := HalfSpaceGreenLinear.UpperGreenW22Data.sub Q₁ Q₂
  change HasSourceFreeGreen Q A U
  unfold HasSourceFreeGreen
  have hdiv₂ := HalfSpaceLocalFluxDivergence.of_green_formula
    Q₂ A hA hAc source hsource hU hgreen₂
  have hlinear (x : CoordinatePlane) :
      HalfSpaceLocalFluxDivergence.divergence A (J₁ - J₂) (H₁ - H₂) x =
        HalfSpaceLocalFluxDivergence.divergence A J₁ H₁ x -
          HalfSpaceLocalFluxDivergence.divergence A J₂ H₂ x := by
    simp only [HalfSpaceLocalFluxDivergence.divergence, Pi.sub_apply,
      Fin.sum_univ_two]
    ring
  have hdiv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U →
      HalfSpaceLocalFluxDivergence.divergence A (J₁ - J₂) (H₁ - H₂) x = 0 := by
    filter_upwards [hdiv₁, hdiv₂] with x hx₁ hx₂
    intro hxU
    rw [hlinear, hx₁ hxU, hx₂ hxU]
    ring
  refine ⟨hdiv, ?_⟩
  intro φ hφ hφc hφU
  have hdiv' : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U →
      HalfSpaceLocalFluxDivergence.divergence A (J₁ - J₂) (H₁ - H₂) x =
        -(fun _ : CoordinatePlane ↦ (0 : ℝ)) x := by
    filter_upwards [hdiv] with x hx
    intro hxU
    simpa using hx hxU
  have hg := HalfSpaceLocalFluxDivergence.green_of_divergence
    Q A hA (fun _ ↦ 0) hdiv' hφ hφc hφU
  simpa only [Q, zero_mul, integral_zero, add_zero] using hg

omit [RiemannianBundle
    (fun p : M ↦ TangentSpace ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p)] in
/-- The paired intrinsic Poisson packet and its zero-boundary correction
produce an actual source-free Green packet on every common chart-valid
plateau.  This is the local harmonic packet needed by the Rellich route. -/
theorem CommonBoundaryCutoff.harmonic_difference_green
    (g : ContMDiffRiemannianMetric
      ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) 1 E
      (fun p : M ↦ TangentSpace
        ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p)) :
    let _ : RiemannianBundle
        (fun p : M ↦ TangentSpace
          ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace
          ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle
        ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) 1 E
        (fun p : M ↦ TangentSpace
          ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure
      ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
      (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
      (RiemannianFullChartAffineWeakJet.halfSpaceBasis e)
    ∀ (S : Set M), IsCompact S → ∀ rho : M → ℝ,
      MemLp rho 2 (dA.restrict S) →
    ∀ (C : CountableChartCover (M := M)
        ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e))
      (hE : Module.finrank ℝ E = 2) (f : M → ℝ)
      (G : ∀ p : M,
        TangentSpace ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ)
      (n : ℕ) (z : E),
      z ∈ frontier (range ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)) →
    ∀ (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
        e C hE S f G n z)
      (vp : WeakW12Carrier.Carrier
        ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
          (RiemannianFullChartAffineWeakJet.halfSpaceBasis e)
            (fun _ : M ↦ 1) 0),
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e dA S rho
        (WeakW12Carrier.raw
          ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
            (RiemannianFullChartAffineWeakJet.halfSpaceBasis e) vp).2 →
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
            (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
              n D.K_compact D.K_target D.psi D.psi_smooth z D.u).2.1 i :
            CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar
                (C.centres n) continuous_const (fun _ ↦ zero_lt_one)
                  D.K_compact D.K_target D.psi D.psi_smooth z i vp :
                    CoordinatePlane → ℝ)) →
    ∀ {Gc : ∀ p : M,
        TangentSpace ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
      {vc : CoordinatePlane → ℝ}
      {Jc₀ : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {radius : ℝ},
    ∀ (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
        e (C.centres n) z S rho Gc vc Jc₀ z₀ radius)
      (Uvalid : Set CoordinatePlane)
      (R : CommonBoundaryCutoff D.psi
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) z Qc.U),
      IsOpen Uvalid → tsupport R.eta ⊆ Uvalid → R.U ⊆ Uvalid →
      (∀ y ∈ range ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e),
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) y ∈ Uvalid →
        y ∈ (extChartAt ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (C.centres n)).target) →
      let jet := RiemannianFullChartAffineWeakJet.coordinateJet
        e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
          (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
            n D.K_compact D.K_target D.psi D.psi_smooth z D.u
      let Qp := D.poissonGreen
      let Jc := fun i ↦ LocalWeakSecondCutoff.first Qc.χ vc (Jc₀ i)
        (coordinateAxis i)
      let Hc := fun i j ↦ LocalWeakSecondCutoff.second Qc.χ vc
        (Jc₀ i) (Jc₀ j) (Qc.H i j) (coordinateAxis i) (coordinateAxis j)
      let A := fun i j x ↦ R.eta x * RiemannianChartFlux.fluxCoeff
        ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) i j
            ((extChartAt ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
              (C.centres n)).symm
                ((AffineHaarWeakTransport.affine
                  (FullChartAffineWeakJet.coordinateFrame e)
                  (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
      HasSourceFreeGreen
        (HalfSpaceGreenLinear.UpperGreenW22Data.sub Qp Qc.Q) A R.U := by
  intro instMetric instContinuous instContDiff dA S hS rho hRho C hE f G n z hz
    D vp hphys hfirst Gc vc Jc₀ z₀ radius Qc Uvalid R hUvalid hsupport
      hRvalid hchart
  have hp := CommonBoundaryCutoff.poisson_formula
    (E := E) (M := M) e g S hS rho hRho C hE f G n z hz D vp hphys hfirst
      Qc.U Uvalid R hUvalid hsupport hRvalid hchart
  let jet := RiemannianFullChartAffineWeakJet.coordinateJet
    e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C
      (fun _ : M ↦ 1) 0 hE continuous_const (fun _ ↦ zero_lt_one)
        n D.K_compact D.K_target D.psi D.psi_smooth z D.u
  let Qp := D.poissonGreen
  let Jc := fun i ↦ LocalWeakSecondCutoff.first Qc.χ vc (Jc₀ i)
    (coordinateAxis i)
  let Hc := fun i j ↦ LocalWeakSecondCutoff.second Qc.χ vc
    (Jc₀ i) (Jc₀ j) (Qc.H i j) (coordinateAxis i) (coordinateAxis j)
  let K := tsupport R.eta ∩ upperHalfPlane
  let A := fun i j x ↦ R.eta x * RiemannianChartFlux.fluxCoeff
    ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n) i j
        ((extChartAt ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  let rawSource := fun x ↦ RiemannianChartArea.area
    ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
      (FullChartAffineWeakJet.halfSpaceBasis e) (C.centres n)
        ((extChartAt ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x)) *
      (S.indicator rho)
        ((extChartAt ((modelWithCornersEuclideanHalfSpace 2).transContinuousLinearEquiv e)
          (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm x))
  let source := K.indicator (fun x ↦ R.eta x * rawSource x)
  have hc : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ R.U →
      (∫ x, ∑ i, ∑ j, A i j x * Jc j x * withinPartial φ i x
        ∂(volume.restrict upperHalfPlane)) =
        (∫ t, (- (∑ j, A 0 j (boundaryPoint t) * Qc.Q.firstTrace j t)) *
          φ (boundaryPoint t)) +
          ∫ x, source x * φ x ∂(volume.restrict upperHalfPlane) := by
    intro φ hφ hφc hφU
    simpa only [A, Jc, K, rawSource, source] using
      R.correction_formula e Qc φ hφ hφc hφU
  have hs := same_source_sub_green Qp Qc.Q A source R.U
    (by simpa only [A] using hp.1)
    (by simpa only [A] using hp.2.1)
    (by simpa only [K, A, rawSource, source] using hp.2.2.1)
    R.U_open
    (by simpa only [jet, Qp, A, K, rawSource, source] using hp.2.2.2.1)
    hc
  simpa only [jet, Qp, Jc, Hc, A] using hs

/-- Localize any genuine Green packet by the common multiplier.  All bulk
and boundary `L²` obligations are discharged from the stored smooth compact
cutoff. -/
def CommonBoundaryCutoff.localize
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane} {z : E}
    {Ucorrection : Set CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Ucorrection)
    (Q : UpperGreenW22Data f₁ J₁ H₁) :
    UpperGreenW22Data
      (mulValue R.eta f₁)
      (mulFirst R.eta f₁ J₁)
      (mulSecond R.eta f₁ J₁ H₁) :=
  HalfSpaceGreenCompactCutoff.of_compact Q R.eta R.eta_smooth R.eta_compact

/-- Every slot of a packet localized by the common multiplier is supported
where both outer Green constructions are simultaneously valid. -/
theorem CommonBoundaryCutoff.localize_support
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane} {z : E}
    {Ucorrection : Set CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Ucorrection)
    (Q : UpperGreenW22Data f₁ J₁ H₁) :
    tsupport (mulValue R.eta f₁) ⊆ Ucorrection ∩
        {q | psi (T.symm q) = 1} ∧
      (∀ i, tsupport (mulFirst R.eta f₁ J₁ i) ⊆ Ucorrection ∩
        {q | psi (T.symm q) = 1}) ∧
      ∀ i j, tsupport (mulSecond R.eta f₁ J₁ H₁ i j) ⊆
        Ucorrection ∩ {q | psi (T.symm q) = 1} := by
  obtain ⟨hv, hJ, hH⟩ :=
    HalfSpaceGreenCompactCutoff.support R.eta f₁ J₁ H₁
  exact ⟨hv.trans R.eta_support,
    fun i ↦ (hJ i).trans R.eta_support,
    fun i j ↦ (hH i j).trans R.eta_support⟩

/-- On the support of the common multiplier, both outer cutoffs disappear.
Consequently an almost-everywhere decomposition using the ambient cutoff
becomes the corresponding decomposition using the correction packet's
local cutoff after multiplication by `eta`. -/
theorem CommonBoundaryCutoff.mulValue_sub_correction_ae
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane} {z : E}
    {Ucorrection : Set CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Ucorrection)
    (chi poisson correction physical : CoordinatePlane → ℝ)
    (hchi : ∀ q ∈ Ucorrection, chi q = 1)
    (hdecomp : (fun q ↦ poisson q - psi (T.symm q) * correction q)
      =ᵐ[volume.restrict upperHalfPlane] physical) :
    mulValue R.eta
        (poisson - fun q ↦ chi q * correction q)
      =ᵐ[volume.restrict upperHalfPlane]
        mulValue R.eta physical := by
  filter_upwards [hdecomp] with q hq
  by_cases heta : R.eta q = 0
  · simp only [mulValue, Pi.sub_apply, heta, zero_mul]
  · have hsupport : q ∈ tsupport R.eta :=
      subset_tsupport R.eta (Function.mem_support.mpr heta)
    have hvalid := R.eta_support hsupport
    have hchiq : chi q = 1 := hchi q hvalid.1
    have hpsiq : psi (T.symm q) = 1 := hvalid.2
    have hq' : poisson q - correction q = physical q := by
      simpa only [hpsiq, one_mul] using hq
    simp only [mulValue, Pi.sub_apply, hchiq, one_mul]
    rw [hq']

/-- Two first-order Leibniz jets localized by the same multiplier agree
almost everywhere once their value and first slots agree on its topological
support. -/
private theorem mulFirst_congr_ae_of_eq_on_tsupport
    (a p₁ p₂ : CoordinatePlane → ℝ)
    (g₁ g₂ : Fin 2 → CoordinatePlane → ℝ)
    (hp : ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport a → p₁ q = p₂ q)
    (hg : ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport a → g₁ i q = g₂ i q) :
    ∀ i, mulFirst a p₁ g₁ i =ᵐ[volume.restrict upperHalfPlane]
      mulFirst a p₂ g₂ i := by
  intro i
  filter_upwards [hp, hg i] with q hpq hgq
  by_cases hq : q ∈ tsupport a
  · simp only [mulFirst, hpq hq, hgq hq]
  · have ha : a q = 0 := image_eq_zero_of_notMem_tsupport hq
    have hda : fderiv ℝ a q (coordinateAxis i) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ hq, zero_apply]
    simp only [mulFirst, ha, hda, zero_mul, add_zero]

/-- First-order version of the common-cutoff cancellation.  The remaining
input is precisely the geometric identification of the two first readings
on the support of `eta`; all zeroth-order cutoff terms are discharged here. -/
theorem CommonBoundaryCutoff.mulFirst_sub_correction_ae
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane} {z : E}
    {Ucorrection : Set CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Ucorrection)
    (chi poisson correction physical : CoordinatePlane → ℝ)
    (poissonFirst correctionFirst physicalFirst :
      Fin 2 → CoordinatePlane → ℝ)
    (hchi : ∀ q ∈ Ucorrection, chi q = 1)
    (hdecomp : (fun q ↦ poisson q - psi (T.symm q) * correction q)
      =ᵐ[volume.restrict upperHalfPlane] physical)
    (hfirst : ∀ i, ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport R.eta →
        poissonFirst i q - correctionFirst i q = physicalFirst i q) :
    ∀ i,
      mulFirst R.eta
          (poisson - fun q ↦ chi q * correction q)
          (poissonFirst - correctionFirst) i
        =ᵐ[volume.restrict upperHalfPlane]
      mulFirst R.eta physical physicalFirst i := by
  have hvalue : ∀ᵐ q ∂(volume.restrict upperHalfPlane),
      q ∈ tsupport R.eta →
        (poisson - fun x ↦ chi x * correction x) q = physical q := by
    filter_upwards [hdecomp] with q hq
    intro hsupport
    have hvalid := R.eta_support hsupport
    have hchiq : chi q = 1 := hchi q hvalid.1
    have hpsiq : psi (T.symm q) = 1 := hvalid.2
    simpa only [Pi.sub_apply, hchiq, hpsiq, one_mul] using hq
  apply mulFirst_congr_ae_of_eq_on_tsupport
  · exact hvalue
  · intro i
    filter_upwards [hfirst i] with q hq
    simpa only [Pi.sub_apply] using hq

/-- The abstract cutoff cancellation applies to the actual intrinsic
Poisson value and the actual correction Green packet.  Thus their localized
difference has the physical harmonic scalar as its value slot almost
everywhere. -/
theorem CommonBoundaryCutoff.poisson_sub_correction_value_ae
    {C : CountableChartCover (M := M)
      ((𝓡∂ 2).transContinuousLinearEquiv e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f fc : M → ℝ}
    {G Gc : ∀ p : M,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E} {rho : M → ℝ} {radius : ℝ}
    (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
      e C hE S f G n z)
    (Qc : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
      e (C.centres n) z S rho Gc
        (fun q ↦ fc ((extChartAt
          ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm q)))
        (fun i q ↦ InvariantFieldChartLimits.gradientFieldChartReading
          ((𝓡∂ 2).transContinuousLinearEquiv e) (FullChartAffineWeakJet.halfSpaceBasis e)
            (C.centres n) Gc i
              ((AffineHaarWeakTransport.affine
                (FullChartAffineWeakJet.coordinateFrame e)
                (-FullChartAffineWeakJet.coordinateFrame e z)).symm q))
        ((AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z)) z) radius)
    (R : CommonBoundaryCutoff D.psi
      (AffineHaarWeakTransport.affine
        (FullChartAffineWeakJet.coordinateFrame e)
        (-FullChartAffineWeakJet.coordinateFrame e z)) z Qc.U)
    (hdecomp : (fun q ↦
      RiemannianFullChartBoundaryDensity.coordinateValue
          e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n
              (K := D.K) D.psi z D.u q -
        RiemannianFullChartScalarReading.scalar e C n D.psi z fc q)
      =ᵐ[volume.restrict upperHalfPlane]
        RiemannianFullChartScalarReading.scalar e C n D.psi z f) :
    mulValue R.eta
      (RiemannianFullChartBoundaryDensity.coordinateValue
          e (RiemannianFullChartAffineWeakJet.halfSpaceBasis e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n
              (K := D.K) D.psi z D.u -
        fun q ↦ Qc.χ q * fc ((extChartAt
          ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).symm
            ((AffineHaarWeakTransport.affine
              (FullChartAffineWeakJet.coordinateFrame e)
              (-FullChartAffineWeakJet.coordinateFrame e z)).symm q)))
      =ᵐ[volume.restrict upperHalfPlane]
        mulValue R.eta
          (RiemannianFullChartScalarReading.scalar e C n D.psi z f) := by
  apply R.mulValue_sub_correction_ae
  · intro q hq
    exact Qc.χ_one q (Qc.U_subset hq)
  · simpa only [RiemannianFullChartScalarReading.scalar,
      FullChartAffineWeakJet.coordinateFrame,
      RiemannianFullChartAffineWeakJet.coordinateFrame] using hdecomp

/-- Localize two Green packets by exactly the same multiplier and subtract
them.  Linearity of the full Leibniz jet identifies the result with the
common multiplier applied directly to the difference packet. -/
def CommonBoundaryCutoff.localizedDifference
    {psi : E → ℝ} {T : E ≃ₜ CoordinatePlane} {z : E}
    {Ucorrection : Set CoordinatePlane}
    (R : CommonBoundaryCutoff psi T z Ucorrection)
    (Q₁ : UpperGreenW22Data f₁ J₁ H₁)
    (Q₂ : UpperGreenW22Data f₂ J₂ H₂) :
    UpperGreenW22Data
      (mulValue R.eta (f₁ - f₂))
      (mulFirst R.eta (f₁ - f₂) (J₁ - J₂))
      (mulSecond R.eta (f₁ - f₂) (J₁ - J₂) (H₁ - H₂)) := by
  rw [← mulValue_sub, ← mulFirst_sub, ← mulSecond_sub]
  exact HalfSpaceGreenLinear.UpperGreenW22Data.sub (R.localize Q₁) (R.localize Q₂)

end SteklovLean.RiemannianPoissonCommonBoundaryGreen

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_uniform_compactLocalization_of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_uniform_compactLocalization_of_cutoff

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_uniform_compactLocalization_family_of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_uniform_compactLocalization_family_of_cutoff

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_eq_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_eq_of_compact

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_valueTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_valueTrace

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_firstTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CompactLocalization.packet_firstTrace

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_common_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_common_cutoff

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_common_cutoff_with_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.exists_common_cutoff_with_region

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.paired_common_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.paired_common_cutoff

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.coordinateFirstClass_ae_raw_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.coordinateFirstClass_ae_raw_on_support

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_sub_correction_first_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_sub_correction_first_ae

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_formula

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.correction_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.correction_formula

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.same_source_sub_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.same_source_sub_green

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.mono

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compact_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compact_localization

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compact_localization_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compact_localization_on

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compactLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compactLocalization

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compactLocalization_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen.exists_compactLocalization_on

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.harmonic_difference_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.harmonic_difference_green

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localize

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localize_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localize_support

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.mulValue_sub_correction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.mulValue_sub_correction_ae

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.mulFirst_sub_correction_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.mulFirst_sub_correction_ae

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_sub_correction_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.poisson_sub_correction_value_ae

/-- info: 'SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localizedDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff.localizedDifference
