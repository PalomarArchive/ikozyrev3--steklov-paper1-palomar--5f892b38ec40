module

public import SteklovLean.SmoothPeriodicPlaneJet
public import SteklovLean.ProductCollarFullH2Parseval
public import SteklovLean.CylinderFourierODE

@[expose] public section

/-!
# Circle-L² jet of one smooth periodic plane scalar

The six classical derivative slices from `SmoothPeriodicPlaneJet` are descended to the actual
period-`2π` circle and placed in `L²`.  Every slot retains an almost-everywhere equality with its
literal classical representative, and the six-slot physical energy is therefore the sum of the
six corresponding classical slice integrals.
-/

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace SteklovLean.SmoothPeriodicCircleJet

open BoundaryRealL2 CircleFourierL2 ProductCollarFullH2Parseval
open HalfSpaceW22Extension SmoothPeriodicPlaneJet

/-- Smoothness of a coordinate derivative, stated with the canonical `coordDeriv` head symbol. -/
theorem coordDeriv_contDiff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (coordDeriv f i) := by
  change ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x
    (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis i))
  exact SteklovLean.EuclideanClosable.contDiff_fderiv_apply hf
    (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis i)

/-- Complexified coordinate representative of a real periodic slice. -/
def complexSlice (f : CoordinatePlane → ℝ) (s θ : ℝ) : ℂ := (slice f s θ : ℂ)

/-- Its genuine circle descent. -/
def circleSlice (f : CoordinatePlane → ℝ) (s : ℝ) :
    AddCircle (2 * Real.pi) → ℂ :=
  AddCircle.liftIoc (2 * Real.pi) 0 (complexSlice f s)

/-- The circle descent evaluates to the original representative at every real angle, not only in
the chosen half-open fundamental interval. -/
theorem circleSlice_coe {f : CoordinatePlane → ℝ}
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s θ : ℝ) :
    circleSlice f s (θ : AddCircle (2 * Real.pi)) = complexSlice f s θ := by
  obtain ⟨x, hx, hcoe⟩ := AddCircle.eq_coe_Ioc (θ : AddCircle (2 * Real.pi))
  rw [← hcoe, circleSlice, AddCircle.liftIoc_coe_apply (by simpa using hx)]
  have hmem : x - θ ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hcoe
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hxeq : x = θ + (k : ℝ) * (2 * Real.pi) := by
    have hk' : (k : ℝ) * (2 * Real.pi) = x - θ := by
      simpa only [zsmul_eq_mul] using hk
    linarith
  unfold complexSlice
  rw [hxeq]
  exact congrArg (fun y : ℝ ↦ (y : ℂ))
    ((slice_periodic hp s).int_mul k θ)

/-- Smoothness of the plane scalar gives smoothness of every real-angle slice. -/
theorem complexSlice_contDiff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞ (complexSlice f s) := by
  exact Complex.ofRealCLM.contDiff.comp
    (hf.comp (SteklovLean.HalfSpaceSmoothGreenWitness.cle.symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)))

/-- A smooth tangentially periodic plane scalar descends continuously to the circle. -/
theorem circleSlice_continuous {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    Continuous (circleSlice f s) := by
  apply AddCircle.liftIoc_zero_continuous
  · exact congrArg (fun x : ℝ => (x : ℂ)) (by
      simpa using (slice_periodic hp s 0).symm)
  · exact (complexSlice_contDiff hf s).continuous.continuousOn

/-- The actual circle `L²` class of one classical periodic slice. -/
def circleLp {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    ProductCollarFullH2Parseval.CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ⟨circleSlice f s,
    circleSlice_continuous hf hp s⟩

/-- The `L²` class retains the literal circle slice almost everywhere. -/
theorem circleLp_coe_ae {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    (circleLp hf hp s : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      circleSlice f s :=
  ContinuousMap.coeFn_toLp _ _

/-- Fourier coefficients of the `L²` class are those of its literal circle representative. -/
theorem circleLp_fourierCoeff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp hf hp s) n = fourierCoeff (circleSlice f s) n :=
  congrFun (fourierCoeff_congr_ae (circleLp_coe_ae hf hp s)) n

/-- The actual tangential derivative slice has the expected all-mode Fourier reading. -/
theorem circleLp_tangential_fourierCoeff {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp (f := coordDeriv f 1)
      (coordDeriv_contDiff hf 1)
      (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 1) s) n =
      Complex.I * (n : ℂ) * fourierCoeff (circleLp hf hp s) n := by
  rw [circleLp_fourierCoeff, circleLp_fourierCoeff]
  apply SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_deriv_eq n
  · intro θ _
    change HasDerivAt (fun y : ℝ ↦ (slice f s y : ℂ))
      (slice (coordDeriv f 1) s θ : ℂ) θ
    exact (slice_tangential_hasDerivAt (hf.of_le (by norm_num)) s θ).ofReal_comp
  · exact (complexSlice_contDiff
      (coordDeriv_contDiff hf 1) s).continuous.intervalIntegrable _ _
  · exact congrArg (fun x : ℝ => (x : ℂ)) (by
      simpa using slice_periodic hp s 0)

/-- The actual second tangential derivative slice has the expected all-mode Fourier reading. -/
theorem circleLp_secondTangential_fourierCoeff {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : TangentiallyPeriodic f (2 * Real.pi))
    (s : ℝ) (n : ℤ) :
    fourierCoeff (circleLp (f := coordDeriv (coordDeriv f 1) 1)
      (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1)
      (secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 1 1) s) n =
      -((n : ℂ) ^ 2) * fourierCoeff (circleLp hf hp s) n := by
  rw [circleLp_fourierCoeff, circleLp_fourierCoeff]
  apply SteklovLean.CylinderFourierODE.fourierCoeff_liftIoc_secondDeriv_eq' n
  · intro θ _
    change HasDerivAt (fun y : ℝ ↦ (slice f s y : ℂ))
      (slice (coordDeriv f 1) s θ : ℂ) θ
    exact (slice_tangential_hasDerivAt (hf.of_le (by norm_num)) s θ).ofReal_comp
  · exact (complexSlice_contDiff
      (coordDeriv_contDiff hf 1) s).continuous.intervalIntegrable _ _
  · exact congrArg (fun x : ℝ => (x : ℂ)) (by
      simpa using slice_periodic hp s 0)
  · intro θ _
    change HasDerivAt (fun y : ℝ ↦ (slice (coordDeriv f 1) s y : ℂ))
      (slice (coordDeriv (coordDeriv f 1) 1) s θ : ℂ) θ
    exact (slice_tangential_hasDerivAt
      ((coordDeriv_contDiff hf 1).of_le (by norm_num)) s θ).ofReal_comp
  · exact (complexSlice_contDiff
      (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1) s).continuous.intervalIntegrable _ _
  · exact congrArg (fun x : ℝ => (x : ℂ)) (by
      simpa using
        slice_periodic (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 1) s 0)

/-- The full six-slot circle jet formed from the actual classical derivatives of one scalar. -/
def actualJet {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) : ActualCircleH2Jet where
  value := circleLp hf hp s
  tangential := circleLp (f := coordDeriv f 1)
    (coordDeriv_contDiff hf 1)
    (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 1) s
  tangential₂ := circleLp (f := coordDeriv (coordDeriv f 1) 1)
    (coordDeriv_contDiff (coordDeriv_contDiff hf 1) 1)
    (secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 1 1) s
  normal := circleLp (f := coordDeriv f 0)
    (coordDeriv_contDiff hf 0)
    (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0) s
  mixed := circleLp (f := coordDeriv (coordDeriv f 0) 1)
    (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 1)
    (secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0 1) s
  normal₂ := circleLp (f := coordDeriv (coordDeriv f 0) 0)
    (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
    (secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0 0) s

/-- The six actual circle slots have the exact Fourier readings dictated by classical
tangential differentiation. -/
theorem actualJet_fourierReadings {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    (actualJet hf hp s).FourierReadings
      (fun n ↦ fourierCoeff (circleLp hf hp s) n)
      (fun n ↦ fourierCoeff (circleLp (coordDeriv_contDiff hf 0)
        (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0) s) n)
      (fun n ↦ fourierCoeff (circleLp (coordDeriv_contDiff (coordDeriv_contDiff hf 0) 0)
        (secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0 0) s) n) := by
  constructor
  · intro n
    rfl
  · exact circleLp_tangential_fourierCoeff hf hp s
  · exact circleLp_secondTangential_fourierCoeff hf hp s
  · intro n
    rfl
  · exact circleLp_tangential_fourierCoeff (coordDeriv_contDiff hf 0)
      (coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp 0) s
  · intro n
    rfl

/-- Classical circle energy of one periodic slice. -/
def sliceL2Energy (f : CoordinatePlane → ℝ) (s : ℝ) : ℝ :=
  ∫ θ, ‖circleSlice f s θ‖ ^ 2 ∂AddCircle.haarAddCircle

theorem integral_sq_circleLp {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    (∫ θ, ‖circleLp hf hp s θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      sliceL2Energy f s := by
  apply integral_congr_ae
  filter_upwards [circleLp_coe_ae hf hp s] with θ hθ
  rw [hθ]

/-- The physical energy of the actual circle jet is exactly the sum of the six classical
derivative-slice energies. -/
theorem actualJet_energy_eq {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : TangentiallyPeriodic f (2 * Real.pi)) (s : ℝ) :
    fullPhysicalSliceEnergy (actualJet hf hp s) =
      sliceL2Energy f s +
      2 * sliceL2Energy (coordDeriv f 1) s +
      sliceL2Energy (coordDeriv (coordDeriv f 1) 1) s +
      sliceL2Energy (coordDeriv f 0) s +
      sliceL2Energy (coordDeriv (coordDeriv f 0) 1) s +
      sliceL2Energy (coordDeriv (coordDeriv f 0) 0) s := by
  have hsmooth (i : Fin 2) : ContDiff ℝ ∞ (coordDeriv f i) :=
    SteklovLean.EuclideanClosable.contDiff_fderiv_apply hf
      (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis i)
  have hperiodic (i : Fin 2) : TangentiallyPeriodic (coordDeriv f i) (2 * Real.pi) :=
    coordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i
  have hsmooth₂ (i j : Fin 2) : ContDiff ℝ ∞ (coordDeriv (coordDeriv f i) j) :=
    SteklovLean.EuclideanClosable.contDiff_fderiv_apply (hsmooth i)
      (SteklovLean.HalfSpaceW22SeamClosure.coordinateAxis j)
  have hperiodic₂ (i j : Fin 2) :
      TangentiallyPeriodic (coordDeriv (coordDeriv f i) j) (2 * Real.pi) :=
    secondCoordDeriv_tangentiallyPeriodic (hf.of_le (by norm_num)) hp i j
  simp only [fullPhysicalSliceEnergy, actualJet]
  rw [integral_sq_circleLp hf hp s,
    integral_sq_circleLp (hsmooth 1) (hperiodic 1) s,
    integral_sq_circleLp (hsmooth₂ 1 1) (hperiodic₂ 1 1) s,
    integral_sq_circleLp (hsmooth 0) (hperiodic 0) s,
    integral_sq_circleLp (hsmooth₂ 0 1) (hperiodic₂ 0 1) s,
    integral_sq_circleLp (hsmooth₂ 0 0) (hperiodic₂ 0 0) s]

end SteklovLean.SmoothPeriodicCircleJet

section AxiomCheck

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.circleSlice_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.circleSlice_continuous

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.circleSlice_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.circleSlice_coe

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.circleLp_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.circleLp_coe_ae

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.actualJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.actualJet

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.actualJet_fourierReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.actualJet_fourierReadings

/-- info: 'SteklovLean.SmoothPeriodicCircleJet.actualJet_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothPeriodicCircleJet.actualJet_energy_eq

end AxiomCheck
