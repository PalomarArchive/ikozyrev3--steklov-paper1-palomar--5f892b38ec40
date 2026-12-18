module

public import SteklovLean.HalfSpaceLocalWeakFiniteJet
public import SteklovLean.HalfSpaceWeakFirstCalculus
public import SteklovLean.HalfSpaceGreenTangentialTrace
public import SteklovLean.WeakMixedDerivativeRecovery
public import SteklovLean.HalfSpaceInteriorApproxFirstDerivative
public import SteklovLean.HalfSpaceTraceOrderCompatibility
public import SteklovLean.HalfSpaceSymmetricWeakFiniteJet
public import SteklovLean.HalfSpaceGreenMultiplier

@[expose] public section

/-!
# The four symmetric third derivatives form a scalar boundary jet

In two dimensions a symmetric third derivative has four independent
components.  This file turns precisely those four components into the
ordered scalar jet expected by the finite reflection and Sobolev endpoint.
The missing orderings are consequences of weak Hessian symmetry and mixed
weak derivative recovery; they are not additional hypotheses.
-/

noncomputable section

open MeasureTheory Set Filter

namespace SteklovLean.HalfSpaceBoundaryH3FiniteJet

open WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalWeakFiniteJet
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceTraceOrderCompatibility
open HalfSpaceSymmetricWeakFiniteJet
open HalfSpaceGreenMultiplier

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- Canonical symmetric slots through order three, indexed by the number of
normal directions.  Values above order three are irrelevant to a depth-three
jet and are set to zero. -/
def symmetricH3Slot (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ) :
    (m : ℕ) → Fin (m + 1) → CoordinatePlane → ℝ
  | 0 => fun _ ↦ f
  | 1 => Fin.cases (g 1) (fun _ ↦ g 0)
  | 2 => Fin.cases (h 1 1) (fun k ↦ Fin.cases (h 1 0) (fun _ ↦ h 0 0) k)
  | 3 => Fin.cases (H 1) (fun k ↦
      Fin.cases (H 0) (fun q ↦ Fin.cases N (fun _ ↦ P) q) k)
  | _ + 4 => fun _ _ ↦ 0

/-- The canonical symmetric `H²` seed.  Its reserved third-order slots may
be filled by a later PDE gain, but no property of them is used here. -/
def symmetricH2Seed
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ) :
    SymmetricUpperWeakFiniteJet 2 V := by
  have hfirst (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      f (g i) (coordinateAxis i) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx (firstApprox base) i).restrict hV
  have hsecond (i j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (g i) (h i j) (coordinateAxis j) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox base i) j).restrict hV
  have hsymmν : h 1 0 =ᵐ[ν] h 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm (toUpperGreenW22Data base) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ V → h 1 0 x = h 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    have hxopen : 0 < x 0 := hV hxV
    exact hx (show x ∈ upperHalfPlane from le_of_lt hxopen)
  have hg0tan : HasWeakLineDerivAtOnLocallyL2 volume
      (g 0) (h 1 0) (coordinateAxis 1) V :=
    (hsecond 0 1).congr_ae_on (.of_forall fun _ _ ↦ rfl)
      (hsymmV.mono fun _ hx hxV ↦ (hx hxV).symm)
  refine {
    slot := symmetricH3Slot f g h H N P
    memLp := ?_
    tangent := ?_
    normal := ?_ }
  · intro m hm k
    interval_cases m <;> fin_cases k
    all_goals simp [symmetricH3Slot]
    all_goals solve
      | exact base.value_memLp
      | exact base.first_memLp 0
      | exact base.first_memLp 1
      | exact base.second_memLp 0 0
      | exact base.second_memLp 1 0
      | exact base.second_memLp 1 1
  · intro m hm k
    interval_cases m <;> fin_cases k
    all_goals simp [symmetricH3Slot]
    all_goals solve
      | exact hfirst 1
      | exact hsecond 1 1
      | exact hg0tan
  · intro m hm k
    interval_cases m <;> fin_cases k
    all_goals simp [symmetricH3Slot]
    all_goals solve
      | exact hfirst 0
      | exact hsecond 1 0
      | exact hsecond 0 0

/-- The physical four-component `H³` packet supplies all tangential top
derivatives and the one pure-normal derivative.  The tangential derivative
of `h 0 0` is recovered from the physical `001` reading. -/
theorem symmetricH3TangentialPureNormalGain
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ν) (hNL : MemLp N 2 ν) (hPL : MemLp P 2 ν)
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    (symmetricH2Seed base hV H N P).TangentialPureNormalGain := by
  have hsecond (i j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (g i) (h i j) (coordinateAxis j) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox base i) j).restrict hV
  have hsymmν : h 1 0 =ᵐ[ν] h 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm (toUpperGreenW22Data base) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ V → h 1 0 x = h 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    have hxopen : 0 < x 0 := hV hxV
    exact hx (show x ∈ upperHalfPlane from le_of_lt hxopen)
  have h01N : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 1) N (coordinateAxis 0) V :=
    hN.congr_ae_on hsymmV (.of_forall fun _ _ ↦ rfl)
  have h00N : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) N (coordinateAxis 1) V :=
    WeakMixedDerivativeRecovery.recover volume (hsecond 0 1) (hsecond 0 0) h01N
  refine ⟨?_, ?_, ?_⟩
  · intro k
    fin_cases k
    all_goals simp [symmetricH2Seed, symmetricH3Slot]
    all_goals solve | exact hHL 1 | exact hHL 0 | exact hNL | exact hPL
  · intro k
    fin_cases k
    all_goals simp [symmetricH2Seed, symmetricH3Slot]
    all_goals solve | exact hH 1 | exact hH 0 | exact h00N
  · change HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V
    exact hP

/-- The reduced tangential/pure-normal packet generates the complete top
gain by the generic mixed-derivative recovery theorem. -/
theorem symmetricH3TopGain
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ν) (hNL : MemLp N 2 ν) (hPL : MemLp P 2 ν)
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    (symmetricH2Seed base hV H N P).TopGain :=
  (symmetricH3TangentialPureNormalGain base hV H N P
    hHL hNL hPL hH hN hP).toTopGain

/-- The four physical `H³` components form the compact symmetric jet
interface by one actual use of the generic top-gain promotion step. -/
def symmetricUpperWeakFiniteJet
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ν) (hNL : MemLp N 2 ν) (hPL : MemLp P 2 ν)
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    SymmetricUpperWeakFiniteJet 3 V :=
  (symmetricH2Seed base hV H N P).promote
    (symmetricH3TopGain base hV H N P hHL hNL hPL hH hN hP)

/-- A common measurable carrier may be used for the four symmetric
third-order representatives before zero extension.  This is the symmetric
counterpart of `localUpperWeakFiniteJet_of_restrict`; both interfaces can
therefore be built from the same physical witnesses. -/
def symmetricUpperWeakFiniteJet_of_restrict
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V K : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane) (hK : MeasurableSet K) (hVK : V ⊆ K)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict K))
    (hNL : MemLp N 2 ((ν).restrict K)) (hPL : MemLp P 2 ((ν).restrict K))
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    SymmetricUpperWeakFiniteJet 3 V := by
  have hHL' (i : Fin 2) : MemLp (K.indicator (H i)) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (hHL i)
  have hNL' : MemLp (K.indicator N) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hNL
  have hPL' : MemLp (K.indicator P) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hPL
  have htarget (q : CoordinatePlane → ℝ) :
      ∀ x ∈ V, q x = K.indicator q x := by
    intro x hx
    exact (indicator_of_mem (hVK hx) q).symm
  apply symmetricUpperWeakFiniteJet base hV
    (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator P)
    hHL' hNL' hPL'
  · intro i
    exact (hH i).congr_on (fun _ _ ↦ rfl) (htarget (H i))
  · exact hN.congr_on (fun _ _ ↦ rfl) (htarget N)
  · exact hP.congr_on (fun _ _ ↦ rfl) (htarget P)

/-- The symmetric third-order component indexed by three coordinate
directions.  In dimension two it is selected by the number of normal
indices (`0`). -/
def thirdComponent (H : Fin 2 → CoordinatePlane → ℝ)
    (N P : CoordinatePlane → ℝ) (i j k : Fin 2) : CoordinatePlane → ℝ :=
  Fin.cases
    (Fin.cases (Fin.cases P (fun _ ↦ N) k)
      (fun _ ↦ Fin.cases N (fun _ ↦ H 0) k) j)
    (fun _ ↦ Fin.cases
      (Fin.cases N (fun _ ↦ H 0) k)
      (fun _ ↦ Fin.cases (H 0) (fun _ ↦ H 1) k) j) i

/-- The scalar jet with newest differentiation direction at the head of
the word, matching `LocalUpperWeakFiniteJet`. -/
def boundaryJet (f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ) :
    List (Fin 2) → CoordinatePlane → ℝ
  | [] => f
  | i :: [] => g i
  | j :: i :: [] => h i j
  | k :: j :: i :: _ => thirdComponent H N P i j k

/-- The localized tangential child is literally the tangential derivative
of the cutoff root. -/
theorem localizedJet_boundaryJet_tangential
    (chi f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ) :
    localizedJet chi (boundaryJet f g h H N P) [1] =
      mulFirst chi f g 1 := by
  funext x
  simp [localizedJet,
    WeakCompactLinearExpression.CompactLinearExpr.cutoffJetExpression,
    WeakCompactLinearExpression.CompactLinearExpr.iteratedDirectionalDerivative,
    WeakCompactLinearExpression.CompactLinearExpr.directionalDerivative,
    WeakCompactLinearExpression.CompactLinearExpr.eval, boundaryJet, mulFirst]

/-- Its normal child is literally the mixed derivative of the same cutoff
root, with the row convention used by `UpperGreenW22Data`. -/
theorem localizedJet_boundaryJet_normal_tangential
    (chi f : CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ) :
    localizedJet chi (boundaryJet f g h H N P) [0, 1] =
      mulSecond chi f g h 1 0 := by
  funext x
  simp [localizedJet,
    WeakCompactLinearExpression.CompactLinearExpr.cutoffJetExpression,
    WeakCompactLinearExpression.CompactLinearExpr.iteratedDirectionalDerivative,
    WeakCompactLinearExpression.CompactLinearExpr.directionalDerivative,
    WeakCompactLinearExpression.CompactLinearExpr.eval, boundaryJet, mulSecond]
  ring

/-- Four independent third-order weak derivatives, together with the
second-order upper-half-plane approximation, produce every ordered weak
link in a scalar jet of depth three. -/
theorem localUpperWeakFiniteJet
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ν) (hNL : MemLp N 2 ν) (hPL : MemLp P 2 ν)
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hH0 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    LocalUpperWeakFiniteJet 3 V (boundaryJet f g h H N P) := by
  have hfirst (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      f (g i) (coordinateAxis i) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx (firstApprox base) i).restrict hV
  have hsecond (i j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (g i) (h i j) (coordinateAxis j) V :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox base i) j).restrict hV
  have hsymmν : h 1 0 =ᵐ[ν] h 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm (toUpperGreenW22Data base) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ V → h 1 0 x = h 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    have hxopen : 0 < x 0 := hV hxV
    exact hx (show x ∈ upperHalfPlane from le_of_lt hxopen)
  have h01N : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 1) N (coordinateAxis 0) V :=
    hN.congr_ae_on hsymmV (.of_forall fun _ _ ↦ rfl)
  have h01H0 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 1) (H 0) (coordinateAxis 1) V :=
    (hH 0).congr_ae_on hsymmV (.of_forall fun _ _ ↦ rfl)
  have h00N : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) N (coordinateAxis 1) V :=
    WeakMixedDerivativeRecovery.recover volume (hsecond 0 1) (hsecond 0 0) h01N
  refine ⟨?_, ?_⟩
  · intro directions hlength
    rcases directions with _ | ⟨i, directions⟩
    · exact base.value_memLp
    rcases directions with _ | ⟨j, directions⟩
    · exact base.first_memLp i
    rcases directions with _ | ⟨k, directions⟩
    · exact base.second_memLp j i
    simp only [List.length_cons] at hlength
    have hempty : directions = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst directions
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals simp [boundaryJet, thirdComponent]
    all_goals solve | exact hPL | exact hNL | exact hHL 0 | exact hHL 1
  · intro directions k hlength
    rcases directions with _ | ⟨i, directions⟩
    · simpa [boundaryJet] using hfirst k
    rcases directions with _ | ⟨j, directions⟩
    · simpa [boundaryJet] using hsecond i k
    rcases directions with _ | ⟨q, directions⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals simp [boundaryJet, thirdComponent]
      all_goals solve
        | exact hP
        | exact h00N
        | exact h01N
        | exact h01H0
        | exact hN
        | exact hH 0
        | exact hH0
        | exact hH 1
    · simp only [List.length_cons] at hlength
      omega

/-- A common measurable carrier is enough for the four local third-order
components.  Zero extension by its indicator supplies the global
upper-half-plane `L²` slots, while all weak identities remain confined to
the stated inner domain `V`. -/
theorem localUpperWeakFiniteJet_of_restrict
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) {V K : Set CoordinatePlane}
    (hV : V ⊆ openUpperHalfPlane) (hK : MeasurableSet K) (hVK : V ⊆ K)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict K))
    (hNL : MemLp N 2 ((ν).restrict K)) (hPL : MemLp P 2 ((ν).restrict K))
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) V)
    (hH0 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0) V)
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0) V) :
    LocalUpperWeakFiniteJet 3 V
      (boundaryJet f g h (fun i ↦ K.indicator (H i))
        (K.indicator N) (K.indicator P)) := by
  have hHL' (i : Fin 2) : MemLp (K.indicator (H i)) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (hHL i)
  have hNL' : MemLp (K.indicator N) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hNL
  have hPL' : MemLp (K.indicator P) 2 ν :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hPL
  have htarget (q : CoordinatePlane → ℝ) :
      ∀ x ∈ V, q x = K.indicator q x := by
    intro x hx
    exact (indicator_of_mem (hVK hx) q).symm
  apply localUpperWeakFiniteJet base hV
    (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator P)
    hHL' hNL' hPL'
  · intro i
    exact (hH i).congr_on (fun _ _ ↦ rfl) (htarget (H i))
  · exact hH0.congr_on (fun _ _ ↦ rfl) (htarget (H 0))
  · exact hN.congr_on (fun _ _ ↦ rfl) (htarget N)
  · exact hP.congr_on (fun _ _ ↦ rfl) (htarget P)

/-- The exact nested-ball output of the physical boundary `H³` theorem is
accepted by the scalar-jet interface.  All components are restricted to the
smallest closed half-ball before zero extension. -/
theorem of_fourBoundaryDerivatives
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) (center : CoordinatePlane)
    (r : ℝ) (hr : 0 < r)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (Metric.closedBall center r)))
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (Metric.closedBall center r ∩ openUpperHalfPlane))
    (hH0 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0)
      (Metric.closedBall center r ∩ openUpperHalfPlane))
    (hNL : MemLp N 2 (volume.restrict
      (Metric.closedBall center (r / 2) ∩ upperHalfPlane)))
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0)
      (Metric.ball center (r / 2) ∩ openUpperHalfPlane))
    (hPL : MemLp P 2 (volume.restrict
      (Metric.closedBall center (r / 4) ∩ upperHalfPlane)))
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0)
      (Metric.ball center (r / 4) ∩ openUpperHalfPlane)) :
    let K := Metric.closedBall center (r / 4) ∩ upperHalfPlane
    let V := Metric.ball center (r / 4) ∩ openUpperHalfPlane
    LocalUpperWeakFiniteJet 3 V
      (boundaryJet f g h (fun i ↦ K.indicator (H i))
        (K.indicator N) (K.indicator P)) := by
  dsimp only
  let K := Metric.closedBall center (r / 4) ∩ upperHalfPlane
  let V := Metric.ball center (r / 4) ∩ openUpperHalfPlane
  have hr42 : r / 4 < r / 2 := by linarith
  have hr4r : r / 4 < r := by linarith
  have hKmeas : MeasurableSet K :=
    measurableSet_closedBall.inter measurableSet_upperHalfPlane
  have hVopen : V ⊆ openUpperHalfPlane := inter_subset_right
  have hVK : V ⊆ K := by
    intro x hx
    have hxopen : 0 < x 0 := hx.2
    exact ⟨Metric.ball_subset_closedBall hx.1,
      (show x ∈ upperHalfPlane from le_of_lt hxopen)⟩
  have hνK : (ν).restrict K = volume.restrict K := by
    rw [Measure.restrict_restrict hKmeas]
    congr 1
    exact inter_eq_left.mpr inter_subset_right
  have hKr : K ⊆ Metric.closedBall center r := by
    intro x hx
    exact Metric.closedBall_subset_closedBall (le_of_lt hr4r) hx.1
  have hKr2 : K ⊆ Metric.closedBall center (r / 2) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨Metric.closedBall_subset_closedBall (le_of_lt hr42) hx.1, hx.2⟩
  have hHLK (i : Fin 2) : MemLp (H i) 2 ((ν).restrict K) :=
    (hHL i).mono_measure (Measure.restrict_mono hKr le_rfl)
  have hNLK : MemLp N 2 ((ν).restrict K) := by
    rw [hνK]
    exact hNL.mono_measure (Measure.restrict_mono hKr2 le_rfl)
  have hPLK : MemLp P 2 ((ν).restrict K) := by
    rw [hνK]
    exact hPL
  have hVH : V ⊆ Metric.closedBall center r ∩ openUpperHalfPlane := by
    intro x hx
    exact ⟨Metric.closedBall_subset_closedBall (le_of_lt hr4r)
      (Metric.ball_subset_closedBall hx.1), hx.2⟩
  have hVN : V ⊆ Metric.ball center (r / 2) ∩ openUpperHalfPlane := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans hr42), hx.2⟩
  apply localUpperWeakFiniteJet_of_restrict base hVopen hKmeas hVK H N P
    hHLK hNLK hPLK
  · intro i
    exact (hH i).restrict hVH
  · exact hH0.restrict hVH
  · exact hN.restrict hVN
  · exact hP

/-- The same nested-ball physical witnesses also produce the symmetric
depth-three jet used by the boundary bootstrap.  Its representatives use
the identical smallest closed half-ball as `of_fourBoundaryDerivatives`. -/
def symmetricOf_fourBoundaryDerivatives
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h) (center : CoordinatePlane)
    (r : ℝ) (hr : 0 < r)
    (H : Fin 2 → CoordinatePlane → ℝ) (N P : CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (Metric.closedBall center r)))
    (hH : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (Metric.closedBall center r ∩ openUpperHalfPlane))
    (hNL : MemLp N 2 (volume.restrict
      (Metric.closedBall center (r / 2) ∩ upperHalfPlane)))
    (hN : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0)
      (Metric.ball center (r / 2) ∩ openUpperHalfPlane))
    (hPL : MemLp P 2 (volume.restrict
      (Metric.closedBall center (r / 4) ∩ upperHalfPlane)))
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) P (coordinateAxis 0)
      (Metric.ball center (r / 4) ∩ openUpperHalfPlane)) :
    let V := Metric.ball center (r / 4) ∩ openUpperHalfPlane
    SymmetricUpperWeakFiniteJet 3 V := by
  dsimp only
  let K := Metric.closedBall center (r / 4) ∩ upperHalfPlane
  let V := Metric.ball center (r / 4) ∩ openUpperHalfPlane
  have hr42 : r / 4 < r / 2 := by linarith
  have hr4r : r / 4 < r := by linarith
  have hKmeas : MeasurableSet K :=
    measurableSet_closedBall.inter measurableSet_upperHalfPlane
  have hVopen : V ⊆ openUpperHalfPlane := inter_subset_right
  have hVK : V ⊆ K := by
    intro x hx
    have hxopen : 0 < x 0 := hx.2
    exact ⟨Metric.ball_subset_closedBall hx.1,
      (show x ∈ upperHalfPlane from le_of_lt hxopen)⟩
  have hνK : (ν).restrict K = volume.restrict K := by
    rw [Measure.restrict_restrict hKmeas]
    congr 1
    exact inter_eq_left.mpr inter_subset_right
  have hKr : K ⊆ Metric.closedBall center r := by
    intro x hx
    exact Metric.closedBall_subset_closedBall (le_of_lt hr4r) hx.1
  have hKr2 : K ⊆ Metric.closedBall center (r / 2) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨Metric.closedBall_subset_closedBall (le_of_lt hr42) hx.1, hx.2⟩
  have hHLK (i : Fin 2) : MemLp (H i) 2 ((ν).restrict K) :=
    (hHL i).mono_measure (Measure.restrict_mono hKr le_rfl)
  have hNLK : MemLp N 2 ((ν).restrict K) := by
    rw [hνK]
    exact hNL.mono_measure (Measure.restrict_mono hKr2 le_rfl)
  have hPLK : MemLp P 2 ((ν).restrict K) := by
    rw [hνK]
    exact hPL
  have hVH : V ⊆ Metric.closedBall center r ∩ openUpperHalfPlane := by
    intro x hx
    exact ⟨Metric.closedBall_subset_closedBall (le_of_lt hr4r)
      (Metric.ball_subset_closedBall hx.1), hx.2⟩
  have hVN : V ⊆ Metric.ball center (r / 2) ∩ openUpperHalfPlane := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans hr42), hx.2⟩
  exact symmetricUpperWeakFiniteJet_of_restrict base hVopen hKmeas hVK
    H N P hHLK hNLK hPLK (fun i ↦ (hH i).restrict hVH)
      (hN.restrict hVN) hP

end SteklovLean.HalfSpaceBoundaryH3FiniteJet

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricH3TangentialPureNormalGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricH3TangentialPureNormalGain

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricH3TopGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricH3TopGain

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricUpperWeakFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.symmetricUpperWeakFiniteJet

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.localUpperWeakFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.localUpperWeakFiniteJet

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.localUpperWeakFiniteJet_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.localUpperWeakFiniteJet_of_restrict

/-- info: 'SteklovLean.HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives

end AxiomCheck
