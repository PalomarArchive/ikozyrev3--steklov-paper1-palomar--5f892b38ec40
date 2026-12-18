module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetEnergySuccessor

@[expose] public section

/-!
# Level-polymorphic normal-sibling boundary H³ closure

The direct tangential successor gain determines the normal sibling through
the symmetric parent jet and the retained elliptic equation.  This module
proves that transfer at an arbitrary word length.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits HalfSpaceWithinApprox
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Complete local `H³` data for one arbitrary weak state supplies both
finite-jet interfaces required by the reflection constructor. -/
theorem RootData.DepthFourLocalH3.exists_localFiniteJets
    {core : Set CoordinatePlane}
    {child : GlobalWeakH2State volume coordinateAxis}
    {center : CoordinatePlane}
    (base : InteriorApprox child.value child.gradient child.hessian)
    (hlocal : RootData.DepthFourLocalH3 core child center) :
    ∃ (r : ℝ) (H : Fin 2 → CoordinatePlane → ℝ)
        (N Q : CoordinatePlane → ℝ),
      0 < r ∧
      let K := closedBall center (r / 4) ∩ upperHalfPlane
      let V := ball center (r / 4) ∩ openUpperHalfPlane
      Nonempty (LocalUpperWeakFiniteJet 3 V
        (boundaryJet child.value child.gradient child.hessian
          (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator Q))) ∧
      Nonempty (SymmetricUpperWeakFiniteJet 3 V) := by
  obtain ⟨r, hr, _hcore, H, hH, hmixed, N, hNL, hnormal,
      Q, hQL, hQnormal⟩ := hlocal
  refine ⟨r, H, N, Q, hr, ?_, ?_⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      base center r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal⟩
  · exact ⟨HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      base center r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal⟩

/-- The compactness and homogeneous value trace carried by the canonical
all-tangential state at one level. -/
structure TangentialTraceInvariant (n : ℕ)
    (level : Level volume coordinateAxis n) where
  compact : HasCompactSupport
    (level.state (BoundaryFiniteJetFamily.tangentialWord n)).value
  zero : valueTrace
    (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
      (level.state (BoundaryFiniteJetFamily.tangentialWord n)) compact) =ᵐ[volume]
    (0 : ℝ → ℝ)

namespace TangentialTraceInvariant

/-- Tangential reflection propagates the trace invariant to the genuine
successor level. -/
theorem succ {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (trace : TangentialTraceInvariant n level)
    (package : BoundaryReflectionPackage n level center) :
    TangentialTraceInvariant (n + 1) package.level := by
  let parentWord := BoundaryFiniteJetFamily.tangentialWord n
  have hstate : package.level.state
      (BoundaryFiniteJetFamily.tangentialWord (n + 1)) =
      package.state parentWord 1 := by
    change package.state
      (DirectionWord.tail (BoundaryFiniteJetFamily.tangentialWord (n + 1)))
      (DirectionWord.head (BoundaryFiniteJetFamily.tangentialWord (n + 1))) =
        package.state parentWord 1
    have htail :
        DirectionWord.tail (BoundaryFiniteJetFamily.tangentialWord (n + 1)) =
          parentWord := by
      apply Subtype.ext
      simp [parentWord, BoundaryFiniteJetFamily.tangentialWord,
        DirectionWord.tail]
    have hhead :
        DirectionWord.head (BoundaryFiniteJetFamily.tangentialWord (n + 1)) =
          (1 : Fin 2) := by
      simp [BoundaryFiniteJetFamily.tangentialWord, DirectionWord.head]
    rw [htail, hhead]
  have hcompact : HasCompactSupport
      (package.level.state
        (BoundaryFiniteJetFamily.tangentialWord (n + 1))).value := by
    rw [hstate]
    exact package.state_value_hasCompactSupport parentWord 1
  refine { compact := hcompact, zero := ?_ }
  have H := package.tangential_valueTrace_zero parentWord
    trace.compact trace.zero
  unfold BoundaryReflectionPackage.interiorApprox at H
  convert H using 1
  apply congrArg valueTrace
  cases hstate
  rfl

end TangentialTraceInvariant

namespace BoundaryExpressionLevelInvariant

private theorem move_to_head {α : Type*} (x : α)
    (pre suffix : List α) :
    (pre ++ x :: suffix).Perm (x :: pre ++ suffix) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
      simpa only [List.cons_append] using
        (List.Perm.cons a ih).trans (List.Perm.swap x a (pre ++ suffix))

private theorem binaryListClosure
    (N : ℕ) (P : List (Fin 2) → Prop)
    (hperm : ∀ {left right}, left.Perm right → P left → P right)
    (hflip : ∀ tail, tail.length + 1 = N → P ((1 : Fin 2) :: tail) →
      P ((0 : Fin 2) :: tail))
    (hbase : P (List.replicate N (1 : Fin 2)))
    (target : List (Fin 2)) (hlength : target.length = N) : P target := by
  have aux : ∀ (remaining pre : List (Fin 2)),
      pre.length + remaining.length = N →
      P (pre ++ List.replicate remaining.length (1 : Fin 2)) →
      P (pre ++ remaining) := by
    intro remaining
    induction remaining with
    | nil =>
        intro pre _ H
        simpa using H
    | cons d tail ih =>
        intro pre htotal H
        have honeLength :
            ((1 : Fin 2) :: (pre ++ List.replicate tail.length 1)).length = N := by
          simp only [List.length_cons, List.length_append,
            List.length_replicate]
          simp only [List.length_cons] at htotal
          omega
        have hnext : P (pre ++ d :: List.replicate tail.length 1) := by
          fin_cases d
          · have hfront : P
                ((1 : Fin 2) :: (pre ++ List.replicate tail.length 1)) := by
              apply hperm (move_to_head 1 pre (List.replicate tail.length 1))
              simpa only [List.length_cons, List.replicate_succ,
                List.append_assoc] using H
            have hzero := hflip (pre ++ List.replicate tail.length 1)
              (by simpa using honeLength) hfront
            apply hperm
              (move_to_head 0 pre (List.replicate tail.length 1)).symm
            exact hzero
          · simpa [List.replicate_succ, List.append_assoc] using H
        have htotal' : (pre ++ [d]).length + tail.length = N := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          simp only [List.length_cons] at htotal
          omega
        have R := ih (pre ++ [d]) htotal' (by
          simpa only [List.append_assoc, List.singleton_append] using hnext)
        simpa only [List.append_assoc, List.singleton_append] using R
  have Hstart : P ([] ++ List.replicate target.length (1 : Fin 2)) := by
    simpa only [List.nil_append, hlength] using hbase
  have H := aux target [] (by simpa using hlength) Hstart
  simpa using H

/-- If the tangential child of an arbitrary parent word has local `H³`, the
normal child has local `H³` as well. -/
theorem succNormal_localH3_of_tangential
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (S :
      let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦
          (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
            e c z data.center_boundary data.coefficientCutoff_smooth
              data.coefficientSupport_chart i j).mono fun _x hx ↦
            HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) (T z)
        package.carrier package.core
        (fun child ↦ (nextInvariant.equationData child).source)
        (fun child ↦ (nextInvariant.equationData child).sourceDerivative))
    (word : DirectionWord n)
    (hsource : RootData.DepthFourLocalH3 package.core
      (package.state word 1) (T z)) :
    RootData.DepthFourLocalH3 package.core
      (package.state word 0) (T z) := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let hac : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact i j
  let has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j
  let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
    fun i j ↦ (has i j).mono fun _x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
  let nextInvariant := invariant.succ package hcore hasCore
  let center := T z
  let tangent := package.state word 1
  let child := package.state word 0
  let tangentBase := package.interiorApprox word 1
  let childBase := package.interiorApprox word 0
  let childWord := DirectionWord.cons (0 : Fin 2) word
  obtain ⟨r₀, hr₀, _hsourceCore, A, hA, _hmixed, B, hBL,
      hBnormal, _Q, _hQL, _hQnormal⟩ := hsource
  let W := S.U ∩ data.coreCarrier ∩ package.carrier
  have hW : IsOpen W :=
    (S.U_open.inter data.coreCarrier_open).inter package.carrier_open
  have hcenterW : center ∈ W :=
    ⟨⟨S.center_mem, data.center_mem_coreCarrier⟩,
      package.center_mem_carrier⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcenterW)
  let r := min (r₀ / 8) (ε / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hrr₀ : r < r₀ / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrε : r < ε :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hclosedW : closedBall center r ⊆ W := by
    intro x hx
    apply hεball
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hrε)
  have hclosedCore : closedBall center r ∩ openUpperHalfPlane ⊆
      package.core := by
    intro x hx
    exact package.carrier_upper ⟨(hclosedW hx.1).2, hx.2⟩
  let Vmix := ball center (r₀ / 2) ∩ openUpperHalfPlane
  have hrow (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.gradient 0) (tangent.hessian 0 i) (coordinateAxis i) Vmix :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox
        tangentBase 0) i).restrict inter_subset_right
  have hsymmν : tangent.hessian 1 0 =ᵐ[volume.restrict upperHalfPlane]
      tangent.hessian 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data tangentBase) 1 0
  have hsymmV : ∀ᵐ x ∂volume, x ∈ Vmix →
      tangent.hessian 1 0 x = tangent.hessian 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymmν
    filter_upwards [hm] with x hx hxV
    exact hx (HalfSpaceWithinApprox.open_upper_subset hxV.2)
  have h01B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 1) B (coordinateAxis 0) Vmix :=
    (hBnormal.restrict (fun _ hx ↦ hx)).congr_ae_on hsymmV
      (.of_forall fun _ _ ↦ rfl)
  have h00B : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (tangent.hessian 0 0) B (coordinateAxis 1) Vmix :=
    WeakMixedDerivativeRecovery.recover volume (hrow 1) (hrow 0) h01B
  let H : Fin 2 → CoordinatePlane → ℝ :=
    fun i ↦ Fin.cases B (fun _ ↦ A 0) i
  have htargetV : closedBall center r ∩ openUpperHalfPlane ⊆ Vmix := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
      (hrr₀.trans (by linarith))), hx.2⟩
  have htan0 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) (H 0) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (h00B.restrict htargetV).congr_on
    · intro x hx
      exact (package.state_hessian_swap_newest_row
        word 0 1 0 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have htan1 : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 1) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply ((hA 0).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall (by linarith [hrr₀]) hx.1, hx.2⟩)).congr_on
    · intro x hx
      exact (package.state_hessian_swap_newest_column
        word 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall center r)) := by
    fin_cases i
    · change MemLp B 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      have hsub : closedBall center r ∩ upperHalfPlane ⊆
          closedBall center (r₀ / 2) ∩ upperHalfPlane := by
        intro x hx
        exact ⟨closedBall_subset_closedBall (le_of_lt
          (hrr₀.trans (by linarith))) hx.1, hx.2⟩
      have hm := hBL.mono_measure (Measure.restrict_mono hsub le_rfl)
      rw [Measure.restrict_restrict measurableSet_closedBall]
      simpa only [inter_comm] using hm
    · change MemLp (A 0) 2 ((volume.restrict upperHalfPlane).restrict
        (closedBall center r))
      exact (hA 0).1.mono_measure
        (Measure.restrict_mono (closedBall_subset_closedBall
          (by linarith [hrr₀])) le_rfl)
  have hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) := by
    apply (hBnormal.restrict (fun x hx ↦ ?_)).congr_on
    · intro x hx
      exact (package.state_hessian_swap_newest_column
        word 0 1 1 (hclosedCore hx)).symm
    · intro _ _
      rfl
    · exact ⟨mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt
        (hrr₀.trans (by linarith))), hx.2⟩
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) := by
    fin_cases i
    · exact htan0
    · exact htan1
  have hhalfW : RiemannianCenteredTangentialH3Closure.centeredHalfBall
      center r ⊆ W := by
    intro x hx
    exact hclosedW (ball_subset_closedBall hx.2)
  have hplateau : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      data.coefficientCutoff ((T).symm x) = 1 := by
    intro x hx
    exact data.coefficientPlateau_one x
      (data.coreCarrier_coefficientPlateau (hhalfW hx).1.2)
  have htarget : ∀ x ∈
      RiemannianCenteredTangentialH3Closure.centeredHalfBall center r,
      (T).symm x ∈ (extChartAt I c).target := by
    intro x hx
    have hqr := FullChartBoundaryPullbackApprox.uncenter_mem_range
      e z data.center_boundary hx.1
    apply data.coefficientPlateau_chart _ hqr
    simpa only [Homeomorph.apply_symm_apply] using
      data.coreCarrier_coefficientPlateau (hhalfW hx).1.2
  let ρ : CoordinatePlane → ℝ := fun x ↦
    S.η x * (nextInvariant.equationData childWord).source x
  have horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall center r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, VariableEllipticWeakDivergence.flux
            a child.gradient i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
    intro φ hφ hφc hφzero hφhalf
    have hφU : tsupport φ ∩ upperHalfPlane ⊆ S.U :=
      fun x hx ↦ (hhalfW (hφhalf hx)).1.1
    have HE := invariant.succZeroBoundaryEquation package hcore hac has S
      childWord φ hφ hφc hφzero hφU
    simpa only [a, hasCore, nextInvariant, ρ, child, childWord,
      BoundaryReflectionPackage.level,
      DirectionWord.tail_cons, DirectionWord.head_cons] using HE
  obtain ⟨N, hNL, hnormal⟩ :=
    RiemannianCenteredTangentialH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox childWord)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan hmixed horig
  obtain ⟨Q, hQL, hQnormal⟩ :=
    RiemannianCenteredNormalH3Closure.close_of_load
      e c z data.center_boundary childBase (S.sourceApprox childWord)
      data.coefficientCutoff data.coefficientCutoff_smooth
      data.coefficientCutoff_compact data.coefficientSupport_chart
      r hr hplateau htarget H hHL htan N hNL hnormal horig
  refine ⟨r, hr, hclosedCore, H, ?_, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩
  intro i
  exact ⟨hHL i, htan i⟩

/-- Tangential gain, normal-sibling closure, and permutation symmetry imply
local `H³` for every word in the entire successor level. -/
theorem succAll_localH3_of_tangential
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (S :
      let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦
          (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
            e c z data.center_boundary data.coefficientCutoff_smooth
              data.coefficientSupport_chart i j).mono fun _x hx ↦
            HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) (T z)
        package.carrier package.core
        (fun child ↦ (nextInvariant.equationData child).source)
        (fun child ↦ (nextInvariant.equationData child).sourceDerivative))
    (htangential : RootData.DepthFourLocalH3 package.core
      (package.level.state
        (BoundaryFiniteJetFamily.tangentialWord (n + 1))) (T z)) :
    ∀ child : DirectionWord (n + 1),
      RootData.DepthFourLocalH3 package.core
        (package.level.state child) (T z) := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j
  let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
    fun i j ↦ (has i j).mono fun _x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
  let nextInvariant := invariant.succ package hcore hasCore
  let P : List (Fin 2) → Prop := fun directions ↦
    ∀ hlength : directions.length = n + 1,
      RootData.DepthFourLocalH3 package.core
        (package.level.state ⟨directions, hlength⟩) (T z)
  have hperm : ∀ {left right : List (Fin 2)}, left.Perm right →
      P left → P right := by
    intro left right hp H hright
    have hleft : left.length = n + 1 := hp.length_eq.trans hright
    have R := nextInvariant.localH3_of_perm package.core_open (T z)
      hp hleft (H hleft)
    simpa only [nextInvariant] using R
  have hflip : ∀ tail : List (Fin 2), tail.length + 1 = n + 1 →
      P ((1 : Fin 2) :: tail) → P ((0 : Fin 2) :: tail) := by
    intro tail htail H _hlength
    have htailn : tail.length = n := by omega
    let word : DirectionWord n := ⟨tail, htailn⟩
    have Htan : RootData.DepthFourLocalH3 package.core
        (package.state word 1) (T z) := by
      have HH := H (by simp [htailn])
      change RootData.DepthFourLocalH3 package.core
        (package.state (DirectionWord.tail ⟨1 :: tail, by simp [htailn]⟩)
          (DirectionWord.head ⟨1 :: tail, by simp [htailn]⟩)) (T z) at HH
      convert HH using 1 <;> rfl
    have R := invariant.succNormal_localH3_of_tangential
      e c z data package hcore S word Htan
    change RootData.DepthFourLocalH3 package.core
      (package.state (DirectionWord.tail ⟨0 :: tail, _hlength⟩)
        (DirectionWord.head ⟨0 :: tail, _hlength⟩)) (T z)
    convert R using 1 <;> rfl
  have hbase : P (List.replicate (n + 1) (1 : Fin 2)) := by
    intro hlength
    simpa only [P, BoundaryFiniteJetFamily.tangentialWord] using htangential
  intro child
  have R := binaryListClosure (n + 1) P hperm hflip hbase child.1 child.2
  exact R child.2

/-- One arbitrary reflection successor of the source/equation invariant has
local `H³` for every direction word, provided the all-tangential parent trace
is zero.  This is the complete repeatable boundary-regularity induction step. -/
theorem succAll_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (hparentCompact : HasCompactSupport
      (level.state (BoundaryFiniteJetFamily.tangentialWord n)).value)
    (hparentTrace : valueTrace
      (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
        (level.state (BoundaryFiniteJetFamily.tangentialWord n))
        hparentCompact) =ᵐ[volume] (0 : ℝ → ℝ))
    (S :
      let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦
          (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
            e c z data.center_boundary data.coefficientCutoff_smooth
              data.coefficientSupport_chart i j).mono fun _x hx ↦
            HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) (T z)
        package.carrier package.core
        (fun child ↦ (nextInvariant.equationData child).source)
        (fun child ↦ (nextInvariant.equationData child).sourceDerivative)) :
    ∀ child : DirectionWord (n + 1),
      RootData.DepthFourLocalH3 package.core
        (package.level.state child) (T z) := by
  let parentWord := BoundaryFiniteJetFamily.tangentialWord n
  have hcomplete := invariant.succTangentialLocalH3 e c z data package hcore
    hparentCompact hparentTrace S
  have hparentTangential : RootData.DepthFourLocalH3 package.core
      (package.state parentWord 1) (T z) :=
    package.tangential_localH3_of_complete parentWord hcomplete
  have hnextTangential : RootData.DepthFourLocalH3 package.core
      (package.level.state
        (BoundaryFiniteJetFamily.tangentialWord (n + 1))) (T z) := by
    change RootData.DepthFourLocalH3 package.core
      (package.state
        (DirectionWord.tail (BoundaryFiniteJetFamily.tangentialWord (n + 1)))
        (DirectionWord.head (BoundaryFiniteJetFamily.tangentialWord (n + 1))))
        (T z)
    have htail :
        DirectionWord.tail (BoundaryFiniteJetFamily.tangentialWord (n + 1)) =
          parentWord := by
      apply Subtype.ext
      simp [parentWord, BoundaryFiniteJetFamily.tangentialWord,
        DirectionWord.tail]
    have hhead :
        DirectionWord.head (BoundaryFiniteJetFamily.tangentialWord (n + 1)) =
          (1 : Fin 2) := by
      simp [BoundaryFiniteJetFamily.tangentialWord, DirectionWord.head]
    rw [htail, hhead]
    exact hparentTangential
  exact invariant.succAll_localH3_of_tangential
    e c z data package hcore S hnextTangential

/-- Wordwise local `H³` data on a successor level form a simultaneous
finite-jet family for the next reflection. -/
theorem exists_succBoundaryFiniteJetFamily
    {n : ℕ}
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hall : ∀ child : DirectionWord (n + 1),
      RootData.DepthFourLocalH3 package.core
        (package.level.state child) center) :
    Nonempty (BoundaryFiniteJetFamily (n + 1) package.level center) := by
  classical
  have hfinite (childWord : DirectionWord (n + 1)) :
      let child := package.level.state childWord
      ∃ (r : ℝ) (H : Fin 2 → CoordinatePlane → ℝ)
          (N Q : CoordinatePlane → ℝ),
        0 < r ∧
        let K := closedBall center (r / 4) ∩ upperHalfPlane
        let V := ball center (r / 4) ∩ openUpperHalfPlane
        Nonempty (LocalUpperWeakFiniteJet 3 V
          (boundaryJet child.value child.gradient child.hessian
            (fun i ↦ K.indicator (H i)) (K.indicator N) (K.indicator Q))) ∧
        Nonempty (SymmetricUpperWeakFiniteJet 3 V) := by
    dsimp only
    let child := package.level.state childWord
    let base : InteriorApprox child.value child.gradient child.hessian := by
      simpa [child, BoundaryReflectionPackage.level] using
        package.interiorApprox (DirectionWord.tail childWord)
          (DirectionWord.head childWord)
    exact RootData.DepthFourLocalH3.exists_localFiniteJets base
      (hall childWord)
  choose r H N Q hr hlocal hsymm using hfinite
  exact ⟨
    { radius := r
      H := H
      N := N
      Q := Q
      radius_pos := hr
      localJet := fun child ↦ Classical.choice (hlocal child)
      symmetricJet := fun child ↦ Classical.choice (hsymm child) }⟩

/-- The finite-jet family yields the next simultaneous reflection package,
with its new equation core retained inside the current core. -/
theorem exists_nextReflectionPackageWithCore
    {n : ℕ}
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hall : ∀ child : DirectionWord (n + 1),
      RootData.DepthFourLocalH3 package.core
        (package.level.state child) center) :
    Nonempty { next : BoundaryReflectionPackage (n + 1) package.level center //
      next.core ⊆ package.core } := by
  obtain ⟨family⟩ :=
    invariant.exists_succBoundaryFiniteJetFamily package hall
  obtain ⟨next, hcarrier⟩ := BoundaryReflectionPackage.nonemptyWithin
    family package.carrier_open package.center_mem_carrier
  exact ⟨⟨next, fun x hx ↦
    package.carrier_upper ⟨hcarrier hx, next.core_upper hx⟩⟩⟩

/-- A complete successor stage constructed solely from the current invariant,
reflection package, and tangential trace invariant.  The energy-source
package, all wordwise `H³` data, next reflection package, and successor trace
are all produced internally. -/
theorem exists_nextReflectionPackageWithTrace
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff)
      baseState U root level)
    (package : BoundaryReflectionPackage n level (T z))
    (hcore : package.core ⊆ U)
    (trace : TangentialTraceInvariant n level) :
    Nonempty { next : BoundaryReflectionPackage (n + 1) package.level (T z) //
      next.core ⊆ package.core } ∧
      TangentialTraceInvariant (n + 1) package.level := by
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let hac : ∀ i j, HasCompactSupport (a i j) := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact i j
  let has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane := fun i j ↦
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z data.center_boundary data.coefficientCutoff_smooth
        data.coefficientSupport_chart i j
  obtain ⟨S⟩ := invariant.exists_succEnergySourcePackage
    package hcore hac has
  have hall := invariant.succAll_localH3 e c z data package hcore
    trace.compact trace.zero S
  obtain ⟨next⟩ := invariant.exists_nextReflectionPackageWithCore package hall
  exact ⟨⟨next⟩, trace.succ package⟩

end BoundaryExpressionLevelInvariant

/-- One fully repeatable boundary-regularity stage: the exact recursive
source invariant, a reflection package whose core lies in its equation core,
and the all-tangential zero-trace datum needed by the next energy step. -/
structure BoundaryRegularityStage (n : ℕ)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ))
    (center : CoordinatePlane) where
  U : Set CoordinatePlane
  root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
    (pairToArrow.symm '' U)
  level : Level volume coordinateAxis n
  invariant : BoundaryExpressionLevelInvariant n a baseState U root level
  package : BoundaryReflectionPackage n level center
  core_subset : package.core ⊆ U
  trace : TangentialTraceInvariant n level

namespace BoundaryRegularityStage

/-- A regularity stage for the physical metric coefficient admits a complete
successor stage. -/
theorem succ
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (stage : BoundaryRegularityStage n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) baseState (T z)) :
    Nonempty (BoundaryRegularityStage (n + 1)
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) baseState (T z)) := by
  obtain ⟨⟨next, hnextCore⟩, nextTrace⟩ :=
    stage.invariant.exists_nextReflectionPackageWithTrace
      e c z data stage.package stage.core_subset stage.trace
  let hasCore : ∀ i j, ContDiffOn ℝ ∞
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff i j) stage.package.core :=
    fun i j ↦
      (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j).mono fun _x hx ↦
        HalfSpaceWithinApprox.open_upper_subset
          (stage.package.core_upper hx)
  exact ⟨
    { U := stage.package.core
      root := stage.invariant.succRoot stage.package stage.core_subset
      level := stage.package.level
      invariant := stage.invariant.succ stage.package stage.core_subset hasCore
      package := next
      core_subset := hnextCore
      trace := nextTrace }⟩

/-- Every finite number of boundary differentiations can be performed from a
single regularity stage. -/
theorem exists_iterate
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    {n : ℕ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    (stage : BoundaryRegularityStage n
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) baseState (T z)) :
    ∀ k : ℕ, Nonempty (BoundaryRegularityStage (n + k)
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) baseState (T z)) := by
  intro k
  induction k with
  | zero =>
      simpa using Nonempty.intro stage
  | succ k ih =>
      obtain ⟨current⟩ := ih
      obtain ⟨next⟩ := current.succ e c z data
      simpa [Nat.add_assoc] using Nonempty.intro next

end BoundaryRegularityStage

/-- The already closed physical depth-four level carries the initial
all-tangential trace invariant. -/
theorem RootData.DepthFourPackage.depthFourTangentialTraceInvariant
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    TangentialTraceInvariant 4 (transportedLevel (F.level e c z)) := by
  let word := BoundaryFiniteJetFamily.tangentialWord 4
  have hcompact : HasCompactSupport
      ((transportedLevel (F.level e c z)).state word).value := by
    change HasCompactSupport
      (transportedState (F.state e c z 1 1 1 1)).value
    exact transportedState_value_hasCompactSupport
      (F.state e c z 1 1 1 1)
      (F.state_value_hasCompactSupport e c z 1 1 1 1)
  refine { compact := hcompact, zero := ?_ }
  have H := F.tangential_valueTrace_zero e c z
  unfold RootData.DepthFourPackage.interiorApprox at H
  change valueTrace
    (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
      (transportedState (F.state e c z 1 1 1 1)) hcompact) =ᵐ[volume]
        (0 : ℝ → ℝ)
  convert H using 1

/-- The concrete depth-five construction supplies the initial repeatable
regularity stage. -/
theorem RootData.DepthFourPackage.exists_boundaryRegularityStageFive
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    Nonempty (BoundaryRegularityStage 5
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) data.state (T z)) := by
  obtain ⟨package, hcore⟩ :=
    F.exists_depthFiveReflectionPackageWithCore e c z
  obtain ⟨S⟩ := F.exists_depthFiveSourcePackage e c z package hcore
  obtain ⟨next, hnextCore⟩ :=
    F.exists_depthSixReflectionPackageWithCore e c z package hcore S
  let invariant := F.depthFiveExpressionLevelInvariant e c z package hcore
  let traceFour := F.depthFourTangentialTraceInvariant e c z
  let traceFive := traceFour.succ package
  exact ⟨
    { U := package.core
      root := F.depthFiveRootGradientLevelData e c z package hcore
      level := package.level
      invariant := invariant
      package := next
      core_subset := hnextCore
      trace := traceFive }⟩

/-- Boundary differentiation can be iterated to every finite order directly
from the geometric depth-four package. -/
theorem RootData.DepthFourPackage.exists_boundaryRegularityStage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (k : ℕ) :
    Nonempty (BoundaryRegularityStage (5 + k)
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) data.state (T z)) := by
  obtain ⟨stage⟩ := F.exists_boundaryRegularityStageFive e c z
  exact stage.exists_iterate e c z data k

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succNormal_localH3_of_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succNormal_localH3_of_tangential

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succAll_localH3_of_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succAll_localH3_of_tangential

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succAll_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succAll_localH3

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_nextReflectionPackageWithCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_nextReflectionPackageWithCore

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_nextReflectionPackageWithTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_nextReflectionPackageWithTrace

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryRegularityStage.exists_iterate

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_boundaryRegularityStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_boundaryRegularityStage

end AxiomCheck
