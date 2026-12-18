module

public import SteklovLean.RobinDoubleDifferenceLimit
public import SteklovLean.RobinDifferenceFluxEquation
public import SteklovLean.HalfSpaceWeakFirstTrace

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.RobinWeakDifferenceEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- A retained common first-order approximation, its literal L2 trace,
and the shifted balance at every small step. All slots are specified functions;
this proposition asserts neither boundary H1 nor a uniform second-derivative estimate. -/
def LocalIdentity (A : Fin 2 → CoordinatePlane → ℝ) (m r : ℝ → ℝ)
    (η V : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (u : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ S : HalfSpaceWeakFirstApprox.Approx V J,
    (HalfSpaceWeakFirstTrace.trace S : ℝ → ℝ) =ᵐ[volume] u ∧
    ∀ a : ℝ, ‖boundaryPoint (-a)‖ < δ →
      let L := fun i x ↦ (η x)^2 * difference (J i) a x +
        fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i) * difference V a x
      let q := fun t ↦ (η (boundaryPoint t))^2 * BoundaryLineDifference.difference u a t
      Integrable (fun x ↦ ∑ i : Fin 2, difference (A i) a x * L i x) ν ∧
      Integrable (fun t ↦ BoundaryLineDifference.difference m a t * q t) volume ∧
      Integrable (fun t ↦ BoundaryLineDifference.difference r a t * q t) volume ∧
      (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x * L i x) +
        (∫ t, BoundaryLineDifference.difference m a t * q t) =
          ∫ t, BoundaryLineDifference.difference r a t * q t

/-- Starting with only a compact weak first jet and its actual L2 trace,
construct the common smooth approximation and derive the shifted Robin
balance. No approximation, second derivative or H1 trace is an input. -/
theorem of_weak_first (A : Fin 2 → CoordinatePlane → ℝ) (m r : ℝ → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hm : MemLp m 2 volume) (hr : MemLp r 2 volume)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {V : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ} {u : ℝ → ℝ}
    (hV : MemLp V 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume V (J i) (coordinateAxis i) openUpperHalfPlane)
    (hVc : HasCompactSupport (upperHalfPlane.indicator V))
    (hu : MemLp u 2 volume)
    (htrace : (HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc : ℝ → ℝ) =ᵐ[volume] u)
    (a : ℝ)
    (heq : ∀ v : CoordinatePlane → ℝ, ContDiffOn ℝ 2 v upperHalfPlane → HasCompactSupport v →
      let φ := difference (fun x ↦ (η x)^2 * difference v a x) (-a)
      (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * withinPartial φ i x) +
        (∫ t, m t * φ (boundaryPoint t)) = ∫ t, r t * φ (boundaryPoint t)) :
    let L := fun i x ↦ (η x)^2 * difference (J i) a x +
      fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i) * difference V a x
    let w := fun t ↦ (η (boundaryPoint t))^2 * BoundaryLineDifference.difference u a t
    Integrable (fun x ↦ ∑ i : Fin 2, difference (A i) a x * L i x) ν ∧
    Integrable (fun t ↦ BoundaryLineDifference.difference m a t * w t) volume ∧
    Integrable (fun t ↦ BoundaryLineDifference.difference r a t * w t) volume ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x * L i x) +
      (∫ t, BoundaryLineDifference.difference m a t * w t) =
        ∫ t, BoundaryLineDifference.difference r a t * w t := by
  intro L w
  let S := HalfSpaceWeakFirstApprox.approx hV hJ H hVc
  have hs (n : ℕ) : ContDiffOn ℝ 2 (S.seq n) upperHalfPlane :=
    ((S.seq_contDiff n).of_le (by simp)).contDiffOn
  have htd (i : Fin 2) : Tendsto (fun n ↦ (eLpNorm
      (fun x ↦ withinPartial (S.seq n) i x - J i x) 2 ν).toReal) atTop (𝓝 0) := by
    apply (S.tendsto_first i).congr
    intro n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [withinPartial, ((S.seq_contDiff n).differentiable (by simp) x).fderivWithin
      (uniqueDiffOn_upper x hx)]
  have htb : Tendsto (fun n ↦ (eLpNorm
      (fun t ↦ S.seq n (boundaryPoint t) - u t) 2 volume).toReal) atTop (𝓝 0) := by
    apply (HalfSpaceWeakFirstTrace.tendsto_boundary S).congr
    intro n
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [htrace] with t ht
    change S.seq n (boundaryPoint t) - HalfSpaceWeakFirstTrace.weakTrace hV hJ H hVc t = _
    rw [ht]
  have hlim := RobinDoubleDifferenceLimit.equation A m r hA hm hr η hη hηc
    hs S.seq_hasCompactSupport S.seq_value_memLp hV hJ hu S.tendsto_value htd htb a
    (fun n ↦ heq (S.seq n) (hs n) (S.seq_hasCompactSupport n))
  let c := fun x ↦ (η x)^2
  have hc : ContDiff ℝ 1 c := (hη.pow 2).of_le (by norm_num)
  have hcc : HasCompactSupport c := by
    have h : HasCompactSupport (fun x ↦ η x * η x) := hηc.mul_left (f := η)
    simpa only [c, pow_two] using h
  have hct : MemLp c ⊤ ν := hc.continuous.memLp_top_of_hasCompactSupport hcc ν
  have hdc (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ c x (coordinateAxis i)) ⊤ ν :=
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hcc.fderiv_apply ℝ (coordinateAxis i)) ν
  have hL (i : Fin 2) : MemLp (L i) 2 ν :=
    (hct.fun_mul (memLp (hJ i) a)).add ((hdc i).fun_mul (memLp hV a))
  have hcb : MemLp (fun t ↦ (η (boundaryPoint t))^2) ⊤ volume :=
    memLp_boundary hc.continuous.continuousOn hcc ⊤
  have hw : MemLp w 2 volume := hcb.fun_mul (BoundaryLineDifference.memLp hu a)
  exact RobinDifferenceFluxEquation.transfer A L m r w hA hL hm hr hw a hlim.2.2.2

end SteklovLean.RobinWeakDifferenceEquation

/-- info: 'SteklovLean.RobinWeakDifferenceEquation.LocalIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinWeakDifferenceEquation.LocalIdentity

/-- info: 'SteklovLean.RobinWeakDifferenceEquation.of_weak_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinWeakDifferenceEquation.of_weak_first
