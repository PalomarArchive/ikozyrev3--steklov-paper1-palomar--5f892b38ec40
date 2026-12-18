module

public import SteklovLean.OriginalCenteredFluxRegularity
public import SteklovLean.RobinTangentWeakDerivatives
public import SteklovLean.HalfSpaceMixedWeakBridge

@[expose] public section

noncomputable section
open Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.OriginalCenteredLocalHessian
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open FullChartAffineWeakJet ImmersionCoordinates ImmersionFluxDerivatives
open WeakDeriv

/-- One scalar and its literal first readings have all weak second readings
in L2 on a closed half-ball. The weak identities use interior tests, while
integrability reaches the physical boundary. Both first and second identities
refer to the same fields. -/
def LocalHessian (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (z : CoordinatePlane) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    let K := Metric.closedBall z s ∩ upperHalfPlane
    let U := Metric.ball z s ∩ openUpperHalfPlane
    ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
      MemLp v 2 (volume.restrict K) ∧ ∀ i : Fin 2,
        MemLp (J i) 2 (volume.restrict K) ∧
        HasWeakLineDerivAtOnLocallyL2 volume v (J i) (coordinateAxis i) U ∧
        ∀ j : Fin 2, MemLp (H i j) 2 (volume.restrict K) ∧
          HasWeakLineDerivAtOnLocallyL2 volume (J i) (H i j) (coordinateAxis j) U

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Recover mixed and pure normal derivatives from a common first
approximation, raw tangential derivatives and the actual harmonic equation.
All coefficient regularity and normal ellipticity come from the original
immersion. A cutoff plateau supplies a genuine compact chart half-ball. -/
theorem of_tangent (F : C2Immersion (M := M) I) (c : M) (z : E)
    (η V v : CoordinatePlane → ℝ) (J Jraw : Fin 2 → CoordinatePlane → ℝ)
    (S : HalfSpaceWeakFirstApprox.Approx V J) :
    let T := AffineHaarWeakTransport.affine (coordinateFrame e) (-coordinateFrame e z)
    (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) →
    (∀ x ∈ tsupport η ∩ upperHalfPlane,
      T.symm x ∈ (extChartAt I c).target ∧ V x = v x ∧ ∀ i, J i x = Jraw i x) →
    RobinTangentWeakDerivatives.LocalDerivatives Jraw (T z) →
    (∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2,
        fluxCoeff F b c i j ((extChartAt I c).symm (T.symm x)) * Jraw j x) *
        fderiv ℝ φ x (coordinateAxis i)) = 0) →
    LocalHessian v Jraw (T z) := by
  intro T hone hread htangent he
  obtain ⟨r, Q, hr, _hQ, H, hH⟩ := htangent
  obtain ⟨ε, hε, hηball⟩ := Metric.eventually_nhds_iff.mp hone
  let s := min r (ε/2)
  have hs : 0 < s := lt_min hr (by positivity)
  let K := Metric.closedBall (T z) s ∩ upperHalfPlane
  let U := Metric.ball (T z) s ∩ openUpperHalfPlane
  have hK : IsCompact K := (isCompact_closedBall (T z) s).inter_right isClosed_upper
  have hKr : K ⊆ Metric.closedBall (T z) r := fun _ hx ↦
    Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hx.1).trans (min_le_left r (ε/2)))
  have hKU : K ⊆ upperHalfPlane := inter_subset_right
  have hUK : U ⊆ K := fun x hx ↦
    ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.1).le,
      (show 0 ≤ x 0 from (show 0 < x 0 from hx.2).le)⟩
  have hU : IsOpen U := Metric.isOpen_ball.inter HalfSpaceWithinApprox.isOpen_upper
  have hKη : K ⊆ tsupport η ∩ upperHalfPlane := by
    intro x hx
    have hηx : η x = 1 := hηball (lt_of_le_of_lt
      (hx.1.trans (min_le_right _ _)) (half_lt_self hε))
    exact ⟨subset_tsupport η (by change η x ≠ 0; rw [hηx]; norm_num), hx.2⟩
  have hKS : K ⊆ T.symm ⁻¹' (extChartAt I c).target := fun x hx ↦ (hread x (hKη hx)).1
  have hUS : U ⊆ interior (T.symm ⁻¹' (extChartAt I c).target) :=
    interior_maximal (hUK.trans hKS) hU
  have hUr : U ⊆ Metric.closedBall (T z) r ∩ openUpperHalfPlane :=
    fun _ hx ↦ ⟨hKr (hUK hx), hx.2⟩
  have hJL (i : Fin 2) : MemLp (Jraw i) 2 (volume.restrict K) := by
    have h := ((hH i).1).restrict K
    rw [Measure.restrict_restrict_of_subset hKr, Measure.restrict_restrict_of_subset hKU] at h
    exact h
  have hHL (i : Fin 2) : MemLp (H i) 2 (volume.restrict K) := by
    have h := ((hH i).2.1).restrict K
    rw [Measure.restrict_restrict_of_subset hKr, Measure.restrict_restrict_of_subset hKU] at h
    exact h
  have hvL : MemLp v 2 (volume.restrict K) := by
    apply (S.value_memLp.mono_measure (Measure.restrict_mono hKU le_rfl)).ae_eq
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hread x (hKη hx)).2.1
  have hfirst (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume v (Jraw i) (coordinateAxis i) U := by
    apply ((HalfSpaceWeakFirstCalculus.weakLine_of_approx S i).restrict inter_subset_right).congr_ae_on
    · exact Eventually.of_forall (fun x hx ↦ (hread x (hKη (hUK hx))).2.1)
    · exact Eventually.of_forall (fun x hx ↦ (hread x (hKη (hUK hx))).2.2 i)
  have htan (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume (Jraw i) (H i) (coordinateAxis 1) U :=
    (HalfSpaceMixedWeakBridge.interior (coordinateAxis 1) (hH i).1 (hH i).2.1
      (fun φ hφ hc hφs ↦ ((hH i).2.2.2 φ hφ hc hφs).2.2)).restrict hUr
  have hmixed := WeakMixedDerivativeRecovery.recover volume (hfirst 0) (hfirst 1) (htan 0)
  have hzero : MemLp (fun _ : CoordinatePlane ↦ (0 : ℝ)) 2 (volume.restrict K) := MemLp.zero'
  have hnormal := OriginalCenteredFluxRegularity.close e F c z hK hKS hU hUK hUS
    Jraw H (fun _ ↦ 0) (H 0) hJL hHL hzero (hHL 0) htan hmixed (by
      intro φ hφ hc hφs
      have htarget : tsupport φ ⊆ (T '' (extChartAt I c).target) ∩ openUpperHalfPlane := by
        intro x hx
        have hxU := hφs hx
        exact ⟨⟨T.symm x, hKS (hUK hxU), T.apply_symm_apply x⟩, hxU.2⟩
      simpa only [zero_mul, integral_zero] using he φ hφ hc htarget)
  obtain ⟨N, hNL, hN⟩ : ∃ N : CoordinatePlane → ℝ, MemLp N 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume (Jraw 0) N (coordinateAxis 0) U := ⟨_, hnormal⟩
  let A := fun (i j : Fin 2) ↦ if j = 1 then H i else if i = 0 then N else H 0
  refine ⟨s, hs, A, hvL, ?_⟩
  intro i
  refine ⟨hJL i, hfirst i, ?_⟩
  intro j
  fin_cases i <;> fin_cases j
  · simpa [A] using And.intro hNL hN
  · simpa [A] using And.intro (hHL 0) (htan 0)
  · simpa [A] using And.intro (hHL 0) hmixed
  · simpa [A] using And.intro (hHL 1) (htan 1)

end SteklovLean.OriginalCenteredLocalHessian

/-- info: 'SteklovLean.OriginalCenteredLocalHessian.LocalHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredLocalHessian.LocalHessian

/-- info: 'SteklovLean.OriginalCenteredLocalHessian.of_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalCenteredLocalHessian.of_tangent
