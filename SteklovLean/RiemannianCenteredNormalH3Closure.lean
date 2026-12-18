module

public import SteklovLean.HalfSpaceWithinDirectionalSource
public import SteklovLean.RiemannianCenteredTangentialH3Closure
public import SteklovLean.VariableEllipticDifferentiatedWeakEquation

@[expose] public section

/-!
# Pure normal closure of the boundary H³ equation

After the `001` component has been recovered, the original divergence
equation can be differentiated in the normal direction in the strict
interior.  The resulting source has a one-sided `L²` representative on the
closed half-plane, so the normal flux can be inverted once more at the
boundary.  This produces the remaining `000` component.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module Function Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCenteredNormalH3Closure

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox
open HalfSpaceBoundaryLimits HalfSpaceWithinApprox
open VariableEllipticWeakDivergence WeakDeriv

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T
local notation "ν" => volume.restrict upperHalfPlane

/-- Once `001` is available, normal differentiation of an equation with an
arbitrary first-order `L²` load and a second one-sided flux inversion produce
`000` on a smaller half-ball. -/
theorem close_of_load
    (hz : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {ρ : CoordinatePlane → ℝ} {dρ : Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (loadData : Approx ρ dρ)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (r : ℝ) (hr : 0 < r)
    (hplateau : ∀ x ∈ RiemannianCenteredTangentialH3Closure.centeredHalfBall
        (T z) r, ψ (q x) = 1)
    (htarget : ∀ x ∈ RiemannianCenteredTangentialH3Closure.centeredHalfBall
        (T z) r, q x ∈ (extChartAt I c).target)
    (H : Fin 2 → CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)))
    (htan : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (N : CoordinatePlane → ℝ)
    (hNL : MemLp N 2 (volume.restrict
      (closedBall (T z) (r / 2) ∩ upperHalfPlane)))
    (hnormal : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0)
      (ball (T z) (r / 2) ∩ openUpperHalfPlane))
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x) :
    let K := closedBall (T z) (r / 4) ∩ upperHalfPlane
    let U := ball (T z) (r / 4) ∩ openUpperHalfPlane
    ∃ P : CoordinatePlane → ℝ,
      MemLp P 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume
        (h 0 0) P (coordinateAxis 0) U := by
  dsimp only
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ
  let S₀ := RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r
  let K₀ := closedBall (T z) (r / 2) ∩ upperHalfPlane
  let U₀ := ball (T z) (r / 2) ∩ openUpperHalfPlane
  let S := RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) (r / 2)
  let K := closedBall (T z) (r / 4) ∩ upperHalfPlane
  let U := ball (T z) (r / 4) ∩ openUpperHalfPlane
  let R := fun x ↦ dρ 0 x + HalfSpaceWithinDirectionalSource.source a g h 0 x
  let J : Fin 2 → CoordinatePlane → ℝ := fun j ↦ h j 0
  let Q : Fin 2 → CoordinatePlane → ℝ := fun j ↦ Fin.cases N (fun _ ↦ H 0) j
  have hac (i j : Fin 2) : HasCompactSupport (a i j) :=
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z hψc i j
  have has (i j : Fin 2) : ContDiffOn ℝ ∞ (a i j) upperHalfPlane :=
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z hz hψ hψs i j
  have hU₀open : IsOpen U₀ := isOpen_ball.inter isOpen_upper
  have hUopen : IsOpen U := isOpen_ball.inter isOpen_upper
  have hSunique : UniqueDiffOn ℝ S :=
    RiemannianCenteredTangentialH3Closure.uniqueDiffOn_centeredHalfBall
      (T z) (r / 2)
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (T z) (r / 4)).inter_right isClosed_upper
  have hr42 : r / 4 < r / 2 := by linarith
  have hr2r : r / 2 < r := by linarith
  have hKS : K ⊆ S := by
    intro x hx
    exact ⟨hx.2, mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx.1) hr42)⟩
  have hUK : U ⊆ K := fun x hx ↦
    ⟨ball_subset_closedBall hx.1, open_upper_subset hx.2⟩
  have hUS : U ⊆ interior S :=
    interior_maximal (hUK.trans hKS) hUopen
  have hUU₀ : U ⊆ U₀ := by
    intro x hx
    exact ⟨mem_ball.mpr ((mem_ball.mp hx.1).trans hr42), hx.2⟩
  have hU₀S₀ : U₀ ⊆ S₀ := by
    intro x hx
    exact ⟨open_upper_subset hx.2, mem_ball.mpr ((mem_ball.mp hx.1).trans hr2r)⟩
  have hSS₀ : S ⊆ S₀ := by
    intro x hx
    exact ⟨hx.1, mem_ball.mpr ((mem_ball.mp hx.2).trans hr2r)⟩
  have haS (i j : Fin 2) : ContDiffOn ℝ 1 (a i j) S :=
    ((has i j).of_le (by norm_num)).mono (hSS₀.trans inter_subset_left)
  have hn : ∀ x ∈ S, a 0 0 x ≠ 0 := by
    intro x hx
    change RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ 0 0 x ≠ 0
    rw [RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (hplateau x (hSS₀ hx)) 0 0]
    exact (RiemannianCenteredFluxRegularity.diagonal_pos e c z 0
      (htarget x (hSS₀ hx))).ne'
  have hweak (j i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (g j) (h j i) (coordinateAxis i) U₀ :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx
      (HalfSpaceInteriorApproxFirstDerivative.firstDerivativeApprox base j) i).restrict
        (fun _ hx ↦ hx.2)
  have haU₀ (i j : Fin 2) : ContDiffOn ℝ 2 (a i j) U₀ :=
    ((has i j).of_le (by norm_num)).mono (fun _ hx ↦ open_upper_subset hx.2)
  have hfluxG (i : Fin 2) : MemLp (flux a g i) 2 ν :=
    HalfSpaceWithinFluxFirstApproximation.flux_memLp_upper
      a g hac has base.first_memLp i
  have horigLocal : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U₀ →
      (∑ i : Fin 2, ∫ x,
        flux a g i x * fderiv ℝ φ x (coordinateAxis i)) =
          ∫ x, ρ x * φ x := by
    intro φ hφ hφc hφU
    have hsUpper : tsupport φ ⊆ upperHalfPlane := fun x hx ↦
      open_upper_subset (hφU hx).2
    have hzero : ∀ t, φ (boundaryPoint t) = 0 := by
      intro t
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact (not_lt_of_ge (show 0 ≤ (boundaryPoint t) 0 by simp [boundaryPoint]))
        (show 0 < (boundaryPoint t) 0 from (hφU ht).2)
    have ho := horig φ hφ hφc hzero (fun x hx ↦ hU₀S₀ (hφU hx.1))
    have hzD (i : Fin 2) (x : CoordinatePlane) (hx : x ∉ tsupport φ) :
        fderiv ℝ φ x (coordinateAxis i) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
        (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      exact fun hy ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) hy)
    have hwhole :
        (∫ x, ∑ i : Fin 2, flux a g i x *
            fderiv ℝ φ x (coordinateAxis i)) =
          ∫ x in upperHalfPlane, ∑ i : Fin 2, flux a g i x *
            fderiv ℝ φ x (coordinateAxis i) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      simp only [Fin.sum_univ_two, hzD 0 x (fun hxt ↦ hx (hsUpper hxt)),
        hzD 1 x (fun hxt ↦ hx (hsUpper hxt)), mul_zero, add_zero]
    have hright : (∫ x, ρ x * φ x) =
        ∫ x in upperHalfPlane, ρ x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (hsUpper hxt)), mul_zero]
    have hint (i : Fin 2) : Integrable
        (fun x ↦ flux a g i x * fderiv ℝ φ x (coordinateAxis i)) volume :=
      integrable_mul_fderiv_test_of_memLp_restrict (coordinateAxis i)
        ((hfluxG i).mono_measure (Measure.restrict_mono hsUpper le_rfl))
        hφ hφc Subset.rfl
    rw [← integral_finset_sum _ (fun i _ ↦ hint i), hwhole, hright]
    exact ho
  have hρweak : HasWeakLineDerivAtOnLocallyL2 volume
      ρ (dρ 0) (coordinateAxis 0) U₀ :=
    (HalfSpaceWeakFirstCalculus.weakLine_of_approx loadData 0).restrict
      (fun _ hx ↦ hx.2)
  have horigLocal' : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U₀ →
      (∑ i : Fin 2, ∫ x,
        fderiv ℝ φ x (coordinateAxis i) * flux a g i x) =
          ∫ x, φ x * ρ x := by
    intro φ hφ hφc hφU
    simpa only [mul_comm] using
      horigLocal φ hφ hφc hφU
  have hlocal :=
    VariableEllipticDifferentiatedWeakEquation.equationOnLocallyL2_smooth
      hU₀open coordinateAxis 0 a g h ρ (dρ 0) haU₀ hweak hρweak
        horigLocal'
  have hsymm : h 1 0 =ᵐ[ν] h 0 1 :=
    HalfSpaceGreenTangentialTrace.second_symm (toUpperGreenW22Data base) 1 0
  have hsymmU₀ : ∀ᵐ x ∂volume, x ∈ U₀ → h 1 0 x = h 0 1 x := by
    have hm := (ae_restrict_iff' measurableSet_upperHalfPlane).mp hsymm
    filter_upwards [hm] with x hx hxU
    exact hx (open_upper_subset hxU.2)
  have hn01 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 1) N (coordinateAxis 0) U₀ :=
    hnormal.congr_ae_on hsymmU₀ (.of_forall fun _ _ ↦ rfl)
  have ht00 : HasWeakLineDerivAtOnLocallyL2 volume
      (h 0 0) N (coordinateAxis 1) U₀ :=
    WeakMixedDerivativeRecovery.recover volume (hweak 0 1) (hweak 0 0) hn01
  have hKsubK₀ : K ⊆ K₀ := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (le_of_lt hr42) hx.1, hx.2⟩
  have hNLK : MemLp N 2 (volume.restrict K) :=
    hNL.mono_measure (Measure.restrict_mono hKsubK₀ le_rfl)
  have hmeasure : (ν).restrict (closedBall (T z) r) =
      volume.restrict (closedBall (T z) r ∩ upperHalfPlane) := by
    rw [Measure.restrict_restrict measurableSet_closedBall]
  have hHLK : MemLp (H 0) 2 (volume.restrict K) := by
    have hH0 := hHL 0
    rw [hmeasure] at hH0
    have hKr : K ⊆ closedBall (T z) r ∩ upperHalfPlane := by
      intro x hx
      exact ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
    exact hH0.mono_measure (Measure.restrict_mono hKr le_rfl)
  have hJL (j : Fin 2) : MemLp (J j) 2 (volume.restrict K) :=
    (base.second_memLp j 0).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  have hQL (j : Fin 2) : MemLp (Q j) 2 (volume.restrict K) := by
    fin_cases j
    · exact hNLK
    · exact hHLK
  have hRν : MemLp R 2 ν := by
    exact (loadData.first_memLp 0).add
      (HalfSpaceWithinDirectionalSource.memLp base a hac has 0)
  have hRL : MemLp R 2 (volume.restrict K) :=
    hRν.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hJtan (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (J j) (Q j) (coordinateAxis 1) U := by
    fin_cases j
    · exact ht00.restrict hUU₀
    · exact (htan 0).restrict (fun x hx ↦
        ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx.1), hx.2⟩)
  have hJmixed : HasWeakLineDerivAtOnLocallyL2 volume
      (J 1) N (coordinateAxis 0) U := hnormal.restrict hUU₀
  have hfluxJ (i : Fin 2) : MemLp (flux a J i) 2 ν :=
    HalfSpaceWithinFluxFirstApproximation.flux_memLp_upper
      a J hac has (fun j ↦ base.second_memLp j 0) i
  have he (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x * J j x) *
          fderiv ℝ φ x (coordinateAxis i)) = ∫ x, R x * φ x := by
    have hφU₀ : tsupport φ ⊆ U₀ := hφU.trans hUU₀
    have hd := hlocal.2 φ hφ hφc hφU₀
    have hint (i : Fin 2) : Integrable
        (fun x ↦ flux a J i x * fderiv ℝ φ x (coordinateAxis i)) volume :=
      integrable_mul_fderiv_test_of_memLp_restrict (coordinateAxis i)
        ((hfluxJ i).mono_measure (Measure.restrict_mono
          (fun x hx ↦ open_upper_subset (hφU hx).2) le_rfl))
        hφ hφc Subset.rfl
    calc
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x * J j x) *
          fderiv ℝ φ x (coordinateAxis i)) =
          ∑ i : Fin 2, ∫ x, flux a J i x *
            fderiv ℝ φ x (coordinateAxis i) := by
              simpa only [flux] using integral_finset_sum _ (fun i _ ↦ hint i)
      _ = ∫ x,
          VariableEllipticDifferentiatedWeakEquation.differentiatedSource
            coordinateAxis (coordinateAxis 0) a g h (dρ 0) x * φ x := by
            simpa only [mul_comm] using hd
      _ = ∫ x, R x * φ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x ↦ by
          by_cases hxφ : φ x = 0
          · simp [hxφ]
          · have hxU := hφU (subset_tsupport _ hxφ)
            change
              VariableEllipticDifferentiatedWeakEquation.differentiatedSource
                  coordinateAxis (coordinateAxis 0) a g h (dρ 0) x * φ x =
                R x * φ x
            dsimp only [R]
            rw [show HalfSpaceWithinDirectionalSource.source a g h 0 x =
              LocalVariableEllipticDifferentiatedEquation.source 0 a g h x from
                HalfSpaceWithinDirectionalSource.eq_local_source a g h 0 hxU.2]
            have hsourceEq :
                VariableEllipticDifferentiatedWeakEquation.differentiatedSource
                    coordinateAxis (coordinateAxis 0) a g h (dρ 0) x =
                  dρ 0 x +
                    LocalVariableEllipticDifferentiatedEquation.source
                      0 a g h x := by
              unfold
                VariableEllipticDifferentiatedWeakEquation.differentiatedSource
                VariableEllipticWeakDivergence.source
                VariableEllipticDifferentiatedWeakEquation.coefficientDirectionalDerivative
                LocalVariableEllipticDifferentiatedEquation.source
                LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
              simp only [Fin.sum_univ_two]
              ring
            exact congrArg (fun t : ℝ ↦ t * φ x) hsourceEq
  have hclose := BoundaryNormalDerivativeClosure.close
    hKcompact hKS hSunique hUopen hUK hUS a J Q R N
      haS hn hJL hQL hRL hNLK hJtan hJmixed he
  exact ⟨_, hclose⟩

/-- Homogeneous specialization of `close_of_load`. -/
theorem close
    (hz : z ∈ frontier (range I))
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (base : InteriorApprox f g h)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (r : ℝ) (hr : 0 < r)
    (hplateau : ∀ x ∈ RiemannianCenteredTangentialH3Closure.centeredHalfBall
        (T z) r, ψ (q x) = 1)
    (htarget : ∀ x ∈ RiemannianCenteredTangentialH3Closure.centeredHalfBall
        (T z) r, q x ∈ (extChartAt I c).target)
    (H : Fin 2 → CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)))
    (htan : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (N : CoordinatePlane → ℝ)
    (hNL : MemLp N 2 (volume.restrict
      (closedBall (T z) (r / 2) ∩ upperHalfPlane)))
    (hnormal : HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 0) N (coordinateAxis 0)
      (ball (T z) (r / 2) ∩ openUpperHalfPlane))
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) = 0) :
    let K := closedBall (T z) (r / 4) ∩ upperHalfPlane
    let U := ball (T z) (r / 4) ∩ openUpperHalfPlane
    ∃ P : CoordinatePlane → ℝ,
      MemLp P 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume
        (h 0 0) P (coordinateAxis 0) U := by
  have horig' : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        RiemannianCenteredTangentialH3Closure.centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, (0 : CoordinatePlane → ℝ) x * φ x := by
    intro φ hφ hφc hφzero hφsupport
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      horig φ hφ hφc hφzero hφsupport
  exact close_of_load e c z hz base HalfSpaceWeakFirstApprox.zero
    ψ hψ hψc hψs r hr hplateau htarget H hHL htan N hNL hnormal horig'

end SteklovLean.RiemannianCenteredNormalH3Closure

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCenteredNormalH3Closure.close_of_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredNormalH3Closure.close_of_load

/-- info: 'SteklovLean.RiemannianCenteredNormalH3Closure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredNormalH3Closure.close

end AxiomCheck
