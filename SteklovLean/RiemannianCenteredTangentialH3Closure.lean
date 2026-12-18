module

public import SteklovLean.HalfSpaceWithinVariableEllipticTangentialEquation
public import SteklovLean.RiemannianCenteredSmoothFluxCoefficients
public import SteklovLean.RiemannianCenteredFluxRegularity

@[expose] public section

/-!
# Normal closure of the tangential boundary H³ equation

This is the analytic bridge from the two tangential third derivatives to the
`001` component.  It differentiates the localized divergence equation in the
tangential direction and applies the existing one-sided normal inversion on
a smaller half-ball.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module Function Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianCenteredTangentialH3Closure

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox
open HalfSpaceBoundaryLimits HalfSpaceWithinApprox
open HalfSpaceWithinVariableEllipticTangentialEquation
open VariableEllipticWeakDivergence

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
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "q" => Homeomorph.symm T
local notation "ν" => volume.restrict upperHalfPlane

/-- A half-ball in the actual `Fin 2 → ℝ` boundary coordinate type. -/
def centeredHalfBall (p : CoordinatePlane) (r : ℝ) : Set CoordinatePlane :=
  upperHalfPlane ∩ ball p r

theorem uniqueDiffOn_centeredHalfBall (p : CoordinatePlane) (r : ℝ) :
    UniqueDiffOn ℝ (centeredHalfBall p r) :=
  uniqueDiffOn_upper.inter isOpen_ball

/-- The differentiated tangential equation with an arbitrary first-order
`L²` load determines the missing normal derivative of `h 1 0` on a smaller
half-ball.  All coefficient regularity and normal ellipticity come from the
intrinsic metric. -/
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
    (hplateau : ∀ x ∈ centeredHalfBall (T z) r,
      ψ (q x) = 1)
    (htarget : ∀ x ∈ centeredHalfBall (T z) r,
      q x ∈ (extChartAt I c).target)
    (H : Fin 2 → CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)))
    (htan : ∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, ρ x * φ x) :
    let K := closedBall (T z) (r / 2) ∩ upperHalfPlane
    let U := ball (T z) (r / 2) ∩ openUpperHalfPlane
    ∃ N : CoordinatePlane → ℝ,
      MemLp N 2 (volume.restrict K) ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (h 1 0) N (coordinateAxis 0) U := by
  dsimp only
  let a := RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ
  let S := centeredHalfBall (T z) r
  let K := closedBall (T z) (r / 2) ∩ upperHalfPlane
  let U := ball (T z) (r / 2) ∩ openUpperHalfPlane
  let R := differentiatedSource a g h (dρ 1)
  have hac (i j : Fin 2) : HasCompactSupport (a i j) :=
    RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z hψc i j
  have has (i j : Fin 2) : ContDiffOn ℝ ∞ (a i j) upperHalfPlane :=
    RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
      e c z hz hψ hψs i j
  have hSupper : S ⊆ upperHalfPlane := inter_subset_left
  have hSopenBall : S ⊆ ball (T z) r := inter_subset_right
  have hKcompact : IsCompact K :=
    (isCompact_closedBall (T z) (r / 2)).inter_right isClosed_upper
  have hKS : K ⊆ S := by
    intro x hx
    refine ⟨hx.2, ?_⟩
    have hxr : dist x (T z) ≤ r / 2 := by
      simpa only [mem_closedBall] using hx.1
    have hr2 : r / 2 < r := by linarith
    exact mem_ball.mpr (lt_of_le_of_lt hxr hr2)
  have hUopen : IsOpen U := isOpen_ball.inter isOpen_upper
  have hUK : U ⊆ K := by
    intro x hx
    exact ⟨ball_subset_closedBall hx.1, open_upper_subset hx.2⟩
  have hUS : U ⊆ interior S :=
    interior_maximal (hUK.trans hKS) hUopen
  have hSunique : UniqueDiffOn ℝ S :=
    uniqueDiffOn_centeredHalfBall (T z) r
  have haS (i j : Fin 2) : ContDiffOn ℝ 1 (a i j) S :=
    ((has i j).of_le (by norm_num)).mono hSupper
  have hn : ∀ x ∈ S, a 0 0 x ≠ 0 := by
    intro x hx
    change RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ 0 0 x ≠ 0
    have heq := RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
      e c z (hplateau x hx) 0 0
    rw [heq]
    exact (RiemannianCenteredFluxRegularity.diagonal_pos e c z 0
      (htarget x hx)).ne'
  have hhalf : r / 2 ≤ r := by linarith
  have hballSub : closedBall (T z) (r / 2) ⊆ closedBall (T z) r :=
    closedBall_subset_closedBall hhalf
  have hmeasure : (ν).restrict (closedBall (T z) (r / 2)) =
      volume.restrict K := by
    rw [Measure.restrict_restrict measurableSet_closedBall]
  have hHLK (i : Fin 2) : MemLp (H i) 2 (volume.restrict K) := by
    rw [← hmeasure]
    exact (hHL i).mono_measure
      (Measure.restrict_mono hballSub (le_refl ν))
  have hJLK (i : Fin 2) : MemLp (h 1 i) 2 (volume.restrict K) := by
    exact (base.second_memLp 1 i).mono_measure
      (Measure.restrict_mono inter_subset_right (le_refl volume))
  have htanU (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1) U := by
    apply (htan i).restrict
    intro x hx
    exact ⟨hballSub (ball_subset_closedBall hx.1), hx.2⟩
  have hmixedU : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0) U := by
    apply hmixed.restrict
    intro x hx
    exact ⟨hballSub (ball_subset_closedBall hx.1), hx.2⟩
  have hRupper : MemLp R 2 ν := by
    simpa only [R] using
      differentiatedSource_memLp base a hac has loadData
  have hRK : MemLp R 2 (volume.restrict K) := by
    exact hRupper.mono_measure
      (Measure.restrict_mono inter_subset_right (le_refl volume))
  have hdiff (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) :
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
            fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, R x * φ x := by
    have hzero : ∀ t, φ (boundaryPoint t) = 0 := by
      intro t
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      exact (not_lt_of_ge (show 0 ≤ (boundaryPoint t) 0 by simp [boundaryPoint]))
        (show 0 < (boundaryPoint t) 0 from (hφs ht).2)
    have horig' : ∀ ψ : CoordinatePlane → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → (∀ t, ψ (boundaryPoint t) = 0) →
        tsupport ψ ∩ upperHalfPlane ⊆ S →
        (∫ x in upperHalfPlane,
            ∑ i : Fin 2, flux a g i x * fderiv ℝ ψ x (coordinateAxis i)) =
          ∫ x in upperHalfPlane, ρ x * ψ x := by
      intro ψ hψ' hψc' hψzero hψsupport
      exact horig ψ hψ' hψc' hψzero hψsupport
    apply HalfSpaceWithinVariableEllipticTangentialEquation.equation
      base a hac has loadData S horig' φ hφ hφc hzero
    intro x hx
    exact hKS (hUK (hφs hx.1))
  have hsymm : ∀ᵐ x ∂ν, ∀ j : Fin 2, h 1 j x = h j 1 x := by
    have hm := HalfSpaceGreenTangentialTrace.second_symm
      (toUpperGreenW22Data base) 1 0
    filter_upwards [hm] with x hx
    intro j
    fin_cases j
    · exact hx
    · rfl
  have heq (φ : CoordinatePlane → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) :
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x * h 1 j x) *
          fderiv ℝ φ x (coordinateAxis i)) = ∫ x, R x * φ x := by
    have hzD (i : Fin 2) (x : CoordinatePlane) (hx : x ∉ tsupport φ) :
        fderiv ℝ φ x (coordinateAxis i) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
        (f := fun y ↦ fderiv ℝ φ y (coordinateAxis i))
      exact fun hy ↦ hx ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i)) hy)
    have hsUpper : tsupport φ ⊆ upperHalfPlane := by
      intro x hx
      exact open_upper_subset (hφs hx).2
    have hleft :
        (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x * h 1 j x) *
            fderiv ℝ φ x (coordinateAxis i)) =
          ∫ x in upperHalfPlane,
            ∑ i : Fin 2, flux a (fun j ↦ h 1 j) i x *
              fderiv ℝ φ x (coordinateAxis i) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · rfl
      · intro x hx
        simp only [Fin.sum_univ_two, hzD 0 x (fun hxt ↦ hx (hsUpper hxt)),
          hzD 1 x (fun hxt ↦ hx (hsUpper hxt)), mul_zero, add_zero]
    have hright : (∫ x, R x * φ x) =
        ∫ x in upperHalfPlane, R x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hxt ↦ hx (hsUpper hxt)), mul_zero]
    rw [hleft, hright]
    calc
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux a (fun j ↦ h 1 j) i x *
            fderiv ℝ φ x (coordinateAxis i)) =
          ∫ x in upperHalfPlane,
            ∑ i : Fin 2, flux a (fun j ↦ h j 1) i x *
              fderiv ℝ φ x (coordinateAxis i) := by
            apply integral_congr_ae
            filter_upwards [hsymm] with x hx
            simp only [flux, Fin.sum_univ_two, hx]
      _ = ∫ x in upperHalfPlane, R x * φ x := hdiff φ hφ hφc hφs
  have hclose := BoundaryNormalDerivativeClosure.close
    hKcompact hKS hSunique hUopen hUK hUS a (fun i ↦ h 1 i) H R (H 0)
      haS hn hJLK hHLK hRK (hHLK 0) htanU hmixedU heq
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
    (hplateau : ∀ x ∈ centeredHalfBall (T z) r,
      ψ (q x) = 1)
    (htarget : ∀ x ∈ centeredHalfBall (T z) r,
      q x ∈ (extChartAt I c).target)
    (H : Fin 2 → CoordinatePlane → ℝ)
    (hHL : ∀ i, MemLp (H i) 2 ((ν).restrict (closedBall (T z) r)))
    (htan : ∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 i) (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (hmixed : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h 1 1) (H 0) (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane))
    (horig : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆
        centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) = 0) :
    let K := closedBall (T z) (r / 2) ∩ upperHalfPlane
    let U := ball (T z) (r / 2) ∩ openUpperHalfPlane
    ∃ N : CoordinatePlane → ℝ,
      MemLp N 2 (volume.restrict K) ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (h 1 0) N (coordinateAxis 0) U := by
  have horig' : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ centeredHalfBall (T z) r →
      (∫ x in upperHalfPlane,
          ∑ i : Fin 2, flux
            (RiemannianCenteredSmoothFluxCoefficients.coefficient e c z ψ)
              g i x * fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, (0 : CoordinatePlane → ℝ) x * φ x := by
    intro φ hφ hφc hφzero hφsupport
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using
      horig φ hφ hφc hφzero hφsupport
  exact close_of_load e c z hz base HalfSpaceWeakFirstApprox.zero
    ψ hψ hψc hψs r hr hplateau htarget H hHL htan hmixed horig'

end SteklovLean.RiemannianCenteredTangentialH3Closure

section AxiomCheck

/-- info: 'SteklovLean.RiemannianCenteredTangentialH3Closure.close_of_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredTangentialH3Closure.close_of_load

/-- info: 'SteklovLean.RiemannianCenteredTangentialH3Closure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredTangentialH3Closure.close

end AxiomCheck
