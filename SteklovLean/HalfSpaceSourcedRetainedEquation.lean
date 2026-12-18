module

public import SteklovLean.HalfSpaceWithinLoadJet
public import SteklovLean.LinearWeakPoissonTransport

@[expose] public section

/-!
# Retaining a sourced boundary equation after finite reflection

The physical source is smooth only within the closed half-plane. Its
one-sided jet is retained with the reflected `H²` state, including all
load derivatives needed by normal inversion and subsequent differentiation.
-/

noncomputable section
open Filter MeasureTheory Module Set
open scoped ContDiff Topology

namespace SteklovLean.HalfSpaceSourcedRetainedEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalWeakFiniteJet HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open VariableEllipticWeakDivergence VariableEllipticWeakJetLevelAssembly

set_option autoImplicit false

/-- Retain a coordinate equation with its actual one-sided smooth source.
Flux integrability follows from the reflected gradient and local continuity
of the physical coefficients; no coefficient extension is required. -/
def ofCoordinateIdentity
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ openUpperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x, ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
        fderiv ℝ phi x (coordinateAxis i)) =
          ∫ x, HalfSpaceWithinLoadJet.globalJet s [] x * phi x) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) (pairCoefficient a)
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) (pairToArrow.symm '' U) := by
  let arrowState := ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
    directions hlen
  let state := pairState arrowState
  have hcoordinate : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume ∧
      Integrable (fun x ↦ HalfSpaceWithinLoadJet.globalJet s [] x * phi x) volume ∧
      (∫ x, ∑ i, flux a arrowState.gradient i x *
        fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x, HalfSpaceWithinLoadJet.globalJet s [] x * phi x := by
    intro phi hphi hphic hphiU
    have hmul (i j : Fin 2) : MemLp
        (fun x ↦ a i j x * arrowState.gradient j x) 2
        (volume.restrict (tsupport phi)) :=
      WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
        ((arrowState.gradient_memLp j).restrict (tsupport phi)) hphic
        ((ha i j).mono hphiU)
    have hflux (i : Fin 2) : MemLp (flux a arrowState.gradient i) 2
        (volume.restrict (tsupport phi)) := by
      apply ((hmul i 0).add (hmul i 1)).ae_eq
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, flux, Fin.sum_univ_two]
    have hder (i : Fin 2) : MemLp
        (fun x ↦ fderiv ℝ phi x (coordinateAxis i)) 2 volume :=
      ((hphi.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        |>.memLp_of_hasCompactSupport
          (hphic.fderiv_apply (𝕜 := ℝ) (coordinateAxis i))
    have hterm (i : Fin 2) : Integrable (fun x ↦
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume := by
      apply (integrableOn_iff_integrable_of_support_subset
        (s := tsupport phi) ?_).mp
      · exact (hflux i).integrable_mul ((hder i).restrict (tsupport phi))
      · intro x hx
        by_contra hn
        have hd : fderiv ℝ phi x (coordinateAxis i) = 0 := by
          by_contra hne
          exact hn ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i))
            (subset_tsupport _ hne))
        exact hx (by simp [hd])
    have hintegrable : Integrable (fun x ↦ ∑ i,
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume := by
      apply integrable_finsetSum Finset.univ
      intro i _
      exact hterm i
    refine ⟨hintegrable,
      (HalfSpaceWithinLoadJet.memLp hs hsc []).integrable_mul
        (show MemLp phi 2 volume from hphi.continuous.memLp_of_hasCompactSupport hphic), ?_⟩
    rw [← hequation phi hphi hphic hphiU]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport phi
      · have H := ofLocalUpperWeakFiniteJet_eq_on_plateau data chi hchi
          hchic hchiV directions hlen (HalfSpaceWithinApprox.open_upper_subset (hUupper (hphiU hx)))
            (hplateau x (hphiU hx))
        have hg (j : Fin 2) : arrowState.gradient j x =
            jet (j :: directions) x := by
          simpa only [arrowState] using H.2.1 j
        simp only [flux, Fin.sum_univ_two, hg]
      · have hd : fderiv ℝ phi x = 0 :=
          fderiv_of_notMem_tsupport ℝ hx
        simp only [Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
  have hpair := LinearWeakPoissonTransport.equation
    volume volume pairToArrow.symm hcoordinate
  apply HalfSpaceWithinLoadJet.localEquationFirstJet
    (Set.image_mono hUupper) (pairCoefficient a) state s hs hsc
  intro phi hphi hphic hphiU
  have H := hpair phi hphi hphic hphiU
  simpa only [state, pairState, pairCoefficient, flux,
    pairToArrow_symm_coordinateAxis, Function.comp_apply,
    HalfSpaceWithinLoadJet.pairJet, ContinuousLinearEquiv.symm_symm] using H

/-- A physical half-plane identity retains the same load and its derivatives
on the open physical test domain, even when that domain approaches the seam. -/
def ofUpperIdentity
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ openUpperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (s : CoordinatePlane → ℝ)
    (hs : ContDiffOn ℝ ∞ s upperHalfPlane) (hsc : HasCompactSupport s)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x in upperHalfPlane,
        ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
          fderiv ℝ phi x (coordinateAxis i)) =
          ∫ x in upperHalfPlane, s x * phi x) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) (pairCoefficient a)
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) (pairToArrow.symm '' U) := by
  apply ofCoordinateIdentity data chi hchi hchic
    hchiV directions hlen a
    hUupper hplateau ha s hs hsc
  intro phi hphi hphic hphiU
  let F : CoordinatePlane → ℝ := fun x ↦
    ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
      fderiv ℝ phi x (coordinateAxis i)
  have hzero : ∀ x ∉ upperHalfPlane, F x = 0 := by
    intro x hx
    have hxt : x ∉ tsupport phi := fun hxt ↦
      hx (HalfSpaceWithinApprox.open_upper_subset (hUupper (hphiU hxt)))
    have hd : fderiv ℝ phi x = 0 := fderiv_of_notMem_tsupport ℝ hxt
    simp only [F, Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
  calc
    (∫ x, ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
        fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, F x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        hzero).symm
    _ = ∫ x in upperHalfPlane, s x * phi x := hequation phi hphi hphic hphiU
    _ = ∫ x, HalfSpaceWithinLoadJet.globalJet s [] x * phi x := by
      rw [← integral_indicator measurableSet_upperHalfPlane]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ upperHalfPlane <;>
          simp [HalfSpaceWithinLoadJet.globalJet, HalfSpaceWithinLoadJet.jet, hx]


end SteklovLean.HalfSpaceSourcedRetainedEquation

/-- info: 'SteklovLean.HalfSpaceSourcedRetainedEquation.ofCoordinateIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSourcedRetainedEquation.ofCoordinateIdentity

/-- info: 'SteklovLean.HalfSpaceSourcedRetainedEquation.ofUpperIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSourcedRetainedEquation.ofUpperIdentity
