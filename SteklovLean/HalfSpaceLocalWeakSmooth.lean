module

public import SteklovLean.HalfSpaceLocalWeakFiniteJet
public import SteklovLean.HalfSpaceFiniteWeakSmooth
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

/-!
# Boundary smoothness from local finite weak jets

This file composes relative boundary cutoff localization with the complete
finite reflection and Sobolev endpoint.  The only remaining PDE obligation
is to produce finite local weak jets of every requested depth, with `L²`
control up to the physical boundary.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SteklovLean.HalfSpaceLocalWeakSmooth

open HalfSpaceW22Extension
open AffineHaarWeakTransport HalfSpaceFiniteReflectionSobolev
open HalfSpaceFiniteWeakSmooth
open HalfSpaceLocalWeakFiniteJet

set_option autoImplicit false

/-- Arbitrarily deep local weak jets on boundary neighborhoods give one
smooth representative up to the flat physical boundary.  The first cutoff
`chi` compactifies the weak jets in `CoordinatePlane`; the second cutoff
`psi` is the fixed Euclidean plateau used by the reflection endpoint. -/
theorem contDiffOn_infty_of_local_upper_weak_jets
    (f : CoordinatePlane → ℝ)
    (V : ℕ → Set CoordinatePlane)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (data : ∀ n, LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : ∀ n, tsupport chi ∩ openUpperHalfPlane ⊆ V n)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
          (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let compactJet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ localizedJet chi (jet n)
  have hcompact (n : ℕ) :
      HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet
        (2 * (n + 1)) (compactJet n) :=
    (data n).toCompact chi hchi hchic (hchiV n)
  have hcompactRoot (n : ℕ) :
      compactJet n [] = fun x ↦ chi x * f x := by
    rw [show compactJet n [] = fun x ↦ chi x * jet n [] x from rfl,
      hroot n]
  exact contDiffOn_infty_of_compact_finite_weak_jets
    (fun x ↦ chi x * f x) compactJet hcompactRoot hcompact
      hO psi hpsi hpsic hpsione r hr hfr

/-- Local equality of the order-zero representatives is enough for the
boundary smoothness endpoint.  After cutoff localization we replace the
root slot outside the open upper half-plane, where none of the weak
identities are tested, by the common physical cutoff root. -/
theorem contDiffOn_infty_of_local_upper_weak_jets_eqOn
    (f : CoordinatePlane → ℝ)
    (V : ℕ → Set CoordinatePlane)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, Set.EqOn (jet n []) f (V n))
    (data : ∀ n, LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n))
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : ∀ n, tsupport chi ∩ openUpperHalfPlane ⊆ V n)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (psi : EuclideanPlane → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) (hpsione : ∀ x ∈ O, psi x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ chi ((affine planeEquiv 0).symm x) *
        f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
          (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  let root : CoordinatePlane → ℝ := fun x ↦ chi x * f x
  let rawJet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ localizedJet chi (jet n)
  have hrawRoot (n : ℕ) : Set.EqOn (rawJet n []) root openUpperHalfPlane := by
    intro x hx
    change chi x * jet n [] x = chi x * f x
    by_cases hchi0 : chi x = 0
    · simp [hchi0]
    · rw [hroot n (hchiV n ⟨subset_tsupport chi hchi0, hx⟩)]
  have hrootc : HasCompactSupport (upperHalfPlane.indicator root) := by
    have hrootCompact : HasCompactSupport root := by
      apply hchic.mono
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      by_contra hchi0
      exact hx (by simp [root, hchi0])
    apply hrootCompact.mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    by_contra hzero
    by_cases hupper : x ∈ upperHalfPlane
    · rw [indicator_of_mem hupper] at hx
      exact hx hzero
    · rw [indicator_of_notMem hupper] at hx
      exact hx rfl
  let compactJet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ HalfSpaceFiniteWeakGreenJet.withRoot root (rawJet n)
  have hcompact (n : ℕ) :
      HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet
        (2 * (n + 1)) (compactJet n) := by
    exact ((data n).toCompact chi hchi hchic (hchiV n)).withRoot
      root (hrawRoot n) hrootc
  have hcompactRoot (n : ℕ) : compactJet n [] = root := by
    simp [compactJet]
  exact contDiffOn_infty_of_compact_finite_weak_jets
    root compactJet hcompactRoot hcompact hO psi hpsi hpsic hpsione r hr hfr

/-- Pointwise boundary smoothness from order-dependent local weak jets and
order-dependent compactifying cutoffs.  This is the endpoint for a shrinking
boundary bootstrap. -/
theorem contDiffWithinAt_infty_of_local_upper_weak_jets_varying
    (f : CoordinatePlane → ℝ)
    (V : ℕ → Set CoordinatePlane)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (data : ∀ n, LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n))
    (chi : ℕ → CoordinatePlane → ℝ)
    (hchi : ∀ n, ContDiff ℝ ∞ (chi n))
    (hchic : ∀ n, HasCompactSupport (chi n))
    (hchiV : ∀ n, tsupport (chi n) ∩ openUpperHalfPlane ⊆ V n)
    (x : EuclideanPlane) (hxUpper : x ∈ euclideanUpperHalfPlane)
    (O : ℕ → Set EuclideanPlane) (hO : ∀ n, IsOpen (O n))
    (hxO : ∀ n, x ∈ O n)
    (psi : ℕ → EuclideanPlane → ℝ)
    (hpsi : ∀ n, ContDiff ℝ ∞ (psi n))
    (hpsic : ∀ n, HasCompactSupport (psi n))
    (hpsione : ∀ n y, y ∈ O n → psi n y = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : ∀ n,
      (fun y ↦ chi n ((affine planeEquiv 0).symm y) *
        f ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O n ∩ euclideanUpperHalfPlane)] r) :
    ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane x := by
  let compactJet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ localizedJet (chi n) (jet n)
  have hcompact (n : ℕ) :
      HalfSpaceFiniteWeakGreenJet.CompactUpperWeakFiniteJet
        (2 * (n + 1)) (compactJet n) :=
    (data n).toCompact (chi n) (hchi n) (hchic n) (hchiV n)
  have hcompactRoot (n : ℕ) :
      compactJet n [] = fun y ↦ chi n y * f y := by
    rw [show compactJet n [] = fun y ↦ chi n y * jet n [] y from rfl,
      hroot n]
  apply contDiffWithinAt_infty_of_compact_finite_weak_jets_varying
    compactJet hcompact x hxUpper O hO hxO psi hpsi hpsic hpsione r hr
  intro n
  simpa only [hcompactRoot n] using hfr n

/-- A shrinking family of seam-crossing carriers needs no externally supplied
continuous representative or cutoffs.  A depth-two jet first produces a
continuous root representative near the boundary point.  Smaller cutoffs for
all later orders are then chosen inside that first plateau, so their common
order-zero slot identifies every finite-order Sobolev representative with the
same continuous germ. -/
theorem exists_contDiffWithinAt_infty_of_local_upper_weak_jets
    (f : CoordinatePlane → ℝ)
    (V W : ℕ → Set CoordinatePlane)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (data : ∀ n, LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n))
    (center : CoordinatePlane)
    (hW : ∀ n, IsOpen (W n))
    (hcenterW : ∀ n, center ∈ W n)
    (hWV : ∀ n, W n ∩ openUpperHalfPlane ⊆ V n)
    (hcenterUpper : center ∈ upperHalfPlane) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) center ∈ O ∧ Continuous r ∧
      (fun y ↦ f ((affine planeEquiv 0).symm y)) =ᵐ[
        volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) center) := by
  classical
  let A := affine planeEquiv 0
  obtain ⟨chi0, _D0, hchi0, hchi0c, hchi0W, hchi0one, _⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := center)) (hW 0)
      (singleton_subset_iff.mpr (hcenterW 0))
  let C0 : Set CoordinatePlane := interior {q | chi0 q = 1}
  have hC0 : IsOpen C0 := isOpen_interior
  have hcenterC0 : center ∈ C0 :=
    mem_interior_iff_mem_nhds.mpr (hchi0one center (mem_singleton center))
  let O0 : Set EuclideanPlane := A '' C0
  have hO0 : IsOpen O0 := A.isOpenMap C0 hC0
  have hcenterO0 : A center ∈ O0 := ⟨center, hcenterC0, rfl⟩
  let psi0 : EuclideanPlane → ℝ := chi0 ∘ A.symm
  have hpsi0 : ContDiff ℝ ∞ psi0 := by
    simpa [psi0, A, Function.comp_def, affine_symm_apply] using
      hchi0.comp planeEquiv.symm.contDiff
  have hpsi0c : HasCompactSupport psi0 :=
    by
      simpa [psi0, A, Function.comp_def, affine_symm_apply] using
        hchi0c.comp_homeomorph planeEquiv.symm.toHomeomorph
  have hpsi0one : ∀ y ∈ O0, psi0 y = 1 := by
    intro y hy
    rcases hy with ⟨q, hq, rfl⟩
    have hq1 : chi0 q = 1 :=
      (interior_subset : interior {x | chi0 x = 1} ⊆ {x | chi0 x = 1}) hq
    change chi0 (A.symm (A q)) = 1
    rw [A.symm_apply_apply]
    exact hq1
  have hchi0V : tsupport chi0 ∩ openUpperHalfPlane ⊆ V 0 := by
    intro q hq
    exact hWV 0 ⟨hchi0W hq.1, hq.2⟩
  let compact0 := (data 0).toCompact chi0 hchi0 hchi0c hchi0V
  obtain ⟨r, hr0, hroot0⟩ :=
    HalfSpaceFiniteReflectionSobolev.exists_contDiff_ae_on_upper
      0 compact0.toUpperGreenFiniteJet hO0 psi0 hpsi0 hpsi0c hpsi0one
  have hr : Continuous r := hr0.continuous
  have hroot0f :
      (fun y ↦ f (A.symm y)) =ᵐ[
        volume.restrict (O0 ∩ euclideanUpperHalfPlane)] r := by
    filter_upwards [hroot0, ae_restrict_mem
      (hO0.measurableSet.inter
        HalfSpaceFiniteReflectionSobolev.measurableSet_euclideanUpperHalfPlane)]
      with y hy hyO
    rcases hyO.1 with ⟨q, hq, rfl⟩
    have hq1 : chi0 q = 1 :=
      (interior_subset : interior {x | chi0 x = 1} ⊆ {x | chi0 x = 1}) hq
    simpa [A, HalfSpaceLocalWeakFiniteJet.localizedJet_nil, hroot 0, hq1] using hy
  have hcuts : ∀ n : ℕ, ∃ chi : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ W n ∩ C0 ∧
      ∀ q ∈ ({center} : Set CoordinatePlane),
        chi =ᶠ[nhds q] fun _ ↦ (1 : ℝ) := by
    intro n
    obtain ⟨chi, _D, hchi, hchic, hchis, hchione, _⟩ :=
      HalfSpaceEnergyCutoff.exists_cutoff
        (isCompact_singleton (x := center)) ((hW n).inter hC0)
        (singleton_subset_iff.mpr ⟨hcenterW n, hcenterC0⟩)
    exact ⟨chi, hchi, hchic, hchis, hchione⟩
  choose chi hchi hchic hchis hchione using hcuts
  let C : ℕ → Set CoordinatePlane := fun n ↦ interior {q | chi n q = 1}
  let O : ℕ → Set EuclideanPlane := fun n ↦ A '' C n
  let psi : ℕ → EuclideanPlane → ℝ := fun n ↦ chi n ∘ A.symm
  have hO : ∀ n, IsOpen (O n) := fun n ↦
    A.isOpenMap (C n) isOpen_interior
  have hxO : ∀ n, A center ∈ O n := by
    intro n
    exact ⟨center,
      mem_interior_iff_mem_nhds.mpr
        (hchione n center (mem_singleton center)), rfl⟩
  have hpsi : ∀ n, ContDiff ℝ ∞ (psi n) := fun n ↦
    by
      simpa [psi, A, Function.comp_def, affine_symm_apply] using
        (hchi n).comp planeEquiv.symm.contDiff
  have hpsic : ∀ n, HasCompactSupport (psi n) := fun n ↦
    by
      simpa [psi, A, Function.comp_def, affine_symm_apply] using
        (hchic n).comp_homeomorph planeEquiv.symm.toHomeomorph
  have hpsione : ∀ n y, y ∈ O n → psi n y = 1 := by
    intro n y hy
    rcases hy with ⟨q, hq, rfl⟩
    have hq1 : chi n q = 1 :=
      (interior_subset : interior {x | chi n x = 1} ⊆ {x | chi n x = 1}) hq
    change chi n (A.symm (A q)) = 1
    rw [A.symm_apply_apply]
    exact hq1
  have hchiV : ∀ n, tsupport (chi n) ∩ openUpperHalfPlane ⊆ V n := by
    intro n q hq
    exact hWV n ⟨(hchis n hq.1).1, hq.2⟩
  have hrootr : ∀ n,
      (fun y ↦ chi n (A.symm y) * f (A.symm y)) =ᵐ[
        volume.restrict (O n ∩ euclideanUpperHalfPlane)] r := by
    intro n
    have hOnO0 : O n ∩ euclideanUpperHalfPlane ⊆
        O0 ∩ euclideanUpperHalfPlane := by
      intro y hy
      rcases hy.1 with ⟨q, hq, rfl⟩
      have hq1 : chi n q = 1 :=
        (interior_subset : interior {x | chi n x = 1} ⊆ {x | chi n x = 1}) hq
      have hqSupport : q ∈ tsupport (chi n) :=
        subset_tsupport (chi n) (by
          change chi n q ≠ 0
          rw [hq1]
          norm_num)
      exact ⟨⟨q, (hchis n hqSupport).2, rfl⟩, hy.2⟩
    have hbase := hroot0f.filter_mono
      (ae_mono (Measure.restrict_mono hOnO0 le_rfl))
    filter_upwards [hbase, ae_restrict_mem
      ((hO n).measurableSet.inter
        HalfSpaceFiniteReflectionSobolev.measurableSet_euclideanUpperHalfPlane)]
      with y hy hyO
    have hqin : A.symm y ∈ C n := by
      rcases hyO.1 with ⟨q, hq, hqy⟩
      subst y
      simpa using hq
    have hqin1 : chi n (A.symm y) = 1 :=
      (interior_subset : interior {x | chi n x = 1} ⊆ {x | chi n x = 1}) hqin
    simpa [A, hqin1] using hy
  refine ⟨r, O0, hO0, hcenterO0, hr, ?_, ?_⟩
  · simpa [A] using hroot0f
  apply contDiffWithinAt_infty_of_local_upper_weak_jets_varying
    f V jet hroot data chi hchi hchic hchiV (A center) ?_
      O hO hxO psi hpsi hpsic hpsione r hr hrootr
  change 0 ≤ center 0 at hcenterUpper
  change 0 ≤ (A center) 0
  rw [show A center = planeEquiv center by simp [A, affine_apply]]
  simpa [planeEquiv] using hcenterUpper

end SteklovLean.HalfSpaceLocalWeakSmooth

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceLocalWeakSmooth.contDiffOn_infty_of_local_upper_weak_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalWeakSmooth.contDiffOn_infty_of_local_upper_weak_jets

/-- info: 'SteklovLean.HalfSpaceLocalWeakSmooth.contDiffOn_infty_of_local_upper_weak_jets_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalWeakSmooth.contDiffOn_infty_of_local_upper_weak_jets_eqOn

/-- info: 'SteklovLean.HalfSpaceLocalWeakSmooth.contDiffWithinAt_infty_of_local_upper_weak_jets_varying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalWeakSmooth.contDiffWithinAt_infty_of_local_upper_weak_jets_varying

/-- info: 'SteklovLean.HalfSpaceLocalWeakSmooth.exists_contDiffWithinAt_infty_of_local_upper_weak_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalWeakSmooth.exists_contDiffWithinAt_infty_of_local_upper_weak_jets

end AxiomCheck
