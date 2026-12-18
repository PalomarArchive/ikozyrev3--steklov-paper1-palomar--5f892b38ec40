module

public import SteklovLean.HalfSpaceFiniteReflectionSeam
public import SteklovLean.FiniteWeakJetSobolev
public import SteklovLean.AffineHaarWeakTransport

@[expose] public section

/-!
# Finite Sobolev regularity of a reflected half-space jet

The reflection seam is formulated on the coordinate plane with its product
norm, whereas the Fourier Sobolev endpoint uses an inner-product space.  The
canonical norm-forgetting equivalence identifies the coordinate plane with
Mathlib's Euclidean half-space ambient model.  This file transports every
slot and weak link, then applies the arbitrary finite-jet Sobolev theorem.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Manifold

namespace SteklovLean.HalfSpaceFiniteReflectionSobolev

open WeakDeriv
open HalfSpaceW22Extension
open HalfSpaceBoundaryChartGeometry
open HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionSeam
open AffineHaarWeakTransport

set_option autoImplicit false

abbrev EuclideanPlane := HalfSpaceAmbient 2

def euclideanUpperHalfPlane : Set EuclideanPlane := {x | 0 ≤ x 0}

theorem measurableSet_euclideanUpperHalfPlane :
    MeasurableSet euclideanUpperHalfPlane := by
  exact measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 0).measurable

theorem euclideanUpperHalfPlane_eq_model_range :
    euclideanUpperHalfPlane = range (𝓡∂ 2) := by
  ext x
  simp [euclideanUpperHalfPlane, range_modelWithCornersEuclideanHalfSpace]

/-- Intersecting the model half-space with an open chart neighborhood still
has no thin boundary pieces.  This is the topological input that upgrades
a.e. equality of continuous representatives to equality at the seam. -/
theorem open_inter_upper_subset_closure_interior
    {O : Set EuclideanPlane} (hO : IsOpen O) :
    O ∩ euclideanUpperHalfPlane ⊆
      closure (interior (O ∩ euclideanUpperHalfPlane)) := by
  rw [euclideanUpperHalfPlane_eq_model_range]
  intro x hx
  have hxClosure : x ∈ closure (interior (range (𝓡∂ 2))) ∩ O :=
    ⟨(𝓡∂ 2).range_subset_closure_interior hx.2, hx.1⟩
  have hxSmall : x ∈ closure (interior (range (𝓡∂ 2)) ∩ O) :=
    hO.closure_inter hxClosure
  apply closure_mono ?_ hxSmall
  intro y hy
  have hopen : IsOpen (interior (range (𝓡∂ 2)) ∩ O) :=
    (isOpen_interior : IsOpen (interior (range (𝓡∂ 2)))).inter hO
  have hyint : y ∈ interior (interior (range (𝓡∂ 2)) ∩ O) := by
    rw [hopen.interior_eq]
    exact hy
  have hsub : interior (range (𝓡∂ 2)) ∩ O ⊆ O ∩ range (𝓡∂ 2) :=
    fun _ hz ↦ ⟨hz.2, interior_subset hz.1⟩
  exact interior_mono hsub hyint

/-- The same underlying coordinates, now equipped with the Euclidean norm. -/
noncomputable def planeEquiv : CoordinatePlane ≃L[ℝ] EuclideanPlane :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

@[simp] theorem planeEquiv_coordinateAxis (i : Fin 2) :
    planeEquiv (coordinateAxis i) = (EuclideanSpace.basisFun (Fin 2) ℝ) i := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext j
  simp [planeEquiv, coordinateAxis, eq_comm]

/-- Pull a reflected finite jet to the genuine Euclidean plane. -/
def euclideanJet (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) : EuclideanPlane → ℝ :=
  extendJet depth jet directions ∘ (affine planeEquiv 0).symm

theorem affine_planeEquiv_symm_mem_upper
    {x : EuclideanPlane} (hx : x ∈ euclideanUpperHalfPlane) :
    (affine planeEquiv 0).symm x ∈ upperHalfPlane := by
  change 0 ≤ ((affine planeEquiv 0).symm x) 0
  rw [affine_symm_apply]
  simpa [planeEquiv, euclideanUpperHalfPlane] using hx

/-- The norm-changing linear equivalence also sends the coordinate closed
half-plane to the Euclidean closed half-plane. -/
theorem affine_planeEquiv_mem_euclideanUpper
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    affine planeEquiv 0 x ∈ euclideanUpperHalfPlane := by
  change 0 ≤ (affine planeEquiv 0 x) 0
  change 0 ≤ x 0 at hx
  simpa [affine_apply, planeEquiv, euclideanUpperHalfPlane] using hx

theorem euclideanJet_eq_original_of_mem_upper
    (depth : ℕ) (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) {x : EuclideanPlane}
    (hx : x ∈ euclideanUpperHalfPlane) :
    euclideanJet depth jet directions x =
      jet directions ((affine planeEquiv 0).symm x) := by
  exact extendJet_of_mem_upper depth jet directions
    (affine_planeEquiv_symm_mem_upper hx)

theorem euclideanJet_memLp
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (hlen : directions.length ≤ depth) :
    MemLp (euclideanJet depth jet directions) 2 volume := by
  let h := extendJet_memLp data directions hlen
  have ht := transportL2_coe_ae volume volume planeEquiv 0
    (h.toLp (extendJet depth jet directions)) h.coeFn_toLp
  exact (memLp_congr_ae ht).mp (Lp.memLp _)

theorem euclidean_weak_link_locallyL2
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (i : Fin 2)
    (hlen : directions.length < depth) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (euclideanJet depth jet directions)
      (euclideanJet depth jet (i :: directions))
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i) univ := by
  have H := weakLine_affine volume volume planeEquiv 0
    (show HasWeakLineDerivAtOn volume
        (extendJet depth jet directions)
        (extendJet depth jet (i :: directions)) (coordinateAxis i) univ from
      fun φ hφ hφc _ ↦ global_weak_link data directions i hlen φ hφ hφc)
  rw [planeEquiv_coordinateAxis] at H
  refine ⟨?_, ?_⟩
  · simpa [euclideanJet] using H
  · intro K _ _
    exact ⟨(euclideanJet_memLp data directions hlen.le).restrict K,
      (euclideanJet_memLp data (i :: directions) (by simp; omega)).restrict K⟩

/-- A one-sided Green jet of depth `2(n+1)`, reflected across the seam,
has a genuine `C^n` representative on every prescribed cutoff plateau in
the Euclidean model. -/
theorem exists_contDiff_ae
    (n : ℕ) {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet (2 * (n + 1)) jet)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (ψ : EuclideanPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψone : ∀ x ∈ O, ψ x = 1) :
    ∃ r : EuclideanPlane → ℝ, ContDiff ℝ n r ∧
      euclideanJet (2 * (n + 1)) jet [] =ᵐ[volume.restrict O] r := by
  apply FiniteWeakJetSobolev.exists_contDiff_ae_of_local_weak_jet
    n (EuclideanSpace.basisFun (Fin 2) ℝ) hO ψ hψ hψc (subset_univ _) hψone
  intro q directions hlen
  exact euclidean_weak_link_locallyL2 data directions q hlen

/-- On the physical (upper) side, the Sobolev representative represents the
unreflected root itself.  Thus the auxiliary lower-half-plane continuation
does not enter the statement consumed by boundary regularity. -/
theorem exists_contDiff_ae_on_upper
    (n : ℕ) {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet (2 * (n + 1)) jet)
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (ψ : EuclideanPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψone : ∀ x ∈ O, ψ x = 1) :
    ∃ r : EuclideanPlane → ℝ, ContDiff ℝ n r ∧
      (fun x ↦ jet [] ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
        (O ∩ euclideanUpperHalfPlane)] r := by
  obtain ⟨r, hr, her⟩ := exists_contDiff_ae n data hO ψ hψ hψc hψone
  refine ⟨r, hr, ?_⟩
  have her' := her.filter_mono
    (ae_mono (Measure.restrict_mono
      (inter_subset_left : O ∩ euclideanUpperHalfPlane ⊆ O) le_rfl))
  filter_upwards [her', ae_restrict_mem
    (hO.measurableSet.inter measurableSet_euclideanUpperHalfPlane)] with x hx hxO
  rw [← hx]
  exact (euclideanJet_eq_original_of_mem_upper
    (2 * (n + 1)) jet [] hxO.2).symm

/-- Finite Green jets of every requested depth upgrade one fixed continuous
physical representative to `C∞` up to the half-space boundary.  The lower
reflections may depend on `n`; only their common upper-side root is used to
identify all finite-order representatives. -/
theorem contDiffWithinOn_infty_of_finite_green_jets
    (f : CoordinatePlane → ℝ)
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (hroot : ∀ n, jet n [] = f)
    (data : ∀ n, UpperGreenFiniteJet (2 * (n + 1)) (jet n))
    {O : Set EuclideanPlane} (hO : IsOpen O)
    (ψ : EuclideanPlane → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψone : ∀ x ∈ O, ψ x = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hfr : (fun x ↦ f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
      (O ∩ euclideanUpperHalfPlane)] r) :
    ContDiffOn ℝ ∞ r (O ∩ euclideanUpperHalfPlane) := by
  apply contDiffOn_infty.mpr
  intro n x hx
  obtain ⟨s, hs, hfs⟩ := exists_contDiff_ae_on_upper
    n (data n) hO ψ hψ hψc hψone
  have hfs' : (fun x ↦ f ((affine planeEquiv 0).symm x)) =ᵐ[volume.restrict
      (O ∩ euclideanUpperHalfPlane)] s := by
    simpa only [hroot n] using hfs
  have hrs : r =ᵐ[volume.restrict (O ∩ euclideanUpperHalfPlane)] s :=
    hfr.symm.trans hfs'
  have heq : EqOn r s (O ∩ euclideanUpperHalfPlane) :=
    Measure.eqOn_of_ae_eq hrs hr.continuousOn hs.continuous.continuousOn
      (open_inter_upper_subset_closure_interior hO)
  exact hs.contDiffAt.contDiffWithinAt.congr heq (heq hx)

/-- Finite Green jets may live on order-dependent plateaux when only the
smooth germ at one boundary point is required.  No common neighbourhood or
common lower reflection is assumed. -/
theorem contDiffWithinAt_infty_of_finite_green_jets_varying
    (jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ)
    (data : ∀ n, UpperGreenFiniteJet (2 * (n + 1)) (jet n))
    (x : EuclideanPlane) (hxUpper : x ∈ euclideanUpperHalfPlane)
    (O : ℕ → Set EuclideanPlane) (hO : ∀ n, IsOpen (O n))
    (hxO : ∀ n, x ∈ O n)
    (ψ : ℕ → EuclideanPlane → ℝ) (hψ : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψone : ∀ n y, y ∈ O n → ψ n y = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hroot : ∀ n,
      (fun y ↦ jet n [] ((affine planeEquiv 0).symm y)) =ᵐ[
        volume.restrict (O n ∩ euclideanUpperHalfPlane)] r) :
    ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane x := by
  apply contDiffWithinAt_infty.mpr
  intro n
  obtain ⟨s, hs, hjs⟩ := exists_contDiff_ae_on_upper
    n (data n) (hO n) (ψ n) (hψ n) (hψc n) (hψone n)
  have hrs : r =ᵐ[volume.restrict (O n ∩ euclideanUpperHalfPlane)] s :=
    (hroot n).symm.trans hjs
  have heq : EqOn r s (O n ∩ euclideanUpperHalfPlane) :=
    Measure.eqOn_of_ae_eq hrs hr.continuousOn hs.continuous.continuousOn
      (open_inter_upper_subset_closure_interior (hO n))
  have hev : r =ᶠ[nhdsWithin x euclideanUpperHalfPlane] s := by
    have hOn : ∀ᶠ y in nhdsWithin x euclideanUpperHalfPlane, y ∈ O n :=
      Filter.Eventually.filter_mono inf_le_left ((hO n).mem_nhds (hxO n))
    filter_upwards [hOn, self_mem_nhdsWithin] with y hy hyUpper
    exact heq ⟨hy, hyUpper⟩
  exact hs.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hev
    (heq ⟨hxO n, hxUpper⟩)

end SteklovLean.HalfSpaceFiniteReflectionSobolev

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSobolev.exists_contDiff_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSobolev.exists_contDiff_ae

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSobolev.exists_contDiff_ae_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSobolev.exists_contDiff_ae_on_upper

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSobolev.contDiffWithinOn_infty_of_finite_green_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSobolev.contDiffWithinOn_infty_of_finite_green_jets

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSobolev.contDiffWithinAt_infty_of_finite_green_jets_varying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSobolev.contDiffWithinAt_infty_of_finite_green_jets_varying

end AxiomCheck
