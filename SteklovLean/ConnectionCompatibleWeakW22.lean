module

public import SteklovLean.InvariantWeakLimitCarrier

@[expose] public section

/-!
# Weak W22 compatibility for a supplied connection

The invariant weak `W²,²` carrier already stores a global scalar, its intrinsic
cotangent field, a symmetric covariant Hessian, and the raw first and second
coordinate readings.  The older compatible subspace ties the last two slots
together using the Christoffel field of a `C2Immersion`.

This module isolates the linear part of that construction.  A caller supplies
coordinate Christoffel coefficients `Gamma`; no immersion occurs in the
definitions or theorem signatures below.  The resulting subspace can therefore
be instantiated by the Levi--Civita coefficients of an arbitrary intrinsic
Riemannian metric.

No transformation, regularity, or metric-compatibility property of `Gamma` is
assumed here.  Those are geometric obligations of an eventual metric
instantiation.  What is proved here is the exact algebraic connection equation,
its linearity, and a canonical raw representative built from global first and
Hessian fields.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConnectionCompatibleWeakW22

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian
open WeakCotangentTransition InvariantWeakLimitCarrier

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 300000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)

/-- Coordinate Christoffel coefficients for every chart centre.  The two input
vectors and the output are expressed in the fixed model basis. -/
abbrev Coefficients := M → M → E → E → E

/-- Subtract the supplied connection correction from raw ordered second
derivatives. -/
def correctedCoeff (Gamma : Coefficients (E := E) (M := M)) (centre : M)
    (first : Fin 2 → M → ℝ) (second : Fin 2 → Fin 2 → M → ℝ)
    (i j : Fin 2) (p : M) : ℝ :=
  second i j p - basisCovector b (fun k ↦ first k p)
    (Gamma centre p (b i) (b j))

/-- The intrinsic covariant tensor reconstructed from the corrected readings in
one chart. -/
def localCorrectedHessian (Gamma : Coefficients (E := E) (M := M))
    (centre : M) (first : Fin 2 → M → ℝ)
    (second : Fin 2 → Fin 2 → M → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  localCovariant2Field I b centre (correctedCoeff b Gamma centre first second) p

theorem localCorrectedHessian_zero (Gamma : Coefficients (E := E) (M := M))
    (centre p : M) :
    localCorrectedHessian I b Gamma centre 0 0 p = 0 := by
  ext v w
  simp [localCorrectedHessian, correctedCoeff, localCovariant2Field,
    chartCovariant2, basisCovariant2_apply, basisCovector_apply]

theorem localCorrectedHessian_add (Gamma : Coefficients (E := E) (M := M))
    (centre p : M) (g g' : Fin 2 → M → ℝ)
    (h h' : Fin 2 → Fin 2 → M → ℝ) :
    localCorrectedHessian I b Gamma centre (g + g') (h + h') p =
      localCorrectedHessian I b Gamma centre g h p +
        localCorrectedHessian I b Gamma centre g' h' p := by
  ext v w
  simp [localCorrectedHessian, correctedCoeff, localCovariant2Field,
    chartCovariant2, basisCovariant2_apply, basisCovector_apply,
    Finset.sum_add_distrib]
  ring

theorem localCorrectedHessian_smul (Gamma : Coefficients (E := E) (M := M))
    (centre p : M) (c : ℝ) (g : Fin 2 → M → ℝ)
    (h : Fin 2 → Fin 2 → M → ℝ) :
    localCorrectedHessian I b Gamma centre (c • g) (c • h) p =
      c • localCorrectedHessian I b Gamma centre g h p := by
  ext v w
  simp [localCorrectedHessian, correctedCoeff, localCovariant2Field,
    chartCovariant2, basisCovariant2_apply, basisCovector_apply,
    Finset.mul_sum]
  ring

variable (Gamma : Coefficients (E := E) (M := M))
  (nu : Measure M) (A : WeakW22Atlas (M := M) I)

/-- The stored Hessian is the correction, by the supplied connection, of the
raw weak second-coordinate readings. -/
def HasConnectionHessian (u : WeakW22Raw I A) : Prop :=
  ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n),
    u.hessian p = localCorrectedHessian I b Gamma (A.centres n)
      (u.gradientCoeff n) (u.rawSecondCoeff n) p

theorem HasConnectionHessian.zero : HasConnectionHessian I b Gamma nu A 0 := by
  intro n
  filter_upwards [] with p
  exact (localCorrectedHessian_zero I b Gamma (A.centres n) p).symm

theorem HasConnectionHessian.add {u v : WeakW22Raw I A}
    (hu : HasConnectionHessian I b Gamma nu A u)
    (hv : HasConnectionHessian I b Gamma nu A v) :
    HasConnectionHessian I b Gamma nu A (u + v) := by
  intro n
  filter_upwards [hu n, hv n] with p hup hvp
  change u.hessian p + v.hessian p = _
  rw [hup, hvp]
  exact (localCorrectedHessian_add I b Gamma (A.centres n) p
    (u.gradientCoeff n) (v.gradientCoeff n)
    (u.rawSecondCoeff n) (v.rawSecondCoeff n)).symm

theorem HasConnectionHessian.smul {u : WeakW22Raw I A}
    (hu : HasConnectionHessian I b Gamma nu A u) (c : ℝ) :
    HasConnectionHessian I b Gamma nu A (c • u) := by
  intro n
  filter_upwards [hu n] with p hup
  change c • u.hessian p = _
  rw [hup]
  exact (localCorrectedHessian_smul I b Gamma (A.centres n) p c
    (u.gradientCoeff n) (u.rawSecondCoeff n)).symm

/-- Compatibility forces a Hessian-only remainder with zero derivative
readings to vanish almost everywhere. -/
theorem HasConnectionHessian.hessian_eq_zero_of_coeff_zero
    {u : WeakW22Raw I A} (hu : HasConnectionHessian I b Gamma nu A u)
    (hg : u.gradientCoeff = 0) (hh : u.rawSecondCoeff = 0) :
    ∀ᵐ p ∂nu, u.hessian p = 0 := by
  have hpatch : ∀ n, ∀ᵐ p ∂nu.restrict (A.patch n), u.hessian p = 0 := by
    intro n
    filter_upwards [hu n] with p hp
    simpa only [hg, hh, Pi.zero_apply, localCorrectedHessian_zero] using hp
  have hall : ∀ᵐ p ∂nu, ∀ n, p ∈ A.patch n → u.hessian p = 0 :=
    ae_all_iff.mpr (fun n ↦
      (ae_restrict_iff' (A.patch_measurable n)).mp (hpatch n))
  filter_upwards [hall] with p hp
  obtain ⟨n, hn⟩ := A.cover p
  exact hp n hn

section WeightedCarrier

variable (mu : Measure E) [mu.IsAddHaarMeasure]
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)

/-- Intrinsic weak `W²,²` representatives compatible with the supplied
connection coefficients. -/
def compatibleSubmodule : Submodule ℝ (InvariantWeakW22T I mu b rho delta hE A) where
  carrier := fun u ↦ HasConnectionHessian I b Gamma (MS.mu2 I mu b rho delta) A
    (InvariantWeakW22T.raw I mu b u)
  zero_mem' := HasConnectionHessian.zero I b Gamma (MS.mu2 I mu b rho delta) A
  add_mem' := fun hu hv ↦ HasConnectionHessian.add I b Gamma
    (MS.mu2 I mu b rho delta) A hu hv
  smul_mem' := fun c _ hu ↦ HasConnectionHessian.smul I b Gamma
    (MS.mu2 I mu b rho delta) A hu c

abbrev CompatibleWeakW22 :=
  ↥(compatibleSubmodule I b Gamma A mu rho delta hE)

/-- The existing invariant trace restricts to the connection-compatible
subspace with the same bound. -/
def compatibleTraceToW02 :
    CompatibleWeakW22 I b Gamma A mu rho delta hE →L[ℝ]
      W02 I mu b rho (delta + 2) :=
  (invariantWeakTraceToW02CLM I mu b rho delta hE A).comp
    (compatibleSubmodule I b Gamma A mu rho delta hE).subtypeL

theorem norm_compatibleTraceToW02_le
    (u : CompatibleWeakW22 I b Gamma A mu rho delta hE) :
    ‖compatibleTraceToW02 I b Gamma A mu rho delta hE u‖ ≤
      Real.sqrt 2 * ‖u‖ :=
  norm_invariantWeakTraceToW02_le_sqrt_two_mul I mu b rho delta hE A u

end WeightedCarrier

section RawFromFields

/-- Canonical raw slots for global first and Hessian fields.  The raw second
reading is obtained by adding exactly the supplied Christoffel correction. -/
def rawFromFields (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    WeakW22Raw I A where
  fn := f
  gradient := G
  hessian := Q
  gradientCoeff n i p := G p (chartFrameFib I (A.centres n) p (b i))
  hessianCoeff n i j p := Q p
    (chartFrameFib I (A.centres n) p (b i))
    (chartFrameFib I (A.centres n) p (b j))
  rawSecondCoeff n i j p :=
    Q p (chartFrameFib I (A.centres n) p (b i))
      (chartFrameFib I (A.centres n) p (b j)) +
    basisCovector b
      (fun k ↦ G p (chartFrameFib I (A.centres n) p (b k)))
      (Gamma (A.centres n) p (b i) (b j))

@[simp] theorem rawFromFields_fn (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    (rawFromFields I b Gamma A f G Q).fn = f := rfl

/-- The canonical raw slots satisfy the supplied connection equation on
every atlas patch, without any immersion hypothesis. -/
theorem rawFromFields_hasConnectionHessian (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    HasConnectionHessian I b Gamma nu A
      (rawFromFields I b Gamma A f G Q) := by
  intro n
  filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
  have hrecon := localCovariant2Field_of_frame_readings I b
    (A.patch_subset_source n hp) Q
  change Q p = localCorrectedHessian I b Gamma (A.centres n)
    ((rawFromFields I b Gamma A f G Q).gradientCoeff n)
    ((rawFromFields I b Gamma A f G Q).rawSecondCoeff n) p
  rw [hrecon]
  ext v w
  simp [localCorrectedHessian, correctedCoeff, rawFromFields,
    localCovariant2Field, chartCovariant2, basisCovariant2_apply]

end RawFromFields

end SteklovLean.ConnectionCompatibleWeakW22

section AxiomCheck

/-- info: 'SteklovLean.ConnectionCompatibleWeakW22.compatibleSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectionCompatibleWeakW22.compatibleSubmodule

/-- info: 'SteklovLean.ConnectionCompatibleWeakW22.rawFromFields_hasConnectionHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectionCompatibleWeakW22.rawFromFields_hasConnectionHessian

end AxiomCheck
