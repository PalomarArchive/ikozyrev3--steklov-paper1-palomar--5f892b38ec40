module

public import SteklovLean.IntrinsicBoundarySobolevHsFractional

@[expose] public section

/-!
# Actual synthesis of finite local Sobolev data

Each local slot is the existing real conjugate-symmetric Sobolev carrier.
The finite norm is the sum of the slot energies. Its bounded synthesis uses
the actual real Fourier inverse on each circle, is injective, and commutes
with coefficient-preserving changes of Sobolev order.
-/

noncomputable section

open MeasureTheory Function
open scoped Topology

namespace SteklovLean.FiniteCircleSobolevSynthesis

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2

/-- The quadratic finite family of the original local Sobolev carriers. -/
abbrev Data (r : ℕ) (s : ℝ) := PiLp 2 (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit s)

variable {s t : ℝ} (hs : 0 ≤ s)

/-- Actual real Fourier synthesis on the one circle of a local boundary chart. -/
def circleSynthesis : ConjugateSymmetricFiniteHs Unit s →L[ℝ] CircleL2 :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Unit ↦ CircleL2)).toContinuousLinearMap.comp
    ((boundaryFourierRealEquiv (κ := Unit)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (conjugateSymmetricFiniteHsInclusion hs))

/-- This bounded map is literally the pre-existing actual synthesized field. -/
theorem circleSynthesis_eq_realField (f : ConjugateSymmetricFiniteHs Unit s) :
    circleSynthesis hs f = BoundaryCircle.IntrinsicHsFractional.realField hs f () := by
  change ((boundaryFourierRealEquiv (κ := Unit)).symm (conjugateSymmetricFiniteHsInclusion hs f)) () = _
  rw [boundaryFourierRealEquiv_symm_apply]
  rfl

/-- Actual circle synthesis retains all local Sobolev data. -/
theorem circleSynthesis_injective : Injective (circleSynthesis hs) :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Unit ↦ CircleL2)).injective.comp
    ((boundaryFourierRealEquiv (κ := Unit)).symm.injective.comp
      (conjugateSymmetricFiniteHsInclusion_injective hs))

/-- Lowering the local Sobolev order leaves the actual circle field unchanged. -/
theorem circleSynthesis_inclusion (ht : 0 ≤ t) (hst : s ≤ t)
    (f : ConjugateSymmetricFiniteHs Unit t) :
    circleSynthesis hs (conjugateSymmetricFiniteHsInclusion hst f) = circleSynthesis ht f := by
  have hcoeff : conjugateSymmetricFiniteHsInclusion hs (conjugateSymmetricFiniteHsInclusion hst f) =
      conjugateSymmetricFiniteHsInclusion ht f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    simp only [conjugateSymmetricFiniteHsInclusion_apply_coeff]
  change ((boundaryFourierRealEquiv (κ := Unit)).symm
    (conjugateSymmetricFiniteHsInclusion hs (conjugateSymmetricFiniteHsInclusion hst f))) () = _
  rw [hcoeff]
  rfl

variable (r : ℕ)

/-- The finite actual synthesis, into the same circle product as physical localization. -/
def synthesis : Data r s →L[ℝ] (Fin r → CircleL2) :=
  ContinuousLinearMap.pi (fun i ↦ (circleSynthesis hs).comp
    (PiLp.proj 2 (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit s) i))

/-- Each finite synthesis component is exactly the original one-circle synthesis. -/
theorem synthesis_apply (f : Data r s) (i : Fin r) :
    synthesis hs r f i = circleSynthesis hs (f i) := rfl

/-- Finite synthesis is injective, including for the empty family. -/
theorem synthesis_injective : Injective (synthesis hs r) := by
  intro f g hfg
  apply PiLp.ext
  intro i
  exact circleSynthesis_injective hs (congrArg (fun v : Fin r → CircleL2 ↦ v i) hfg)

/-- The finite local energy is exactly the sum of the original slot energies. -/
theorem norm_data_sq (f : Data r s) : ‖f‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ f

/-- Coefficient-preserving inclusion applied to each genuine local slot. -/
def inclusion (hst : s ≤ t) : Data r t →L[ℝ] Data r s :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit s )).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
      (conjugateSymmetricFiniteHsInclusion hst).comp
        (PiLp.proj 2 (fun _ : Fin r ↦ ConjugateSymmetricFiniteHs Unit t) i))

/-- The finite inclusion retains the actual coefficient inclusion on every slot. -/
theorem inclusion_apply (hst : s ≤ t) (f : Data r t) (i : Fin r) :
    inclusion r hst f i = conjugateSymmetricFiniteHsInclusion hst (f i) := rfl

/-- Coefficient-preserving inclusions compose exactly.  This lets estimates
at an intermediate Sobolev order be reused without returning to Fourier
representatives. -/
theorem inclusion_comp {u : ℝ} (hst : s ≤ t) (htu : t ≤ u)
    (f : Data r u) :
    inclusion r hst (inclusion r htu f) = inclusion r (hst.trans htu) f := by
  apply PiLp.ext
  intro i
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [] with p
  simp only [inclusion_apply,
    conjugateSymmetricFiniteHsInclusion_apply_coeff]

/-- Both Sobolev orders give identical actual finite circle fields. -/
theorem synthesis_inclusion (ht : 0 ≤ t) (hst : s ≤ t) (f : Data r t) :
    synthesis hs r (inclusion r hst f) = synthesis ht r f := by
  funext i
  exact circleSynthesis_inclusion hs ht hst (f i)

end SteklovLean.FiniteCircleSobolevSynthesis

section AxiomCheck

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.Data

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_eq_realField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_eq_realField

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_injective

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.circleSynthesis_inclusion

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.synthesis

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.synthesis_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.synthesis_apply

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.synthesis_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.synthesis_injective

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.norm_data_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.norm_data_sq

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.inclusion

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.inclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.inclusion_apply

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.inclusion_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.inclusion_comp

/-- info: 'SteklovLean.FiniteCircleSobolevSynthesis.synthesis_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FiniteCircleSobolevSynthesis.synthesis_inclusion

end AxiomCheck
