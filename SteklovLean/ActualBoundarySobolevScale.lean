module

public import SteklovLean.BoundaryFourierRealization

@[expose] public section

/-!
# The actual real boundary L² Fourier scale

This module replaces the abstract zero-order Fourier equivalence in the boundary reduction by
the genuine Fourier transform of `BoundaryRealL2.BoundaryL2`.  The positive-order spaces are
still the coefficient Sobolev carriers; identifying them with the intrinsic Sobolev spaces of a
geometric boundary remains a separate obligation.
-/

open MeasureTheory

noncomputable section

namespace SteklovLean.BoundaryCircle

open SteklovLean.BoundaryRealL2

namespace ActualBoundarySobolevScale

abbrev B32 (κ : Type*) [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] :=
  ConjugateSymmetricFiniteHs κ (3 / 2 : ℝ)
abbrev V1 (κ : Type*) [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] :=
  ConjugateSymmetricFiniteHs κ (1 : ℝ)
abbrev B12 (κ : Type*) [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] :=
  ConjugateSymmetricFiniteHs κ (1 / 2 : ℝ)

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- The positive Sobolev orders use their literal coefficient carriers, while zero order is the
actual real `L²` space on the finite family of circles.  No `h0` premise is supplied. -/
noncomputable def fourierEquivalences (κ : Type*) [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ] :
    FourierBoundarySobolevEquivalences
      (B32 κ) (B12 κ) (V1 κ) (BoundaryL2 κ) κ :=
  { b32 := ContinuousLinearEquiv.refl ℝ _
    v1 := ContinuousLinearEquiv.refl ℝ _
    b12 := ContinuousLinearEquiv.refl ℝ _
    h0 := (boundaryFourierRealEquiv (κ := κ)).toContinuousLinearEquiv }

theorem fourierEquivalences_h0_apply (f : BoundaryL2 κ) :
    (fourierEquivalences κ).h0 f = boundaryFourierRealEquiv f := rfl

/-- The inverse of the actual Fourier equivalence is the explicit real synthesis already
constructed from the conjugate-symmetric coefficients. -/
theorem boundaryFourierRealEquiv_symm_apply
    (y : ConjugateSymmetricFiniteHs κ 0) :
    (boundaryFourierRealEquiv (κ := κ)).symm y = boundaryRealSynthesize y := by
  apply (boundaryFourierRealEquiv (κ := κ)).injective
  rw [(boundaryFourierRealEquiv (κ := κ)).apply_symm_apply]
  symm
  change boundaryFourierRealLinearIsometry (boundaryRealSynthesize y) = y
  apply Subtype.ext
  apply (finiteHsZeroEquivLp κ).injective
  change (finiteHsZeroEquivLp κ)
      ((finiteHsZeroEquivLp κ).symm
        (boundaryFourierLp (boundaryRealSynthesize y))) =
    finiteHsZeroEquivLp κ y.1
  rw [(finiteHsZeroEquivLp κ).apply_symm_apply,
    boundaryFourierLp_boundaryRealSynthesize]

/-- The exact `H^(3/2) → H^(1/2)` coefficient-preserving inclusion. -/
noncomputable def j32 : B32 κ →L[ℝ] B12 κ :=
  paper1J32Field (fourierEquivalences κ)

/-- The exact `H^(3/2) → H¹` coefficient-preserving inclusion. -/
noncomputable def i32 : B32 κ →L[ℝ] V1 κ :=
  paper1I32Field (fourierEquivalences κ)

/-- The actual `H^(1/2) → L²` inclusion, realized by coefficient inclusion followed by real
Fourier synthesis. -/
noncomputable def i12 : B12 κ →L[ℝ] BoundaryL2 κ :=
  paper1I12Field (fourierEquivalences κ)

/-- The actual `H¹ → L²` inclusion, realized by coefficient inclusion followed by real Fourier
synthesis. -/
noncomputable def emb : V1 κ →L[ℝ] BoundaryL2 κ :=
  paper1EmbField (fourierEquivalences κ)

/-- The transported boundary pairing on the actual real `L²` carrier. -/
noncomputable def bdry : B32 κ →L[ℝ] B12 κ →L[ℝ] ℝ :=
  paper1BoundaryPairingField (fourierEquivalences κ)

theorem j32_apply_coeff (f : B32 κ) (p : κ × ℤ) :
    (j32 f).1 p = f.1 p := by
  exact conjugateSymmetricFiniteHsInclusion_apply_coeff
    (κ := κ) (s := (1 / 2 : ℝ)) (t := (3 / 2 : ℝ)) (by norm_num) f p

theorem i32_apply_coeff (f : B32 κ) (p : κ × ℤ) :
    (i32 f).1 p = f.1 p := by
  exact conjugateSymmetricFiniteHsInclusion_apply_coeff
    (κ := κ) (s := (1 : ℝ)) (t := (3 / 2 : ℝ)) (by norm_num) f p

theorem i12_apply_synthesis (f : B12 κ) :
    i12 f = boundaryRealSynthesize (conjugateSymmetricFiniteHsHalfToZero f) := by
  change (boundaryFourierRealEquiv (κ := κ)).symm
      (conjugateSymmetricFiniteHsHalfToZero f) = _
  exact boundaryFourierRealEquiv_symm_apply _

theorem emb_apply_synthesis (f : V1 κ) :
    emb f = boundaryRealSynthesize
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (0 : ℝ))
        (t := (1 : ℝ)) (by norm_num) f) := by
  change (boundaryFourierRealEquiv (κ := κ)).symm
      (conjugateSymmetricFiniteHsInclusion (κ := κ) (s := (0 : ℝ))
        (t := (1 : ℝ)) (by norm_num) f) = _
  exact boundaryFourierRealEquiv_symm_apply _

/-- Both positive-order inclusion routes synthesize the same actual real boundary `L²` field. -/
theorem inclusion_square_commutes (f : B32 κ) :
    emb (i32 f) = i12 (j32 f) :=
  paper1_boundary_sobolev_inclusion_square_commutes (fourierEquivalences κ) f

/-- The model boundary Hilbert carrier is infinite-dimensional with no supplied equivalence or
infinite-dimensionality premise. -/
theorem H_infinite : ¬ FiniteDimensional ℝ (BoundaryL2 κ) :=
  paper1_H_infinite_of_fourier_equivalences (fourierEquivalences κ)

/-- The abstract transported pairing is literally the inner product of the two actual real
boundary `L²` inclusions. -/
theorem bdry_apply (f : B32 κ) (g : B12 κ) :
    bdry f g = inner ℝ (i12 (j32 f)) (i12 g) :=
  paper1BoundaryPairingField_apply (fourierEquivalences κ) f g

/-- The same pairing formula with both actual real Fourier syntheses displayed explicitly. -/
theorem bdry_apply_synthesis (f : B32 κ) (g : B12 κ) :
    bdry f g =
      inner ℝ
        (boundaryRealSynthesize
          (conjugateSymmetricFiniteHsHalfToZero (j32 f)))
        (boundaryRealSynthesize
          (conjugateSymmetricFiniteHsHalfToZero g)) := by
  rw [bdry_apply, i12_apply_synthesis, i12_apply_synthesis]

end ActualBoundarySobolevScale

end SteklovLean.BoundaryCircle

namespace SteklovLean.Paper1Input

open SteklovLean.BoundaryRealL2
open SteklovLean.BoundaryCircle
open SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]

/-- The complete boundary reduction with actual real `L²` at order zero.  In particular its
`fourier.h0` is constructed, not accepted as a premise. -/
noncomputable def actualBoundaryReductionInput :
    Paper1BoundaryReductionInput
      (B32 κ) (B12 κ) (V1 κ) (BoundaryL2 κ) κ :=
  paper1_boundary_input_of_fourier_equivalences (fourierEquivalences κ)

/-- All maps in the concrete reduction are exactly the maps constructed by the actual Fourier
scale. -/
theorem actualBoundaryReductionInput_fields :
    (actualBoundaryReductionInput (κ := κ)).emb = emb ∧
      (actualBoundaryReductionInput (κ := κ)).i32 = i32 ∧
      (actualBoundaryReductionInput (κ := κ)).i12 = i12 ∧
      (actualBoundaryReductionInput (κ := κ)).j32 = j32 ∧
      (actualBoundaryReductionInput (κ := κ)).bdry = bdry := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem actualBoundaryReductionInput_inclusion_square (f : B32 κ) :
    (actualBoundaryReductionInput (κ := κ)).emb
        ((actualBoundaryReductionInput (κ := κ)).i32 f) =
      (actualBoundaryReductionInput (κ := κ)).i12
        ((actualBoundaryReductionInput (κ := κ)).j32 f) :=
  inclusion_square_commutes f

theorem actualBoundaryReductionInput_H_infinite :
    ¬ FiniteDimensional ℝ (BoundaryL2 κ) :=
  H_infinite

/-- Paper1-shaped endpoint: the installed `bdry` is the actual real boundary `L²` inner product
of the installed inclusion/synthesis maps. -/
theorem actualBoundaryReductionInput_bdry_apply (f : B32 κ) (g : B12 κ) :
    (actualBoundaryReductionInput (κ := κ)).bdry f g =
      inner ℝ
        ((actualBoundaryReductionInput (κ := κ)).i12
          ((actualBoundaryReductionInput (κ := κ)).j32 f))
        ((actualBoundaryReductionInput (κ := κ)).i12 g) :=
  bdry_apply f g

end SteklovLean.Paper1Input

section AxiomCheck

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.fourierEquivalences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.fourierEquivalences

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.boundaryFourierRealEquiv_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.boundaryFourierRealEquiv_symm_apply

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.inclusion_square_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.inclusion_square_commutes

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.H_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.H_infinite

/-- info: 'SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.bdry_apply_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCircle.ActualBoundarySobolevScale.bdry_apply_synthesis

/-- info: 'SteklovLean.Paper1Input.actualBoundaryReductionInput_bdry_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1Input.actualBoundaryReductionInput_bdry_apply

end AxiomCheck
