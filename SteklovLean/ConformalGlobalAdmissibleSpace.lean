module

public import SteklovLean.ConformalVariableOrderPunctureAdmissibility

@[expose] public section

/-!
# The global admissible harmonic space and its zero-boundary kernel

The local varying-order construction is a space of families of functions on
punctured coordinate disks.  The paper, however, defines `𝓗` as a space of
single functions on the original surface.  This module supplies the missing
literal bridge: take the readings of one global function in all puncture
charts, pull the local admissible submodule back along that linear map, and
then intersect with the smooth harmonic subspace.  Intersecting once more
with the kernel of the physical boundary trace gives the paper's `K`.

The smooth harmonic subspace and trace are parameters here so that this
purely algebraic assembly can be instantiated by the compactified geometric
operators without duplicating their analytic construction.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SteklovLean.ConformalGlobalAdmissibleSpace

open SteklovLean.ConformalVariableOrderAsymptoticData
open SteklovLean.ConformalVariableOrderPunctureAdmissibility

variable {M J B : Type*} [TopologicalSpace M] [Fintype J]
  [AddCommGroup B] [Module ℝ B]

/-- Simultaneous readings of one global scalar function in the actual
puncture coordinates. -/
def chartReadings (p : J → OpenPartialHomeomorph M ℂ) :
    (M → ℝ) →ₗ[ℝ] J → ℂ → ℝ where
  toFun u l z := u ((p l).symm z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem chartReadings_apply
    (p : J → OpenPartialHomeomorph M ℂ) (u : M → ℝ) (l : J) (z : ℂ) :
    chartReadings p u l z = u ((p l).symm z) :=
  rfl

/-- Global functions whose genuine end-chart readings have the bounded
principal remainders required in the paper. -/
def globalAdmissibleSubmodule (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ) : Submodule ℝ (M → ℝ) :=
  (admissibleSubmodule order R).comap (chartReadings p)

theorem mem_globalAdmissibleSubmodule_iff
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ) (u : M → ℝ) :
    u ∈ globalAdmissibleSubmodule order R p ↔
      ∃ c : Coefficients J order,
        HasCoefficients order R (chartReadings p u) c :=
  Iff.rfl

/-- The chart readings, now regarded as an element of the local admissible
submodule. -/
def admissibleReadings (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ) :
    globalAdmissibleSubmodule order R p →ₗ[ℝ]
      admissibleSubmodule order R :=
  ((chartReadings p).domRestrict
    (globalAdmissibleSubmodule order R p)).codRestrict
      (admissibleSubmodule order R) fun u ↦ u.property

@[simp] theorem admissibleReadings_apply
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (u : globalAdmissibleSubmodule order R p) (l : J) (z : ℂ) :
    (admissibleReadings order R p u).1 l z = u.1 ((p l).symm z) :=
  rfl

/-- Canonical principal coefficients of one global admissible function. -/
def globalCoefficientMap (order : J → ℕ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) (p : J → OpenPartialHomeomorph M ℂ) :
    globalAdmissibleSubmodule order R p →ₗ[ℝ] Coefficients J order :=
  (coefficientMap order R hR).comp (admissibleReadings order R p)

theorem globalCoefficientMap_hasCoefficients
    (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
    (p : J → OpenPartialHomeomorph M ℂ)
    (u : globalAdmissibleSubmodule order R p) :
    HasCoefficients order R (chartReadings p u.1)
      (globalCoefficientMap order R hR p u) :=
  coefficientMap_hasCoefficients order R hR (admissibleReadings order R p u)

theorem globalCoefficientMap_eq_of_hasCoefficients
    (order : J → ℕ) (R : J → ℝ) (hR : ∀ l, 0 < R l)
    (p : J → OpenPartialHomeomorph M ℂ)
    (u : globalAdmissibleSubmodule order R p)
    (c : Coefficients J order)
    (hc : HasCoefficients order R (chartReadings p u.1) c) :
    globalCoefficientMap order R hR p u = c :=
  coefficientMap_eq_of_hasCoefficients order R hR
    (admissibleReadings order R p u) c hc

/-- The paper's `𝓗`: globally admissible functions which lie in the chosen
subspace of smooth harmonic functions on the actual surface. -/
def admissibleHarmonicSpace (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ)) : Submodule ℝ (M → ℝ) :=
  globalAdmissibleSubmodule order R p ⊓ smoothHarmonic

theorem mem_admissibleHarmonicSpace_iff
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ)) (u : M → ℝ) :
    u ∈ admissibleHarmonicSpace order R p smoothHarmonic ↔
      u ∈ smoothHarmonic ∧
        ∃ c : Coefficients J order,
          HasCoefficients order R (chartReadings p u) c := by
  simp [admissibleHarmonicSpace, mem_globalAdmissibleSubmodule_iff,
    and_comm]

/-- Forget harmonicity while retaining the proof of global admissibility. -/
def admissibleHarmonicToAdmissible (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ)) :
    admissibleHarmonicSpace order R p smoothHarmonic →ₗ[ℝ]
      globalAdmissibleSubmodule order R p :=
  (admissibleHarmonicSpace order R p smoothHarmonic).subtype.codRestrict
    (globalAdmissibleSubmodule order R p) fun u ↦ u.property.1

/-- Principal-coefficient extraction on the literal global harmonic space
`𝓗`. -/
def harmonicCoefficientMap (order : J → ℕ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ)) :
    admissibleHarmonicSpace order R p smoothHarmonic →ₗ[ℝ]
      Coefficients J order :=
  (globalCoefficientMap order R hR p).comp
    (admissibleHarmonicToAdmissible order R p smoothHarmonic)

/-- The paper's `K`: admissible smooth harmonic functions with zero physical
boundary trace. -/
def zeroBoundaryKernel (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B) : Submodule ℝ (M → ℝ) :=
  admissibleHarmonicSpace order R p smoothHarmonic ⊓ LinearMap.ker trace

theorem mem_zeroBoundaryKernel_iff
    (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B) (u : M → ℝ) :
    u ∈ zeroBoundaryKernel order R p smoothHarmonic trace ↔
      u ∈ smoothHarmonic ∧
      (∃ c : Coefficients J order,
        HasCoefficients order R (chartReadings p u) c) ∧
      trace u = 0 := by
  simp [zeroBoundaryKernel, mem_admissibleHarmonicSpace_iff, and_assoc]

/-- Forget the zero-boundary condition and view an element of `K` as an
element of `𝓗`. -/
def zeroBoundaryToHarmonic (order : J → ℕ) (R : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B) :
    zeroBoundaryKernel order R p smoothHarmonic trace →ₗ[ℝ]
      admissibleHarmonicSpace order R p smoothHarmonic :=
  (zeroBoundaryKernel order R p smoothHarmonic trace).subtype.codRestrict
    (admissibleHarmonicSpace order R p smoothHarmonic) fun u ↦ u.property.1

/-- Principal coefficients restricted to the paper's zero-boundary kernel
`K`; this is the map used by the corrected-mode dimension argument. -/
def kernelCoefficientMap (order : J → ℕ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l) (p : J → OpenPartialHomeomorph M ℂ)
    (smoothHarmonic : Submodule ℝ (M → ℝ))
    (trace : (M → ℝ) →ₗ[ℝ] B) :
    zeroBoundaryKernel order R p smoothHarmonic trace →ₗ[ℝ]
      Coefficients J order :=
  (harmonicCoefficientMap order R hR p smoothHarmonic).comp
    (zeroBoundaryToHarmonic order R p smoothHarmonic trace)

end SteklovLean.ConformalGlobalAdmissibleSpace

section AxiomCheck

open SteklovLean.ConformalGlobalAdmissibleSpace

/-- info: 'SteklovLean.ConformalGlobalAdmissibleSpace.globalCoefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms globalCoefficientMap

/-- info: 'SteklovLean.ConformalGlobalAdmissibleSpace.mem_zeroBoundaryKernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_zeroBoundaryKernel_iff

/-- info: 'SteklovLean.ConformalGlobalAdmissibleSpace.kernelCoefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernelCoefficientMap

end AxiomCheck
