module

public import SteklovLean.HalfSpaceWeakFirstGreen

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace SteklovLean.HalfSpaceWeakH2Green
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWeakFirstTrace HalfSpaceWeakFirstGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- Compact weak H2 data construct all Green traces by the previously
proved first-order trace theorem, applied to the value and each first row.
No trace, Green identity or smooth approximation is supplied as a premise. -/
def of_weak {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν) (hH : ∀ i j, MemLp (H i j) 2 ν)
    (hfirst : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (J i) (coordinateAxis i) openUpperHalfPlane)
    (hsecond : ∀ i j, WeakDeriv.HasWeakLineDerivAtOn volume (J i) (H i j) (coordinateAxis j) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f))
    (hJc : ∀ i, HasCompactSupport (upperHalfPlane.indicator (J i))) :
    UpperGreenW22Data f J H where
  valueTrace := weakTrace hf hJ hfirst hfc
  firstTrace i := weakTrace (hJ i) (hH i) (hsecond i) (hJc i)
  value_memLp := hf
  first_memLp := hJ
  second_memLp := hH
  valueTrace_memLp := Lp.memLp _
  firstTrace_memLp _ := Lp.memLp _
  firstGreen i _ hφ hc := weakTrace_green hf hJ hfirst hfc i hφ hc
  secondGreen i j _ hφ hc := weakTrace_green (hJ i) (hH i) (hsecond i) (hJc i) j hφ hc

end SteklovLean.HalfSpaceWeakH2Green

/-- info: 'SteklovLean.HalfSpaceWeakH2Green.of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakH2Green.of_weak
