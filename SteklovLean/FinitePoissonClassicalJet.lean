module

public import SteklovLean.FullChartH32PoissonApproximation
public import SteklovLean.ScaledClassicalJet

@[expose] public section

/-!
# Classical jet of the concrete finite Poisson scalar

The finite Fourier representative is placed on the canonical coordinate plane.  Its physical
scaled version is definitionally the unscaled periodic scalar composed with the inverse-angle
affine map, so the complete classical two-jet is exactly the rescaled jet proved in
`ScaledClassicalJet`.
-/

noncomputable section

open Function
open scoped ContDiff

namespace SteklovLean.FinitePoissonClassicalJet

open HalfSpaceW22Extension HalfSpaceSmoothGreenWitness
open FullChartH32PoissonApproximation FullChartPlateauJetMultiplier ScaledClassicalJet
open FiniteCircleSobolevSynthesis

/-- The concrete finite cutoff Poisson scalar on the canonical normal-angle plane. -/
def unscaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2))
    (N : ℕ) (i : Fin r) (x : CoordinatePlane) : ℝ :=
  localFinitePoissonField ha g N i (cle x)

/-- It is smooth of every order as a literal finite Fourier scalar. -/
theorem unscaledFinitePoisson_smooth {r : ℕ} {a : ℝ} (ha : 0 < a)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    ContDiff ℝ ∞ (unscaledFinitePoisson ha g N i) :=
  (localFinitePoissonField_contDiff ha g N i).comp cle.contDiff

/-- The same scalar in physical normal-tangential coordinates. -/
def scaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (x : CoordinatePlane) : ℝ :=
  localFinitePoissonField ha g N i (x 0, x 1 / scale + Real.pi)

/-- Physical scaling is literally composition with the inverse-angle affine map. -/
theorem scaledFinitePoisson_eq_comp {r : ℕ} {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    scaledFinitePoisson ha scale g N i =
      unscaledFinitePoisson ha g N i ∘ physicalAngleMap scale := by
  funext x
  simp [scaledFinitePoisson, unscaledFinitePoisson, physicalAngleMap]

/-- Exact seven-slot classical two-jet of the scaled finite Poisson scalar. -/
theorem classicalJet_scaledFinitePoisson {r : ℕ} {a : ℝ} (ha : 0 < a) (scale : ℝ)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (x : CoordinatePlane) :
    classicalJet (scaledFinitePoisson ha scale g N i) x =
      rescaleJet scale
        (classicalJet (unscaledFinitePoisson ha g N i) (physicalAngleMap scale x)) := by
  rw [scaledFinitePoisson_eq_comp]
  exact classicalJet_comp_physicalAngleMap
    ((unscaledFinitePoisson_smooth ha g N i).of_le (by norm_num)) scale x

/-- The physical scaled classical jet has the explicit fixed-scale energy bound. -/
theorem energy_classicalJet_scaledFinitePoisson_le {r : ℕ} {a : ℝ} (ha : 0 < a)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) (x : CoordinatePlane) :
    energy (classicalJet (scaledFinitePoisson ha scale g N i) x) ≤
      (1 + scale⁻¹ ^ 2 + scale⁻¹ ^ 4) *
        energy (classicalJet (unscaledFinitePoisson ha g N i)
          (physicalAngleMap scale x)) := by
  rw [classicalJet_scaledFinitePoisson]
  exact energy_rescaleJet_le scale _

end SteklovLean.FinitePoissonClassicalJet

section AxiomCheck

/-- info: 'SteklovLean.FinitePoissonClassicalJet.scaledFinitePoisson_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalJet.scaledFinitePoisson_eq_comp

/-- info: 'SteklovLean.FinitePoissonClassicalJet.classicalJet_scaledFinitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalJet.classicalJet_scaledFinitePoisson

/-- info: 'SteklovLean.FinitePoissonClassicalJet.energy_classicalJet_scaledFinitePoisson_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePoissonClassicalJet.energy_classicalJet_scaledFinitePoisson_le

end AxiomCheck
