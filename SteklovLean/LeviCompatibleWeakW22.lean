module

public import SteklovLean.Paper1InvariantLaplacianCarrier
public import SteklovLean.WeakCorrectedHessianGluing

@[expose] public section

/-!
# Weak representatives whose Hessian uses the induced Levi–Civita connection

The legacy invariant carrier stores a Hessian independently of its scalar weak
derivatives. This module imposes the missing equation using the already constructed
`localCorrectedHessian`, hence the actual induced Christoffel coefficient, on each
atlas patch almost everywhere. The equation defines a linear subspace of the old
carrier. It excludes the independent Hessian remainder exhibited by the audit.

This is a repair of the raw representative contract. Closedness of the weak graph,
scalar extensionality from weak uniqueness on an adequate atlas, identification of
the completed space, and geometric trace/Dirichlet solvability remain to be proved.
The inherited norm still uses the ambient Riemannian bundle parameter; geometric
applications must fix it to the immersion's induced metric.
-/

open Bundle Manifold MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace SteklovLean.LeviCompatibleWeakW22

set_option synthInstance.maxHeartbeats 100000

open GenuineWeakW22 InvariantWeakW22 InvariantWeakLaplacian
open WeakCotangentTransition WeakCorrectedHessianTransition
open WeakCorrectedHessianGluing InducedCorrectedHessianBundle CovariantHessianTransition
open ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (b : Module.Basis (Fin 2) ℝ E) (F : C2Immersion (M := M) I)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem basisCovector_add (g h : Fin 2 → ℝ) :
    basisCovector b (g + h) = basisCovector b g + basisCovector b h := by
  ext v
  simp [basisCovector_apply, add_mul, Finset.sum_add_distrib]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem basisCovector_smul (c : ℝ) (g : Fin 2 → ℝ) :
    basisCovector b (c • g) = c • basisCovector b g := by
  ext v
  simp only [basisCovector_apply, Pi.smul_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem basisBilinear_add (g h : Fin 2 → Fin 2 → ℝ) :
    basisBilinear b (g + h) = basisBilinear b g + basisBilinear b h := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp [basisBilinear, basisCovector_add]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private theorem basisBilinear_smul (c : ℝ) (g : Fin 2 → Fin 2 → ℝ) :
    basisBilinear b (c • g) = c • basisBilinear b g := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp [basisBilinear, basisCovector_smul]
  ring

/-- The actual local Levi–Civita correction is linear in the weak derivative readings. -/
theorem localCorrectedHessian_add (x p : M)
    (g g' : Fin 2 → M → ℝ) (h h' : Fin 2 → Fin 2 → M → ℝ) :
    localCorrectedHessian F b x (g + g') (h + h') p =
      localCorrectedHessian F b x g h p + localCorrectedHessian F b x g' h' p := by
  ext v w
  simp only [localCorrectedHessian, chartCovariantTwoTensor_apply,
    correctedChartHessian_apply, Pi.add_apply, add_apply]
  rw [show (fun i ↦ g i p + g' i p) = (fun i ↦ g i p) + (fun i ↦ g' i p) from rfl,
    show (fun i j ↦ h i j p + h' i j p) =
      (fun i j ↦ h i j p) + (fun i j ↦ h' i j p) from rfl,
    basisCovector_add, basisBilinear_add]
  simp only [add_apply]
  ring

theorem localCorrectedHessian_smul (x p : M) (c : ℝ)
    (g : Fin 2 → M → ℝ) (h : Fin 2 → Fin 2 → M → ℝ) :
    localCorrectedHessian F b x (c • g) (c • h) p =
      c • localCorrectedHessian F b x g h p := by
  ext v w
  simp only [localCorrectedHessian, chartCovariantTwoTensor_apply,
    correctedChartHessian_apply, Pi.smul_apply, smul_apply]
  rw [show (fun i ↦ c • g i p) = c • (fun i ↦ g i p) from rfl,
    show (fun i j ↦ c • h i j p) = c • (fun i j ↦ h i j p) from rfl,
    basisCovector_smul, basisBilinear_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem localCorrectedHessian_zero (x p : M) :
    localCorrectedHessian F b x 0 0 p = 0 := by
  ext v w
  simp [localCorrectedHessian, correctedChartHessian, basisBilinear, basisCovector,
    chartCovariantTwoTensor]

variable (ν : Measure M) (A : WeakW22Atlas (M := M) I)

/-- The missing tensor/weak-derivative equation, using the immersion's actual connection. -/
def HasLeviHessian (u : WeakW22Raw I A) : Prop :=
  ∀ n, ∀ᵐ p ∂ν.restrict (A.patch n),
    u.hessian p = localCorrectedHessian F b (A.centres n)
      (u.gradientCoeff n) (u.rawSecondCoeff n) p

theorem HasLeviHessian.zero : HasLeviHessian I b F ν A 0 := by
  intro n
  filter_upwards [] with p
  exact (localCorrectedHessian_zero I b F (A.centres n) p).symm

theorem HasLeviHessian.add {u v : WeakW22Raw I A}
    (hu : HasLeviHessian I b F ν A u) (hv : HasLeviHessian I b F ν A v) :
    HasLeviHessian I b F ν A (u + v) := by
  intro n
  filter_upwards [hu n, hv n] with p hup hvp
  change u.hessian p + v.hessian p = _
  rw [hup, hvp]
  exact (localCorrectedHessian_add I b F (A.centres n) p
    (u.gradientCoeff n) (v.gradientCoeff n) (u.rawSecondCoeff n) (v.rawSecondCoeff n)).symm

theorem HasLeviHessian.smul {u : WeakW22Raw I A}
    (hu : HasLeviHessian I b F ν A u) (c : ℝ) :
    HasLeviHessian I b F ν A (c • u) := by
  intro n
  filter_upwards [hu n] with p hup
  change c • u.hessian p = _
  rw [hup]
  exact (localCorrectedHessian_smul I b F (A.centres n) p c
    (u.gradientCoeff n) (u.rawSecondCoeff n)).symm

/-- If both weak derivative readings vanish, compatibility forces the stored Hessian to
vanish almost everywhere globally. Only the already explicit countable patch cover is used. -/
theorem HasLeviHessian.hessian_eq_zero_of_coeff_zero {u : WeakW22Raw I A}
    (hu : HasLeviHessian I b F ν A u) (hg : u.gradientCoeff = 0)
    (hh : u.rawSecondCoeff = 0) : ∀ᵐ p ∂ν, u.hessian p = 0 := by
  have hpatch : ∀ n, ∀ᵐ p ∂ν.restrict (A.patch n), u.hessian p = 0 := by
    intro n
    filter_upwards [hu n] with p hp
    simpa only [hg, hh, Pi.zero_apply, localCorrectedHessian_zero] using hp
  have hall : ∀ᵐ p ∂ν, ∀ n, p ∈ A.patch n → u.hessian p = 0 :=
    ae_all_iff.mpr (fun n ↦ (ae_restrict_iff' (A.patch_measurable n)).mp (hpatch n))
  filter_upwards [hall] with p hp
  obtain ⟨n, hn⟩ := A.cover p
  exact hp n hn

section WeightedCarrier

variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)

/-- The compatible raw representatives form a subspace with the inherited graph seminorm. -/
def compatibleSubmodule : Submodule ℝ (InvariantWeakW22T I μ b rho δ hE A) where
  carrier := fun u ↦ HasLeviHessian I b F (MS.mu2 I μ b rho δ) A
    (InvariantWeakW22T.raw I μ b u)
  zero_mem' := HasLeviHessian.zero I b F (MS.mu2 I μ b rho δ) A
  add_mem' := fun hu hv ↦ HasLeviHessian.add I b F (MS.mu2 I μ b rho δ) A hu hv
  smul_mem' := fun c _ hu ↦ HasLeviHessian.smul I b F (MS.mu2 I μ b rho δ) A hu c

/-- Raw carrier with the actual connection equation. No completeness or density is claimed. -/
abbrev CompatibleWeakW22 := ↥(compatibleSubmodule I b F A μ rho δ hE)

/-- Restrict the previously proved bounded tensor trace to the repaired raw carrier. -/
def compatibleTraceToW02 : CompatibleWeakW22 I b F A μ rho δ hE →L[ℝ]
    W02 I μ b rho (δ + 2) :=
  (invariantWeakTraceToW02CLM I μ b rho δ hE A).comp
    (compatibleSubmodule I b F A μ rho δ hE).subtypeL

theorem norm_compatibleTraceToW02_le
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    ‖compatibleTraceToW02 I b F A μ rho δ hE u‖ ≤ Real.sqrt 2 * ‖u‖ :=
  norm_invariantWeakTraceToW02_le_sqrt_two_mul I μ b rho δ hE A u

end WeightedCarrier
/-- info: 'SteklovLean.LeviCompatibleWeakW22.localCorrectedHessian_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localCorrectedHessian_add

/-- info: 'SteklovLean.LeviCompatibleWeakW22.localCorrectedHessian_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localCorrectedHessian_smul

/-- info: 'SteklovLean.LeviCompatibleWeakW22.localCorrectedHessian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localCorrectedHessian_zero

/-- info: 'SteklovLean.LeviCompatibleWeakW22.HasLeviHessian.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasLeviHessian.zero

/-- info: 'SteklovLean.LeviCompatibleWeakW22.HasLeviHessian.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasLeviHessian.add

/-- info: 'SteklovLean.LeviCompatibleWeakW22.HasLeviHessian.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasLeviHessian.smul

/-- info: 'SteklovLean.LeviCompatibleWeakW22.HasLeviHessian.hessian_eq_zero_of_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasLeviHessian.hessian_eq_zero_of_coeff_zero


/-- info: 'SteklovLean.LeviCompatibleWeakW22.compatibleSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleSubmodule

/-- info: 'SteklovLean.LeviCompatibleWeakW22.compatibleTraceToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compatibleTraceToW02

/-- info: 'SteklovLean.LeviCompatibleWeakW22.norm_compatibleTraceToW02_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_compatibleTraceToW02_le

end SteklovLean.LeviCompatibleWeakW22
