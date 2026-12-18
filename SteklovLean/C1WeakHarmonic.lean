module

public import SteklovLean.WeakHarmonicScalarTests
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-! # Actual C1 harmonic functions as local weak graphs and Laplace tests -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology BigOperators Laplacian
namespace SteklovLean.C1WeakHarmonic
open WeakDeriv EuclideanClosable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A C1 scalar supplies its actual directional weak graph and local L2 data. -/
theorem weak_graph {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (v : E) : HasWeakLineDerivAtOnLocallyL2 volume f (fun x ↦ fderiv ℝ f x v) v U := by
  have hdf := (hf.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply (continuousOn_const (c := v))
  refine ⟨hasWeakLineDerivAtOn_of_differentiableOn hU v
    (fun x hx ↦ ((hf.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx))
    hf.continuousOn hdf, ?_⟩
  intro K hK hKU
  have hm {q : E → ℝ} (hq : ContinuousOn q K) : MemLp q 2 (volume.restrict K) := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hq
    exact MemLp.of_bound (hq.aemeasurable hK.measurableSet).aestronglyMeasurable B
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hB x hx)
  exact ⟨hm (hf.continuousOn.mono hKU), hm (hdf.mono hKU)⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The metric-dual derivative pairing is the true sum of directional
products in any orthonormal basis. -/
theorem pairing_eq_sum (b : OrthonormalBasis (Fin 2) ℝ E) (L K : E →L[ℝ] ℝ) :
    L ((InnerProductSpace.toDual ℝ E).symm K) = ∑ i, L (b i) * K (b i) := by
  rw [← b.toBasis.sum_repr ((InnerProductSpace.toDual ℝ E).symm K), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    smul_eq_mul]
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, mul_comm]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem laplacian_test_eq (b : OrthonormalBasis (Fin 2) ℝ E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E) :
    (Δ φ) x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ φ y (b i)) x (b i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hD : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hd := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x
    (hD.differentiable (by simp) x).hasFDerivAt
  exact (congrArg (fun D : E →L[ℝ] ℝ ↦ D (b i)) hd.fderiv).symm

/-- The actual derivative pairing gives the corresponding whole-space test
sum; compact support makes all contributions outside the open domain vanish. -/
theorem gradient_identity (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {U : Set E}
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ f x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x))) = 0) :
    ∀ η : E → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ U →
      (∫ x, ∑ i, fderiv ℝ f x (b i) * fderiv ℝ η x (b i)) = 0 := by
  intro η hη hηc hηU
  have h := hh η hη hηc hηU
  simp only [pairing_eq_sum b] at h
  have hr : (∫ x in U, ∑ i, fderiv ℝ f x (b i) * fderiv ℝ η x (b i)) =
      ∫ x, ∑ i, fderiv ℝ f x (b i) * fderiv ℝ η x (b i) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hd : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ (fun hs ↦ hx (hηU hs))
      simp only [hd, zero_apply, mul_zero, Finset.sum_const_zero])
  exact hr.symm.trans h

/-- The compact-test gradient equation yields the genuine scalar Laplacian
identity, with integrability, on the original open domain. -/
theorem scalar_identity (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hh : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, fderiv ℝ f x ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x))) = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x ↦ f x * (Δ φ) x) ∧ (∫ x, f x * (Δ φ) x) = 0 := by
  simpa only [laplacian_test_eq b hφ] using WeakHarmonicScalarTests.scalar_identity hU
    (fun i ↦ weak_graph hU hf (b i)) (gradient_identity b hh) hφ hφc hφU

end SteklovLean.C1WeakHarmonic

/-- info: 'SteklovLean.C1WeakHarmonic.weak_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonic.weak_graph

/-- info: 'SteklovLean.C1WeakHarmonic.pairing_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonic.pairing_eq_sum

/-- info: 'SteklovLean.C1WeakHarmonic.gradient_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonic.gradient_identity

/-- info: 'SteklovLean.C1WeakHarmonic.scalar_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.C1WeakHarmonic.scalar_identity
