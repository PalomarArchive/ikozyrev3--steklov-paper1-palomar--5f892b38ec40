module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.SecondOrderPre

@[expose] public section

/-!
# The strong supplied-connection Laplacian has the exact weighted target

The strong Hilbert--Schmidt pre-carrier already has a proved shifted `MemLp` trace-Laplacian
slot. This file packages that fact as an actual algebraic linear map into `W02` at the paper's
shifted weight. It deliberately asserts neither a norm bound nor a completion statement, and
the connection is still supplied rather than proved Levi--Civita.
-/

open MeasureTheory Bundle Set
open scoped Manifold Topology ContDiff

noncomputable section

namespace SteklovLean.SecondOrderPre

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The supplied trace-Hessian is an algebraic linear map from the verified strong
Hilbert--Schmidt pre-carrier to the exact shifted weighted `L²` target. This packages existing
membership proofs only: it does not make the map bounded, identify the pre-carrier with paper
`W^(2,2)`, or identify the supplied connection with Levi--Civita. -/
noncomputable def strongLaplacianToW02 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov →ₗ[ℝ]
      W02 I μ b rho (δ + 2) where
  toFun f :=
    (StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov f.property hcov).toLp _
  map_add' := by
    intro f g
    let hf := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov f.property hcov
    let hg := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov g.property hcov
    let hfg := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov
      (f + g).property hcov
    change hfg.toLp _ = hf.toLp _ + hg.toLp _
    calc
      hfg.toLp _ = (hf.add hg).toLp _ := MemLp.toLp_congr hfg (hf.add hg)
        (Filter.Eventually.of_forall fun x ↦
          CovariantHessian.laplacian_add I cov f.property.data.hasDiffGrad
            g.property.data.hasDiffGrad x)
      _ = hf.toLp _ + hg.toLp _ := MemLp.toLp_add hf hg
  map_smul' := by
    intro c f
    let hf := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov f.property hcov
    let hcf := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov
      (c • f).property hcov
    change hcf.toLp _ = c • hf.toLp _
    calc
      hcf.toLp _ = (hf.const_smul c).toLp _ := MemLp.toLp_congr hcf (hf.const_smul c)
        (Filter.Eventually.of_forall fun x ↦
          CovariantHessian.laplacian_smul I cov c f.property.data.hasDiffGrad x)
      _ = c • hf.toLp _ := MemLp.toLp_const_smul c hf

/-- On the verified strong supplied-connection core, the trace map satisfies the sharp
surface-dimensional Hilbert--Schmidt estimate in the exact shifted target norm.  This is a
norm estimate on the pre-carrier, not yet boundedness on a completed weak `W^(2,2)` space, and
does not identify `cov` with a Levi--Civita connection. -/
theorem norm_strongLaplacianToW02_le_sqrt_two_mul_hessianHilbertSchmidt
    [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (f : strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) :
    ‖strongLaplacianToW02 I μ b rho δ cov hE hcov f‖ ≤
      Real.sqrt 2 *
        (eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ)).toReal := by
  let hflap := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two I μ b rho δ cov
    f.property hcov
  let hfH := (memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
    I μ b rho δ hE cov f).mp f.property.data.memHessian
  have hm := hflap.aestronglyMeasurable
  rw [← MS.mu2_eq_mu0_shift_two I μ b rho δ] at hm
  have hbound := eLpNorm_laplacian_le_sqrt_two_mul_eLpNorm_hessianHilbertSchmidtNorm
    I μ b rho δ hE cov f hm
  have hprod_ne : ENNReal.ofReal (Real.sqrt 2) *
      eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfH.eLpNorm_ne_top
  calc
    ‖strongLaplacianToW02 I μ b rho δ cov hE hcov f‖ =
        (eLpNorm (CovariantHessian.laplacian I cov f) 2
          (MS.mu0 I μ b rho (δ + 2))).toReal := by
      change ‖hflap.toLp _‖ = _
      exact Lp.norm_toLp _ hflap
    _ = (eLpNorm (CovariantHessian.laplacian I cov f) 2
          (MS.mu2 I μ b rho δ)).toReal := by rw [MS.mu2_eq_mu0_shift_two]
    _ ≤ (ENNReal.ofReal (Real.sqrt 2) *
          eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ)).toReal :=
      ENNReal.toReal_mono hprod_ne hbound
    _ = Real.sqrt 2 *
        (eLpNorm (hessianHilbertSchmidtNorm I hE cov f) 2 (MS.mu2 I μ b rho δ)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end SteklovLean.SecondOrderPre

section AxiomCheck

/-- info: 'SteklovLean.SecondOrderPre.strongLaplacianToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongLaplacianToW02

/-- info: 'SteklovLean.SecondOrderPre.norm_strongLaplacianToW02_le_sqrt_two_mul_hessianHilbertSchmidt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongLaplacianToW02_le_sqrt_two_mul_hessianHilbertSchmidt

end AxiomCheck
