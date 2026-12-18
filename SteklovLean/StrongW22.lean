module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.StrongLaplacian
public import SteklovLean.MeasureFinite

@[expose] public section

/-!
# A strong supplied-connection second-order graph completion

This file deliberately does **not** define Paper 1's `W^(2,2)_δ`.  It equips the already proved
strong supplied-connection pre-carrier with the sum of its three exact weighted `L²` slots and
will complete that graph norm.  No weak chart gluing or Levi--Civita identification is supplied.
-/

open MeasureTheory Bundle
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

/-- A wrapper prevents Lean from inheriting the irrelevant uniform-convergence structure of the
underlying function subtype before the graph seminorm is installed. -/
def StrongW22T [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) : Type _ :=
  ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov)

namespace StrongW22T

instance instAddCommGroup [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    AddCommGroup (StrongW22T I μ b rho δ cov hE hcov) :=
  inferInstanceAs (AddCommGroup ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov))

instance instModule [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Module ℝ (StrongW22T I μ b rho δ cov hE hcov) :=
  inferInstanceAs (Module ℝ ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov))

def fn [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) : M → ℝ :=
  ((show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v) : M → ℝ)

theorem data [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    StrongHilbertSchmidtData I μ b rho δ cov (fn I μ b rho δ cov hE hcov v) :=
  (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v).property

@[simp] theorem fn_zero [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    fn I μ b rho δ cov hE hcov (0 : StrongW22T I μ b rho δ cov hE hcov) = 0 := rfl

@[simp] theorem fn_add [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u v : StrongW22T I μ b rho δ cov hE hcov) :
    fn I μ b rho δ cov hE hcov (u + v) =
      fn I μ b rho δ cov hE hcov u + fn I μ b rho δ cov hE hcov v := rfl

@[simp] theorem fn_neg [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    fn I μ b rho δ cov hE hcov (-v) = -fn I μ b rho δ cov hE hcov v := rfl

@[simp] theorem fn_smul [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (c : ℝ) (v : StrongW22T I μ b rho δ cov hE hcov) :
    fn I μ b rho δ cov hE hcov (c • v) = c • fn I μ b rho δ cov hE hcov v := rfl

end StrongW22T

/-- The three-slot graph norm on the strong supplied-connection carrier. The `ℓ¹` combination
is an intentional graph-norm choice; all three summands are the exact paper-weighted `L²` slots. -/
def strongW22GraphNorm [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) : ℝ :=
  MS.aTerm I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v) +
    MS.bTerm I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v) +
      hessianHilbertSchmidtTerm I μ b rho δ hE cov (StrongW22T.fn I μ b rho δ cov hE hcov v)

theorem strongW22GraphNorm_zero [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    strongW22GraphNorm I μ b rho δ cov hE hcov
      (0 : StrongW22T I μ b rho δ cov hE hcov) = 0 := by
  unfold strongW22GraphNorm MS.aTerm MS.bTerm hessianHilbertSchmidtTerm
  rw [StrongW22T.fn_zero]
  rw [show (0 : M → ℝ) = fun _ : M ↦ (0 : ℝ) from rfl, Pointwise.dfNorm_const]
  have hzero : hessianHilbertSchmidtNorm I hE cov (fun _ : M ↦ (0 : ℝ)) = 0 := by
    change hessianHilbertSchmidtNorm I hE cov (0 : M → ℝ) = 0
    funext x
    unfold hessianHilbertSchmidtNorm CovariantHessian.hessianFrameNorm
      CovariantHessian.hessianFrameSq
    rw [CovariantHessian.hessian_zero]
    simp
  rw [hzero]
  simp

/-- The three-slot graph norm is subadditive on the strong supplied-connection carrier. -/
theorem strongW22GraphNorm_add_le [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22GraphNorm I μ b rho δ cov hE hcov (u + v) ≤
      strongW22GraphNorm I μ b rho δ cov hE hcov u +
        strongW22GraphNorm I μ b rho δ cov hE hcov v := by
  unfold strongW22GraphNorm
  rw [StrongW22T.fn_add]
  have ha := MS.aTerm_add_le I μ b rho δ
    (StrongW22T.data I μ b rho δ cov hE hcov u).data.memW12
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.memW12
  have hb := MS.bTerm_add_le I μ b rho δ
    (StrongW22T.data I μ b rho δ cov hE hcov u).data.memW12
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.memW12
    (fun x ↦ (StrongW22T.data I μ b rho δ cov hE hcov u).data.hasDiffGrad.1.1 x)
    (fun x ↦ (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad.1.1 x)
    (((StrongW22T.data I μ b rho δ cov hE hcov u).data.hasDiffGrad.1.add I
      (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad.1).measurable_dfNorm I).aestronglyMeasurable
  have hc := hessianHilbertSchmidtTerm_add_le I μ b rho δ hE cov
    (StrongW22T.data I μ b rho δ cov hE hcov u).data.memHessian
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.memHessian
    (StrongW22T.data I μ b rho δ cov hE hcov u).data.hasDiffGrad
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad
    (by
      rw [← StrongW22T.fn_add]
      exact ((memHessianHilbertSchmidtLp_iff_memLp_hessianHilbertSchmidtNorm
        I μ b rho δ hE cov _).mp
        (StrongW22T.data I μ b rho δ cov hE hcov (u + v)).data.memHessian).aestronglyMeasurable)
  linarith

/-- The three-slot graph norm is absolutely homogeneous on the strong carrier. -/
theorem strongW22GraphNorm_smul [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (c : ℝ) (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22GraphNorm I μ b rho δ cov hE hcov (c • v) =
      |c| * strongW22GraphNorm I μ b rho δ cov hE hcov v := by
  unfold strongW22GraphNorm
  rw [StrongW22T.fn_smul]
  rw [MS.aTerm_smul,
    MS.bTerm_smul I μ b rho δ c
      (fun x ↦ (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad.1.1 x),
    hessianHilbertSchmidtTerm_smul I μ b rho δ hE cov c
      (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad]
  ring

/-- If the exact zeroth weighted measure sees every nonempty open set, the three-slot strong
graph functional separates its explicitly continuous carrier. This does **not** establish that
the constructed Riemannian weighted measure has this property, nor does it identify the carrier
with paper `W^(2,2)`. -/
theorem strongW22GraphNorm_eq_zero_iff_of_isOpenPosMeasure [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    [Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ)]
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22GraphNorm I μ b rho δ cov hE hcov v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have ha : MS.aTerm I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v) = 0 := by
      unfold strongW22GraphNorm at h
      have hA := MS.aTerm_nonneg I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v)
      have hB := MS.bTerm_nonneg I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v)
      have hC := hessianHilbertSchmidtTerm_nonneg I μ b rho δ hE cov
        (StrongW22T.fn I μ b rho δ cov hE hcov v)
      linarith
    have he : eLpNorm (StrongW22T.fn I μ b rho δ cov hE hcov v) 2 (MS.mu0 I μ b rho δ) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp ha with hzero | htop
      · exact hzero
      · exact False.elim ((StrongW22T.data I μ b rho δ cov hE hcov v).data.memW12.1.eLpNorm_ne_top htop)
    have hae : StrongW22T.fn I μ b rho δ cov hE hcov v =ᵐ[MS.mu0 I μ b rho δ] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).mp he
    have hcont : Continuous (StrongW22T.fn I μ b rho δ cov hE hcov v) :=
      (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad.1.1.continuous
    have hfun : StrongW22T.fn I μ b rho δ cov hE hcov v = 0 :=
      (Continuous.ae_eq_iff_eq (MS.mu0 I μ b rho δ) hcont continuous_zero).mp hae
    apply Subtype.ext
    exact hfun
  · rintro rfl
    exact strongW22GraphNorm_zero I μ b rho δ cov hE hcov

set_option linter.style.haveILetI false in
/-- In the boundaryless model scope, the constructed Riemannian volume and a continuous strictly
positive paper weight discharge the full-support premise of the strong graph separation theorem.

This removes an actual conditional premise from the supplied-connection strong carrier.  It does
not cover charts with corners (in particular, it says nothing about the paper surface boundary),
and it neither identifies this completion with weak `W^(2,2)` nor constructs a Levi--Civita
connection. -/
theorem strongW22GraphNorm_eq_zero_iff_of_boundaryless_riemannianMeasure
    [IsManifold I 2 M] [I.Boundaryless]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22GraphNorm I μ b rho δ cov hE hcov v = 0 ↔ v = 0 := by
  letI : Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure I μ b
  letI : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    MS.isOpenPosMeasure_mu0_of_riemannianMeasure I μ b rho δ hrho hrhop
  exact strongW22GraphNorm_eq_zero_iff_of_isOpenPosMeasure I μ b rho δ cov hE hcov v

set_option linter.style.haveILetI false in
/-- The constructed Riemannian volume and a continuous strictly positive paper weight discharge
the full-support premise of the strong graph separation theorem on a manifold with corners.

The boundary/corner argument comes from the closure of the interior of an extended-chart target;
it proves only separation of the explicitly supplied strong carrier.  It does not identify the
completion with weak `W^(2,2)`, give a boundary trace theorem, or construct a Levi--Civita
connection. -/
theorem strongW22GraphNorm_eq_zero_iff_of_riemannianMeasure
    [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22GraphNorm I μ b rho δ cov hE hcov v = 0 ↔ v = 0 := by
  letI : Measure.IsOpenPosMeasure (riemannianMeasure (M := M) I μ b) :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold I μ b
  letI : Measure.IsOpenPosMeasure (MS.mu0 I μ b rho δ) :=
    MS.isOpenPosMeasure_mu0_of_riemannianMeasure I μ b rho δ hrho hrhop
  exact strongW22GraphNorm_eq_zero_iff_of_isOpenPosMeasure I μ b rho δ cov hE hcov v

/-- The exact three-slot graph functional is a seminorm on the strong carrier.  It is deliberately
not called a norm unconditionally: separation is available only under the explicit full-support
premise above, while weak closure and paper-level `W^(2,2)` identification remain unproved. -/
def strongW22GraphSeminorm [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    AddGroupSeminorm (StrongW22T I μ b rho δ cov hE hcov) where
  toFun := strongW22GraphNorm I μ b rho δ cov hE hcov
  map_zero' := strongW22GraphNorm_zero I μ b rho δ cov hE hcov
  add_le' := strongW22GraphNorm_add_le I μ b rho δ cov hE hcov
  neg' := by
    intro v
    simpa using strongW22GraphNorm_smul I μ b rho δ cov hE hcov (-1) v

instance instSeminormedStrongW22T [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    SeminormedAddCommGroup (StrongW22T I μ b rho δ cov hE hcov) :=
  (strongW22GraphSeminorm I μ b rho δ cov hE hcov).toSeminormedAddCommGroup

theorem norm_StrongW22T [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    ‖v‖ = strongW22GraphNorm I μ b rho δ cov hE hcov v := rfl

instance instNormedSpaceStrongW22T [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    NormedSpace ℝ (StrongW22T I μ b rho δ cov hE hcov) where
  norm_smul_le c v := le_of_eq (strongW22GraphNorm_smul I μ b rho δ cov hE hcov c v)

/-- The strong second-order carrier has an honest `W^(1,2)` carrier element: its supplied
second-order data include a continuous gradient and the exact two first-order weighted slots. -/
def strongW22TToW12T [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22T I μ b rho δ cov hE hcov →ₗ[ℝ] MS.C1dT I μ b rho δ where
  toFun v := ⟨StrongW22T.fn I μ b rho δ cov hE hcov v,
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.hasDiffGrad.1,
    (StrongW22T.data I μ b rho δ cov hE hcov v).data.memW12⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `W^(1,2)` graph norm is bounded by the supplied three-slot second-order graph norm. -/
theorem norm_strongW22TToW12T_le [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    ‖strongW22TToW12T I μ b rho δ cov hE hcov v‖ ≤ ‖v‖ := by
  rw [MS.norm_C1dT, norm_StrongW22T]
  change MS.w12Norm I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v) ≤ _
  unfold MS.w12Norm strongW22GraphNorm
  have hbound : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      Real.sqrt (a * a + b * b) ≤ a + b + c := by
    intro a b c ha hb hc
    calc
      Real.sqrt (a * a + b * b) ≤ Real.sqrt ((a + b) * (a + b)) := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_nonneg ha hb]
      _ = a + b := Real.sqrt_mul_self (add_nonneg ha hb)
      _ ≤ a + b + c := by linarith
  exact hbound _ _ _
    (MS.aTerm_nonneg I μ b rho δ _)
    (MS.bTerm_nonneg I μ b rho δ _)
    (hessianHilbertSchmidtTerm_nonneg I μ b rho δ hE cov _)

/-- The carrier-to-`W^(1,2)` map is a contraction for the supplied graph norm. -/
noncomputable def strongW22TToW12TCLM [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22T I μ b rho δ cov hE hcov →L[ℝ] MS.C1dT I μ b rho δ :=
  (strongW22TToW12T I μ b rho δ cov hE hcov).mkContinuous 1
    (fun v ↦ by simpa using norm_strongW22TToW12T_le I μ b rho δ cov hE hcov v)

/-- The completion of the strong supplied-connection three-slot graph seminorm.  This is not
Paper 1's weak atlas-glued `W^(2,2)_δ`, and no Levi--Civita identification is claimed. -/
abbrev StrongW22 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) : Type _ :=
  UniformSpace.Completion (StrongW22T I μ b rho δ cov hE hcov)

/-- With the constructed measure and a continuous strictly positive weight, the canonical map
from the supplied strong carrier into its graph-norm completion is injective.

Thus the completion does not collapse two distinct strong carrier elements in this scope.  This
is still not an identification of a completion element with a weak `W^(2,2)` function. -/
theorem strongW22T_coe_injective_of_riemannianMeasure [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ x, 0 < rho x) :
    Function.Injective (fun v : StrongW22T I μ b rho δ cov hE hcov ↦
      (v : StrongW22 I μ b rho δ cov hE hcov)) := by
  intro u v huv
  change (u : StrongW22 I μ b rho δ cov hE hcov) =
    (v : StrongW22 I μ b rho δ cov hE hcov) at huv
  have hzero_completion :
      ((u - v : StrongW22T I μ b rho δ cov hE hcov) : StrongW22 I μ b rho δ cov hE hcov) = 0 := by
    simpa only [UniformSpace.Completion.coe_sub] using sub_eq_zero.mpr huv
  have hzero_norm : ‖u - v‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, hzero_completion]
    simp
  have hzero_graph : strongW22GraphNorm I μ b rho δ cov hE hcov (u - v) = 0 := by
    simpa only [norm_StrongW22T] using hzero_norm
  exact sub_eq_zero.mp
    ((strongW22GraphNorm_eq_zero_iff_of_riemannianMeasure I μ b rho δ cov hE hcov hrho hrhop
      (u - v)).mp hzero_graph)

/-- The canonical continuous embedding of the supplied strong graph completion into the existing
weighted `W^(1,2)` completion. It does not identify the source completion with a weak second-order
function space. -/
noncomputable def strongW22ToW12 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22 I μ b rho δ cov hE hcov →L[ℝ] MS.W12 I μ b rho δ :=
  (strongW22TToW12TCLM I μ b rho δ cov hE hcov).completion

/-- On the dense strong carrier, the completion embedding is the honest carrier coercion. -/
theorem strongW22ToW12_coe [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22ToW12 I μ b rho δ cov hE hcov (v : StrongW22 I μ b rho δ cov hE hcov) =
      (strongW22TToW12T I μ b rho δ cov hE hcov v : MS.W12 I μ b rho δ) :=
  ContinuousLinearMap.completion_apply_coe (strongW22TToW12TCLM I μ b rho δ cov hE hcov) v

/-- The supplied completion-to-`W^(1,2)` embedding remains contractive. -/
theorem norm_strongW22ToW12_le [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22 I μ b rho δ cov hE hcov) :
    ‖strongW22ToW12 I μ b rho δ cov hE hcov v‖ ≤ ‖v‖ := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (strongW22ToW12 I μ b rho δ cov hE hcov).continuous.norm continuous_norm
  | ih v =>
    simpa only [strongW22ToW12_coe, UniformSpace.Completion.norm_coe] using
      norm_strongW22TToW12T_le I μ b rho δ cov hE hcov v

/-- The first-order projection is the unique continuous linear extension of its strong-core map.
This is only a uniqueness statement for the supplied graph completion; it does not identify that
completion with Paper 1's weak `W^(2,2)` space. -/
theorem strongW22ToW12_eq_of_eq_on_strong_core [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (T : StrongW22 I μ b rho δ cov hE hcov →L[ℝ] MS.W12 I μ b rho δ)
    (hT : ∀ v : StrongW22T I μ b rho δ cov hE hcov,
      T (v : StrongW22 I μ b rho δ cov hE hcov) =
        (strongW22TToW12T I μ b rho δ cov hE hcov v : MS.W12 I μ b rho δ)) :
    T = strongW22ToW12 I μ b rho δ cov hE hcov := by
  apply ContinuousLinearMap.ext
  intro v
  have hEq :
      (T : StrongW22 I μ b rho δ cov hE hcov → MS.W12 I μ b rho δ) =
        (strongW22ToW12 I μ b rho δ cov hE hcov :
          StrongW22 I μ b rho δ cov hE hcov → MS.W12 I μ b rho δ) := by
    apply UniformSpace.Completion.denseRange_coe.equalizer
      T.continuous (strongW22ToW12 I μ b rho δ cov hE hcov).continuous
    funext v
    simp only [Function.comp_apply]
    rw [hT v, strongW22ToW12_coe]
  exact congrFun hEq v

/-- The algebraic supplied trace-Hessian map, read on the graph-norm wrapper. -/
noncomputable def strongW22TToW02 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22T I μ b rho δ cov hE hcov →ₗ[ℝ] W02 I μ b rho (δ + 2) where
  toFun v := strongLaplacianToW02 I μ b rho δ cov hE hcov
    (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)
  map_add' := by
    intro u v
    exact (strongLaplacianToW02 I μ b rho δ cov hE hcov).map_add
      (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from u)
      (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)
  map_smul' := by
    intro c v
    exact (strongLaplacianToW02 I μ b rho δ cov hE hcov).map_smul
      c (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)

/-- The exact graph seminorm bounds the supplied trace-Hessian map by `√2`. -/
theorem norm_strongW22TToW02_le_sqrt_two_mul [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    ‖strongW22TToW02 I μ b rho δ cov hE hcov v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  change ‖strongLaplacianToW02 I μ b rho δ cov hE hcov
    (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)‖ ≤ _
  rw [norm_StrongW22T]
  have htrace := norm_strongLaplacianToW02_le_sqrt_two_mul_hessianHilbertSchmidt
    I μ b rho δ cov hE hcov
    (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)
  have hslot : hessianHilbertSchmidtTerm I μ b rho δ hE cov
      (StrongW22T.fn I μ b rho δ cov hE hcov v) ≤
      strongW22GraphNorm I μ b rho δ cov hE hcov v := by
    unfold strongW22GraphNorm
    nlinarith [MS.aTerm_nonneg I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v),
      MS.bTerm_nonneg I μ b rho δ (StrongW22T.fn I μ b rho δ cov hE hcov v)]
  change _ ≤ Real.sqrt 2 * strongW22GraphNorm I μ b rho δ cov hE hcov v
  rw [show (eLpNorm (hessianHilbertSchmidtNorm I hE cov
    (show ↥(strongHilbertSchmidtDataSubmodule I μ b rho δ cov hE hcov) from v)) 2
      (MS.mu2 I μ b rho δ)).toReal =
      hessianHilbertSchmidtTerm I μ b rho δ hE cov
        (StrongW22T.fn I μ b rho δ cov hE hcov v) by rfl] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left hslot (Real.sqrt_nonneg _))

/-- The supplied trace-Hessian map is continuous for the strong three-slot graph seminorm. -/
noncomputable def strongW22TToW02CLM [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22T I μ b rho δ cov hE hcov →L[ℝ] W02 I μ b rho (δ + 2) :=
  (strongW22TToW02 I μ b rho δ cov hE hcov).mkContinuous (Real.sqrt 2)
    (norm_strongW22TToW02_le_sqrt_two_mul I μ b rho δ cov hE hcov)

/-- The continuous extension of the supplied trace-Hessian map to the strong graph completion.
This is not a statement about Paper 1's weak `W^(2,2)_δ` or its Levi--Civita Laplacian. -/
noncomputable def strongW22LaplacianToW02 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22 I μ b rho δ cov hE hcov →L[ℝ] W02 I μ b rho (δ + 2) :=
  (strongW22TToW02CLM I μ b rho δ cov hE hcov).fromCompletion

/-- On the dense strong carrier, the completed map is the original supplied trace-Hessian map. -/
theorem strongW22LaplacianToW02_coe [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22LaplacianToW02 I μ b rho δ cov hE hcov
      (v : StrongW22 I μ b rho δ cov hE hcov) =
      strongW22TToW02 I μ b rho δ cov hE hcov v :=
  ContinuousLinearMap.fromCompletion_apply_coe
    (strongW22TToW02CLM I μ b rho δ cov hE hcov) v

/-- The completed supplied trace-Hessian map retains the sharp two-dimensional `√2` bound of
the dense strong carrier. This remains only a bound for the supplied-connection graph completion,
not a Levi--Civita or weak-atlas `W^(2,2)` statement. -/
theorem norm_strongW22LaplacianToW02_le_sqrt_two_mul [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22 I μ b rho δ cov hE hcov) :
    ‖strongW22LaplacianToW02 I μ b rho δ cov hE hcov v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (strongW22LaplacianToW02 I μ b rho δ cov hE hcov).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih v =>
    simpa only [strongW22LaplacianToW02_coe, UniformSpace.Completion.norm_coe] using
      norm_strongW22TToW02_le_sqrt_two_mul I μ b rho δ cov hE hcov v

/-- The supplied trace-Laplacian has operator norm at most `√2` on the completed strong graph
completion.  This is the operator-level form of the preceding pointwise-on-elements estimate;
the domain is still the supplied-connection completion, not Paper 1's weak `W^(2,2)_δ`. -/
theorem opNorm_strongW22LaplacianToW02_le_sqrt_two [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    ‖strongW22LaplacianToW02 I μ b rho δ cov hE hcov‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v ↦ ?_)
  exact norm_strongW22LaplacianToW02_le_sqrt_two_mul I μ b rho δ cov hE hcov v

/-- The completed trace-Laplacian is the unique continuous linear extension of its strong-core
map.  This is a genuine completion statement: the dense source is the supplied strong graph
carrier, while no identification with Paper 1's weak `W^(2,2)` space or Levi--Civita operator is
asserted. -/
theorem strongW22LaplacianToW02_eq_of_eq_on_strong_core [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (T : StrongW22 I μ b rho δ cov hE hcov →L[ℝ] W02 I μ b rho (δ + 2))
    (hT : ∀ v : StrongW22T I μ b rho δ cov hE hcov,
      T (v : StrongW22 I μ b rho δ cov hE hcov) =
        strongW22TToW02 I μ b rho δ cov hE hcov v) :
    T = strongW22LaplacianToW02 I μ b rho δ cov hE hcov := by
  apply ContinuousLinearMap.ext
  intro v
  have hEq :
      (T : StrongW22 I μ b rho δ cov hE hcov → W02 I μ b rho (δ + 2)) =
        (strongW22LaplacianToW02 I μ b rho δ cov hE hcov :
          StrongW22 I μ b rho δ cov hE hcov → W02 I μ b rho (δ + 2)) := by
    apply UniformSpace.Completion.denseRange_coe.equalizer
      T.continuous (strongW22LaplacianToW02 I μ b rho δ cov hE hcov).continuous
    funext v
    simp only [Function.comp_apply]
    rw [hT v, strongW22LaplacianToW02_coe]
  exact congrFun hEq v

/- The two continuous outputs of the supplied graph completion can be kept together as one
   canonical graph-data map.  The target is deliberately a product of the existing `W12` and
   shifted `W02` carriers; this is not a definition of the paper's weak `W^(2,2)` space. -/
noncomputable def strongW22ToW12AndW02 [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    StrongW22 I μ b rho δ cov hE hcov →L[ℝ]
      (MS.W12 I μ b rho δ × W02 I μ b rho (δ + 2)) :=
  (strongW22ToW12 I μ b rho δ cov hE hcov).prod
    (strongW22LaplacianToW02 I μ b rho δ cov hE hcov)

/-- The joint graph-data map has the supplied graph norm bound `√2`.  Its first component is
bounded by the graph norm and its second component by the dimension-two trace estimate. -/
theorem norm_strongW22ToW12AndW02_le_sqrt_two_mul [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22 I μ b rho δ cov hE hcov) :
    ‖strongW22ToW12AndW02 I μ b rho δ cov hE hcov v‖ ≤
      Real.sqrt 2 * ‖v‖ := by
  rw [strongW22ToW12AndW02, ContinuousLinearMap.prod_apply, Prod.norm_def]
  refine max_le ?_ (norm_strongW22LaplacianToW02_le_sqrt_two_mul
    I μ b rho δ cov hE hcov v)
  calc
    ‖strongW22ToW12 I μ b rho δ cov hE hcov v‖ ≤ ‖v‖ :=
      norm_strongW22ToW12_le I μ b rho δ cov hE hcov v
    _ ≤ Real.sqrt 2 * ‖v‖ := by
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
          Real.sqrt_nonneg (2 : ℝ)]
      nlinarith [norm_nonneg v]

/- On the dense strong carrier, the joint map exposes exactly the previously constructed W12
   projection and supplied trace-Laplacian, so neither component is hidden in the packaging. -/
theorem strongW22ToW12AndW02_coe [IsManifold I 2 M]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (v : StrongW22T I μ b rho δ cov hE hcov) :
    strongW22ToW12AndW02 I μ b rho δ cov hE hcov
        (v : StrongW22 I μ b rho δ cov hE hcov) =
      ((strongW22TToW12T I μ b rho δ cov hE hcov v : MS.W12 I μ b rho δ),
        strongW22TToW02 I μ b rho δ cov hE hcov v) := by
  rw [strongW22ToW12AndW02, ContinuousLinearMap.prod_apply,
    strongW22ToW12_coe, strongW22LaplacianToW02_coe]

end SteklovLean.SecondOrderPre

section AxiomCheck

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.instAddCommGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.instAddCommGroup

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.instModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.instModule

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.fn

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.data

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.fn_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.fn_zero

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.fn_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.fn_add

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.fn_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.fn_neg

/-- info: 'SteklovLean.SecondOrderPre.StrongW22T.fn_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22T.fn_smul

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_zero

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_add_le

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_smul

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_isOpenPosMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_isOpenPosMeasure

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_boundaryless_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_boundaryless_riemannianMeasure

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphNorm_eq_zero_iff_of_riemannianMeasure

/-- info: 'SteklovLean.SecondOrderPre.strongW22T_coe_injective_of_riemannianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22T_coe_injective_of_riemannianMeasure

/-- info: 'SteklovLean.SecondOrderPre.strongW22GraphSeminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22GraphSeminorm

/-- info: 'SteklovLean.SecondOrderPre.instSeminormedStrongW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.instSeminormedStrongW22T

/-- info: 'SteklovLean.SecondOrderPre.norm_StrongW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_StrongW22T

/-- info: 'SteklovLean.SecondOrderPre.strongW22TToW12T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22TToW12T

/-- info: 'SteklovLean.SecondOrderPre.norm_strongW22TToW12T_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongW22TToW12T_le

/-- info: 'SteklovLean.SecondOrderPre.strongW22TToW12TCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22TToW12TCLM

/-- info: 'SteklovLean.SecondOrderPre.instNormedSpaceStrongW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.instNormedSpaceStrongW22T

/-- info: 'SteklovLean.SecondOrderPre.StrongW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.StrongW22

/-- info: 'SteklovLean.SecondOrderPre.strongW22ToW12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22ToW12

/-- info: 'SteklovLean.SecondOrderPre.strongW22ToW12_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22ToW12_coe

/-- info: 'SteklovLean.SecondOrderPre.norm_strongW22ToW12_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongW22ToW12_le

/-- info: 'SteklovLean.SecondOrderPre.strongW22ToW12_eq_of_eq_on_strong_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22ToW12_eq_of_eq_on_strong_core

/-- info: 'SteklovLean.SecondOrderPre.strongW22TToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22TToW02

/-- info: 'SteklovLean.SecondOrderPre.norm_strongW22TToW02_le_sqrt_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongW22TToW02_le_sqrt_two_mul

/-- info: 'SteklovLean.SecondOrderPre.strongW22TToW02CLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22TToW02CLM

/-- info: 'SteklovLean.SecondOrderPre.strongW22LaplacianToW02' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22LaplacianToW02

/-- info: 'SteklovLean.SecondOrderPre.norm_strongW22LaplacianToW02_le_sqrt_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongW22LaplacianToW02_le_sqrt_two_mul

/-- info: 'SteklovLean.SecondOrderPre.opNorm_strongW22LaplacianToW02_le_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.opNorm_strongW22LaplacianToW02_le_sqrt_two

/-- info: 'SteklovLean.SecondOrderPre.strongW22LaplacianToW02_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22LaplacianToW02_coe

/-- info: 'SteklovLean.SecondOrderPre.strongW22LaplacianToW02_eq_of_eq_on_strong_core'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22LaplacianToW02_eq_of_eq_on_strong_core

/-- info: 'SteklovLean.SecondOrderPre.strongW22ToW12AndW02' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22ToW12AndW02

/-- info: 'SteklovLean.SecondOrderPre.norm_strongW22ToW12AndW02_le_sqrt_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.norm_strongW22ToW12AndW02_le_sqrt_two_mul

/-- info: 'SteklovLean.SecondOrderPre.strongW22ToW12AndW02_coe' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SecondOrderPre.strongW22ToW12AndW02_coe

end AxiomCheck
