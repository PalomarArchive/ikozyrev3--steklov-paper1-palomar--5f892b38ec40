module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Paper1Input
public import SteklovLean.RegularEndCoordinateGlobalAssembly
public import SteklovLean.ChartLocalH2

@[expose] public section

/-!
# The strong coordinate package as exact Paper 1 carrier fields

This module gives the canonical, non-circular adapter from
`RegularEndCoordinateGlobalAssembly.CoordinateKernelPackage` to the exact types of the
`W2`, `W0`, `lap`, and `xco` portion of `Paper1AnalyticInput`.

The concrete carriers are the repository's supplied-connection strong graph completion
`StrongW22` and the shifted weighted `W02`; the operator is the completed strong trace-Laplacian.
No carrier equivalence, operator equality, or coordinate kernel element is an input.

The full `Paper1AnalyticInput` has thirty-four further fields, so this file deliberately exposes a
minimal projection-compatible record instead of filling unrelated analytic and boundary data.
In particular, this is not an identification of the strong completion with the paper's weak,
atlas-glued `W^(2,2)_delta` carrier.
-/

open Bundle MeasureTheory Set
open scoped ENNReal Manifold Topology ContDiff

noncomputable section

namespace SteklovLean.Paper1CoordinateCarrierAdapter

open SteklovLean.Paper1Input
open SteklovLean.SecondOrderPre
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates
open SteklovLean.RegularEndCoordinateGlobalAssembly

/-- The exact dependent type of the `lap` and `xco` fields of `Paper1AnalyticInput`, isolated
from the unrelated remaining fields.  The type parameters are precisely the Paper 1 carriers
`W2` and `W0`. -/
structure Paper1CoordinateCarrierFields
    (W2 W0 : Type*) [NormedAddCommGroup W2] [NormedSpace ℝ W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] where
  lap : W2 →L[ℝ] W0
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))

section FullInputProjection

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]

/-- Forgetting all unrelated fields of a full Paper 1 package gives the minimal coordinate
carrier record literally, without a transport or an equality premise. -/
def paper1AnalyticInputCoordinateCarrierFields
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    Paper1CoordinateCarrierFields W2 W0 where
  lap := P.lap
  xco := P.xco

@[simp] theorem paper1AnalyticInputCoordinateCarrierFields_lap
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) :
    (paper1AnalyticInputCoordinateCarrierFields P).lap = P.lap := rfl

@[simp] theorem paper1AnalyticInputCoordinateCarrierFields_xco
    (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata) (i : Fin 3) :
    (paper1AnalyticInputCoordinateCarrierFields P).xco i = P.xco i := rfl

end FullInputProjection

section StrongAdapter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- The canonical Paper 1 domain carrier supplied by the current strong graph construction. -/
abbrev StrongPaperW2
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :=
  StrongW22 I μ b rho δ cov hE hcov

/-- The canonical shifted target carrier supplied by the current weighted `L2` construction. -/
abbrev StrongPaperW0 (rho : M → ℝ) (δ : ℝ) :=
  W02 I μ b rho (δ + 2)

/-- The exact canonical instantiation of the four Paper 1 coordinate-carrier fields from a
`CoordinateKernelPackage`.  The operator and coordinate map are definitionally those of the
strong package. -/
noncomputable def coordinateKernelPackageToPaper1CoordinateCarrierFields
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F) :
    Paper1CoordinateCarrierFields
      (StrongPaperW2 (I := I) (μ := μ) (b := b) rho δ cov hE hcov)
      (StrongPaperW0 (I := I) (μ := μ) (b := b) rho δ) where
  lap := strongW22LaplacianToW02 I μ b rho δ cov hE hcov
  xco := P.xco

@[simp] theorem coordinateKernelPackageToPaper1CoordinateCarrierFields_lap
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F) :
    (coordinateKernelPackageToPaper1CoordinateCarrierFields I μ b cov hE hcov F P).lap =
      strongW22LaplacianToW02 I μ b rho δ cov hE hcov := rfl

@[simp] theorem coordinateKernelPackageToPaper1CoordinateCarrierFields_xco
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (i : Fin 3) :
    (coordinateKernelPackageToPaper1CoordinateCarrierFields I μ b cov hE hcov F P).xco i =
      P.xco i := rfl

/-- The adapted Paper 1 coordinate has exactly the dense strong representative constructed by
the global assembly. -/
theorem coordinateKernelPackageToPaper1CoordinateCarrierFields_xco_coe
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (i : Fin 3) :
    ((coordinateKernelPackageToPaper1CoordinateCarrierFields I μ b cov hE hcov F P).xco i :
      StrongPaperW2 (I := I) (μ := μ) (b := b) rho δ cov hE hcov) =
        (P.xcoT i : StrongW22 I μ b rho δ cov hE hcov) :=
  P.xco_coe i

/-- The representative behind the adapted Paper 1 coordinate is the actual ambient coordinate
restriction, not an arbitrary element of the completed kernel. -/
theorem coordinateKernelPackageToPaper1CoordinateCarrierFields_fn
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (i : Fin 3) :
    StrongW22T.fn I μ b rho δ cov hE hcov (P.xcoT i) = F.immersionCoordinate i :=
  P.fn_xcoT i

end StrongAdapter

/-! ## Honest strong-to-weak semantics on the smooth carrier

`HasWeightedAtlasLocalH2` is currently a local weak-derivative predicate (and hence a submodule
of functions), not a normed complete space.  Thus no continuous map out of the completed
`StrongW22`, and a fortiori no continuous-linear equivalence, can yet be stated without inventing
the missing weak global norm and completion.  The strongest canonical direction already supported
by the repository is the following algebraic map on the smooth strong pre-carrier.  It is exactly
the direction needed by the three coordinate representatives.
-/

section SmoothStrongToWeak

open SteklovLean.ChartLocalH2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The part of the genuine strong pre-carrier whose underlying scalar function is globally
`C²`.  This is a submodule of the dense strong carrier, not of its completion. -/
def smoothStrongW22TSubmodule
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Submodule ℝ (StrongW22T I μ b rho δ cov hE hcov) where
  carrier := {v | ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov v)}
  zero_mem' := by
    change ContMDiff I 𝓘(ℝ, ℝ) 2
      (StrongW22T.fn I μ b rho δ cov hE hcov (0 : StrongW22T I μ b rho δ cov hE hcov))
    rw [StrongW22T.fn_zero]
    exact contMDiff_zero
  add_mem' := by
    intro u v hu hv
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov (u + v))
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov u) at hu
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov v) at hv
    rw [StrongW22T.fn_add]
    exact hu.add hv
  smul_mem' := by
    intro c v hv
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov (c • v))
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov v) at hv
    rw [StrongW22T.fn_smul]
    have hc : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun _ : M ↦ c) := contMDiff_const
    have h := hc.smul (I := 𝓘(ℝ, ℝ)) hv
    exact h

/-- Every smooth strong representative has the manuscript's already formalized atlas-local weak
`H²` semantics.  The codomain has no norm, so this is honestly an algebraic linear map rather
than a falsely advertised continuous map. -/
noncomputable def smoothStrongW22TToWeightedAtlasLocalH2
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov) →ₗ[ℝ]
      ↥(weightedAtlasLocalH2Submodule I μ b rho δ) where
  toFun v := ⟨StrongW22T.fn I μ b rho δ cov hE hcov (v :
      StrongW22T I μ b rho δ cov hE hcov),
    hasWeightedAtlasLocalH2_of_contMDiff I μ b rho δ v.property hrho hrhop⟩
  map_add' := by
    intro u v
    apply Subtype.ext
    exact StrongW22T.fn_add I μ b rho δ cov hE hcov (u :
      StrongW22T I μ b rho δ cov hE hcov) (v :
        StrongW22T I μ b rho δ cov hE hcov)
  map_smul' := by
    intro c v
    apply Subtype.ext
    exact StrongW22T.fn_smul I μ b rho δ cov hE hcov c (v :
      StrongW22T I μ b rho δ cov hE hcov)

@[simp] theorem smoothStrongW22TToWeightedAtlasLocalH2_coe
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (v : ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov)) :
    ((smoothStrongW22TToWeightedAtlasLocalH2 I μ b rho δ cov hE hcov hrho hrhop v :
      ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ) =
        StrongW22T.fn I μ b rho δ cov hE hcov
          (v : StrongW22T I μ b rho δ cov hE hcov) := rfl

/-- A coordinate representative in `CoordinateKernelPackage` belongs to the smooth strong core;
the regularity is derived from the actual immersion coordinate and the package's exact function
identity. -/
def coordinateSmoothStrongW22T
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (i : Fin 3) : ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov) :=
  ⟨P.xcoT i, by
    change ContMDiff I 𝓘(ℝ, ℝ) 2 (StrongW22T.fn I μ b rho δ cov hE hcov (P.xcoT i))
    rw [P.fn_xcoT i]
    exact F.immersionCoordinate_contMDiff_two i⟩

/-- The weak atlas-local reading of a package coordinate, obtained canonically from its strong
representative rather than postulated independently. -/
noncomputable def coordinateWeightedAtlasLocalH2
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (i : Fin 3) :
    ↥(weightedAtlasLocalH2Submodule I μ b rho δ) :=
  smoothStrongW22TToWeightedAtlasLocalH2 I μ b rho δ cov hE hcov hrho hrhop
    (coordinateSmoothStrongW22T I μ b cov hE hcov F P i)

/-- The weak and strong readings have exactly the actual ambient coordinate as their common
function representative. -/
theorem coordinateWeightedAtlasLocalH2_coe
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (i : Fin 3) :
    ((coordinateWeightedAtlasLocalH2 I μ b cov hE hcov F P hrho hrhop i :
      ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ) =
        F.immersionCoordinate i := by
  exact P.fn_xcoT i

/-- Exact first representative compatibility: the metric gradients of the weak reading and of
the actual coordinate coincide pointwise. -/
theorem coordinateWeightedAtlasLocalH2_grad_eq
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (i : Fin 3) :
    ContGrad.grad I
      ((coordinateWeightedAtlasLocalH2 I μ b cov hE hcov F P hrho hrhop i :
        ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ) =
      ContGrad.grad I (F.immersionCoordinate i) := by
  rw [coordinateWeightedAtlasLocalH2_coe I μ b cov hE hcov F P hrho hrhop i]

/-- Exact second representative compatibility for the supplied covariant Hessian. -/
theorem coordinateWeightedAtlasLocalH2_hessian_eq
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) (i : Fin 3) :
    CovariantHessian.hessian I cov
      ((coordinateWeightedAtlasLocalH2 I μ b cov hE hcov F P hrho hrhop i :
        ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ) =
      CovariantHessian.hessian I cov (F.immersionCoordinate i) := by
  rw [coordinateWeightedAtlasLocalH2_coe I μ b cov hE hcov F P hrho hrhop i]

omit [T2Space M] in
/-- Exact operator compatibility available before a weak completion exists: the adapted
completed strong Laplacian annihilates precisely the coordinate kernel element carried by `P`. -/
theorem coordinateCarrierFields_lap_xco_eq_zero
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    (P : CoordinateKernelPackage I μ b (rho := rho) (δ := δ) cov hE hcov F)
    (i : Fin 3) :
    let fields := coordinateKernelPackageToPaper1CoordinateCarrierFields I μ b cov hE hcov F P
    fields.lap (fields.xco i : StrongPaperW2 (I := I) (μ := μ) (b := b)
      rho δ cov hE hcov) = 0 := by
  dsimp only
  exact (P.xco i).property

end SmoothStrongToWeak

end SteklovLean.Paper1CoordinateCarrierAdapter

section AxiomCheck

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.paper1AnalyticInputCoordinateCarrierFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.paper1AnalyticInputCoordinateCarrierFields

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields_xco_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields_xco_coe

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateKernelPackageToPaper1CoordinateCarrierFields_fn

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.smoothStrongW22TToWeightedAtlasLocalH2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.smoothStrongW22TToWeightedAtlasLocalH2

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_coe

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_grad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_grad_eq

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_hessian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateWeightedAtlasLocalH2_hessian_eq

/-- info: 'SteklovLean.Paper1CoordinateCarrierAdapter.coordinateCarrierFields_lap_xco_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.Paper1CoordinateCarrierAdapter.coordinateCarrierFields_lap_xco_eq_zero

end AxiomCheck
