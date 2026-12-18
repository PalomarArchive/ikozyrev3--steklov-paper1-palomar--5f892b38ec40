module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.Paper1CoordinateCarrierAdapter

@[expose] public section

/-!
# A finite global atlas-compatible weighted second-order core

`ChartLocalH2.weightedAtlasLocalH2Submodule` records genuine compact-local weak second
derivatives, but its representatives are existential and may depend on both the chart and the
compact test set. Consequently that whole submodule does not yet carry canonical global
gradient or Hessian fields, and putting an invariant three-slot norm on all of it would be
ill-defined.

This file makes the strongest honest global finite-norm object currently supported by the
repository. It intersects the atlas-local weak carrier with the existing invariant finite
value/gradient/Hilbert--Schmidt-Hessian data. The norm is pulled back from the exact strong
three-slot graph norm, so it is independent of any chart enumeration. The resulting completion
is Hausdorff by construction. On the globally smooth strong core the canonical inclusion is an
exact isometry.

This is deliberately called a **core**, not Paper 1's completed weak `W^(2,2)_δ`: proving that
every finite atlas-weak class has canonical global bundle representatives, and proving
Meyers--Serrin density/surjectivity, remain separate theorems.
-/

open MeasureTheory Bundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace SteklovLean.GlobalWeakW22Core

open SteklovLean.ChartLocalH2
open SteklovLean.SecondOrderPre
open SteklovLean.Paper1CoordinateCarrierAdapter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The honest finite global core inside the already formalized atlas-local weak carrier.

Membership has two logically independent parts: compact-local weak `H²` semantics from
`weightedAtlasLocalH2Submodule`, and canonical invariant globally finite slots from
`StrongHilbertSchmidtData`. The second part is intentionally visible rather than being
mislabelled as a consequence of the first. -/
def globalFiniteAtlasW22Submodule
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Submodule ℝ ↥(weightedAtlasLocalH2Submodule I μ b rho δ) where
  carrier := {u | StrongHilbertSchmidtData I μ b rho δ cov (u : M → ℝ)}
  zero_mem' := by
    change StrongHilbertSchmidtData I μ b rho δ cov (0 : M → ℝ)
    exact StrongHilbertSchmidtData.zero I μ b rho δ cov hE
  add_mem' := by
    intro u v hu hv
    change StrongHilbertSchmidtData I μ b rho δ cov ((u + v :
      ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ)
    exact StrongHilbertSchmidtData.add I μ b rho δ cov hE hcov hu hv
  smul_mem' := by
    intro c u hu
    change StrongHilbertSchmidtData I μ b rho δ cov ((c • u :
      ↥(weightedAtlasLocalH2Submodule I μ b rho δ)) : M → ℝ)
    exact StrongHilbertSchmidtData.smul I μ b rho δ cov hE hcov c hu

/-- A wrapper prevents inheritance of the ambient function-space topology before the invariant
graph seminorm is installed. -/
def GlobalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :=
  ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov)

namespace GlobalFiniteAtlasW22T

instance instAddCommGroup
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    AddCommGroup (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :=
  inferInstanceAs (AddCommGroup ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov))

instance instModule
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Module ℝ (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :=
  inferInstanceAs (Module ℝ ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov))

def weak
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    ↥(weightedAtlasLocalH2Submodule I μ b rho δ) :=
  (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from u)

def fn
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) : M → ℝ :=
  (weak I μ b rho δ cov hE hcov u : M → ℝ)

omit [T2Space M] in theorem data
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    StrongHilbertSchmidtData I μ b rho δ cov (fn I μ b rho δ cov hE hcov u) :=
  (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from u).property

end GlobalFiniteAtlasW22T

/-- Forget only the atlas-local proof, retaining the same scalar and the exact invariant finite
slots. This map is injective because both carriers retain the literal scalar function. -/
def globalFiniteAtlasW22TToStrongW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov →ₗ[ℝ]
      StrongW22T I μ b rho δ cov hE hcov where
  toFun u := ⟨GlobalFiniteAtlasW22T.fn I μ b rho δ cov hE hcov u,
    GlobalFiniteAtlasW22T.data I μ b rho δ cov hE hcov u⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space M] in
@[simp] theorem globalFiniteAtlasW22TToStrongW22T_fn
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    StrongW22T.fn I μ b rho δ cov hE hcov
      (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov u) =
        GlobalFiniteAtlasW22T.fn I μ b rho δ cov hE hcov u := rfl

omit [T2Space M] in theorem globalFiniteAtlasW22TToStrongW22T_injective
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    Function.Injective (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov) := by
  intro u v huv
  change (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from u) =
    (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from v)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (StrongW22T.fn I μ b rho δ cov hE hcov) huv

/-- The global core receives exactly the invariant three-slot strong graph seminorm. -/
instance instSeminormedAddCommGroupGlobalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    SeminormedAddCommGroup (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :=
  SeminormedAddCommGroup.induced
    (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov)
    (StrongW22T I μ b rho δ cov hE hcov)
    (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov)

instance instNormedSpaceGlobalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :
    NormedSpace ℝ (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :=
  NormedSpace.induced ℝ
    (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov)
    (StrongW22T I μ b rho δ cov hE hcov)
    (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov)

omit [T2Space M] in
@[simp] theorem norm_globalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    ‖u‖ = ‖globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov u‖ := rfl

omit [T2Space M] in
/-- Exact chart-independent norm formula: the value, metric-gradient, and invariant
Hilbert--Schmidt-Hessian weighted `L²` slots, with no chart enumeration. -/
theorem norm_globalFiniteAtlasW22T_eq_three_slots
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    ‖u‖ =
      MS.aTerm I μ b rho δ (GlobalFiniteAtlasW22T.fn I μ b rho δ cov hE hcov u) +
      MS.bTerm I μ b rho δ (GlobalFiniteAtlasW22T.fn I μ b rho δ cov hE hcov u) +
      hessianHilbertSchmidtTerm I μ b rho δ hE cov
        (GlobalFiniteAtlasW22T.fn I μ b rho δ cov hE hcov u) := by
  rw [norm_globalFiniteAtlasW22T, norm_StrongW22T]
  rfl

omit [T2Space M] in
/-- For the constructed Riemannian measure and a positive continuous weight, the pulled-back
seminorm separates the finite atlas-compatible core. -/
theorem norm_globalFiniteAtlasW22T_eq_zero_iff
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (u : GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov) :
    ‖u‖ = 0 ↔ u = 0 := by
  rw [norm_globalFiniteAtlasW22T]
  constructor
  · intro hzero
    apply globalFiniteAtlasW22TToStrongW22T_injective I μ b rho δ cov hE hcov
    have hgraph : strongW22GraphNorm I μ b rho δ cov hE hcov
        (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov u) = 0 := by
      simpa only [norm_StrongW22T] using hzero
    have hz := (strongW22GraphNorm_eq_zero_iff_of_riemannianMeasure
      I μ b rho δ cov hE hcov hrho hrhop
      (globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov u)).mp hgraph
    simpa using hz
  · rintro rfl
    simp

/-- The separated completion of the finite global atlas-compatible core. Completion performs
the zero-seminorm quotient, so this target is an honest normed additive group even before the
preceding geometric full-support theorem is instantiated by a caller. -/
abbrev GlobalWeakW22
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0) :=
  UniformSpace.Completion (GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov)

/-- The canonical inclusion from the globally smooth strong carrier into the finite
atlas-compatible core. Atlas-local weak membership is proved from smoothness; the invariant
finite slots are the original strong data. -/
noncomputable def smoothStrongW22TToGlobalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov) →ₗ[ℝ]
      GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov where
  toFun v := (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from
    ⟨smoothStrongW22TToWeightedAtlasLocalH2 I μ b rho δ cov hE hcov hrho hrhop v,
      StrongW22T.data I μ b rho δ cov hE hcov
        (v : StrongW22T I μ b rho δ cov hE hcov)⟩)
  map_add' := by
    intro u v
    change (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from _) = _
    apply Subtype.ext
    exact map_add (smoothStrongW22TToWeightedAtlasLocalH2 I μ b rho δ cov hE hcov
      hrho hrhop) u v
  map_smul' := by
    intro c v
    change (show ↥(globalFiniteAtlasW22Submodule I μ b rho δ cov hE hcov) from _) = _
    apply Subtype.ext
    exact map_smul (smoothStrongW22TToWeightedAtlasLocalH2 I μ b rho δ cov hE hcov
      hrho hrhop) c v

@[simp] theorem globalFiniteAtlasW22TToStrongW22T_smoothStrong
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (v : ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov)) :
    globalFiniteAtlasW22TToStrongW22T I μ b rho δ cov hE hcov
      (smoothStrongW22TToGlobalFiniteAtlasW22T I μ b rho δ cov hE hcov hrho hrhop v) =
        (v : StrongW22T I μ b rho δ cov hE hcov) := by
  rfl

/-- The strong-to-global-finite inclusion is an exact isometry for the invariant three-slot
graph norm. -/
theorem norm_smoothStrongW22TToGlobalFiniteAtlasW22T
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (v : ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov)) :
    ‖smoothStrongW22TToGlobalFiniteAtlasW22T I μ b rho δ cov hE hcov hrho hrhop v‖ =
      ‖v‖ := by
  rw [norm_globalFiniteAtlasW22T,
    globalFiniteAtlasW22TToStrongW22T_smoothStrong I μ b rho δ cov hE hcov hrho hrhop]
  rfl

/-- Continuous form of the exact isometric inclusion. -/
noncomputable def smoothStrongW22TToGlobalFiniteAtlasW22TCLM
    (rho : M → ℝ) (δ : ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    ↥(smoothStrongW22TSubmodule I μ b rho δ cov hE hcov) →L[ℝ]
      GlobalFiniteAtlasW22T I μ b rho δ cov hE hcov :=
  (smoothStrongW22TToGlobalFiniteAtlasW22T I μ b rho δ cov hE hcov hrho hrhop).mkContinuous
    1 (fun v ↦ by
      rw [norm_smoothStrongW22TToGlobalFiniteAtlasW22T I μ b rho δ cov hE hcov
        hrho hrhop v, one_mul])

end SteklovLean.GlobalWeakW22Core

section AxiomCheck

/-- info: 'SteklovLean.GlobalWeakW22Core.globalFiniteAtlasW22TToStrongW22T_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalWeakW22Core.globalFiniteAtlasW22TToStrongW22T_injective

/-- info: 'SteklovLean.GlobalWeakW22Core.norm_globalFiniteAtlasW22T_eq_three_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalWeakW22Core.norm_globalFiniteAtlasW22T_eq_three_slots

/-- info: 'SteklovLean.GlobalWeakW22Core.norm_globalFiniteAtlasW22T_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalWeakW22Core.norm_globalFiniteAtlasW22T_eq_zero_iff

/-- info: 'SteklovLean.GlobalWeakW22Core.smoothStrongW22TToGlobalFiniteAtlasW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalWeakW22Core.smoothStrongW22TToGlobalFiniteAtlasW22T

/-- info: 'SteklovLean.GlobalWeakW22Core.norm_smoothStrongW22TToGlobalFiniteAtlasW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.GlobalWeakW22Core.norm_smoothStrongW22TToGlobalFiniteAtlasW22T

end AxiomCheck
