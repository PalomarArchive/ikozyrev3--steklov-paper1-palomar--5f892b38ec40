module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-!
# L² pullback by an almost-everywhere measurable measure-preserving map

A measurable modification constructs the installed L² isometry. Its real
reading is proved for the original map and arbitrary a.e. representatives.
Actual a.e. inverse maps give inverse isometries and an L² equivalence.
-/

noncomputable section

open MeasureTheory Function Filter
open scoped ENNReal

namespace SteklovLean.AEL2Pullback

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {f : A → B}

private theorem modification_preserving (hf : AEMeasurable f μ) (hmap : μ.map f = ν) :
    MeasurePreserving (hf.mk f) μ ν :=
  ⟨hf.measurable_mk, (Measure.map_congr hf.ae_eq_mk.symm).trans hmap⟩

/-- A.e. measurable exact transport of measures gives a real L² isometry. -/
def pullback (hf : AEMeasurable f μ) (hmap : μ.map f = ν) :
    Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (hf.mk f) (by exact modification_preserving hf hmap)

/-- The isometry reads the original map, rather than its measurable modification. -/
theorem pullback_coe_ae (hf : AEMeasurable f μ) (hmap : μ.map f = ν) (v : Lp ℝ 2 ν) :
    (pullback hf hmap v : A → ℝ) =ᵐ[μ] (v : B → ℝ) ∘ f := by
  change (Lp.compMeasurePreserving (hf.mk f) (modification_preserving hf hmap) v : A → ℝ)
    =ᵐ[μ] (v : B → ℝ) ∘ f
  filter_upwards [Lp.coeFn_compMeasurePreserving v (modification_preserving hf hmap), hf.ae_eq_mk]
    with a ha he
  simpa only [comp_apply, ← he] using ha

/-- Every representative of the source class has the same transported reading. -/
theorem pullback_rep (hf : AEMeasurable f μ) (hmap : μ.map f = ν) (v : Lp ℝ 2 ν)
    {q : B → ℝ} (hv : (v : B → ℝ) =ᵐ[ν] q) :
    (pullback hf hmap v : A → ℝ) =ᵐ[μ] q ∘ f := by
  have ht : Tendsto f (ae μ) (ae ν) := by
    rw [← hmap]
    exact Measure.tendsto_ae_map hf
  exact (pullback_coe_ae hf hmap v).trans (hv.comp_tendsto ht)

/-- A.e. inverse measure transports undo the actual L² pullback. -/
theorem inverse_apply (hf : AEMeasurable f μ) (hmap : μ.map f = ν)
    {g : B → A} (hg : AEMeasurable g ν) (hmapg : ν.map g = μ)
    (hfg : f ∘ g =ᵐ[ν] id) (v : Lp ℝ 2 ν) :
    pullback hg hmapg (pullback hf hmap v) = v := by
  apply Lp.ext
  have hread := pullback_rep hg hmapg (pullback hf hmap v) (pullback_coe_ae hf hmap v)
  filter_upwards [hread, hfg] with b hb he
  exact hb.trans (congrArg (fun a : B ↦ (v : B → ℝ) a) he)

/-- True a.e. inverse coordinate maps identify both L² spaces isometrically. -/
def equiv (hf : AEMeasurable f μ) (hmap : μ.map f = ν)
    {g : B → A} (hg : AEMeasurable g ν) (hmapg : ν.map g = μ)
    (hfg : f ∘ g =ᵐ[ν] id) (hgf : g ∘ f =ᵐ[μ] id) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := pullback hf hmap
  map_add' := (pullback hf hmap).map_add
  map_smul' := (pullback hf hmap).map_smul
  norm_map' := (pullback hf hmap).norm_map
  invFun := pullback hg hmapg
  left_inv := inverse_apply hf hmap hg hmapg hfg
  right_inv := inverse_apply hg hmapg hf hmap hgf

/-- The constructed equivalence retains the literal original-map reading. -/
theorem equiv_coe_ae (hf : AEMeasurable f μ) (hmap : μ.map f = ν)
    {g : B → A} (hg : AEMeasurable g ν) (hmapg : ν.map g = μ)
    (hfg : f ∘ g =ᵐ[ν] id) (hgf : g ∘ f =ᵐ[μ] id) (v : Lp ℝ 2 ν) :
    (equiv hf hmap hg hmapg hfg hgf v : A → ℝ) =ᵐ[μ] (v : B → ℝ) ∘ f :=
  pullback_coe_ae hf hmap v

end SteklovLean.AEL2Pullback

section AxiomCheck

/-- info: 'SteklovLean.AEL2Pullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.pullback

/-- info: 'SteklovLean.AEL2Pullback.pullback_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.pullback_coe_ae

/-- info: 'SteklovLean.AEL2Pullback.pullback_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.pullback_rep

/-- info: 'SteklovLean.AEL2Pullback.inverse_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.inverse_apply

/-- info: 'SteklovLean.AEL2Pullback.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.equiv

/-- info: 'SteklovLean.AEL2Pullback.equiv_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AEL2Pullback.equiv_coe_ae

end AxiomCheck
