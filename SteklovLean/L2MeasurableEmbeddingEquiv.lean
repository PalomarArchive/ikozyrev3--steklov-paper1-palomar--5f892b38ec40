module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

@[expose] public section

/-! # L2 identification along a measure-preserving measurable embedding

When the target measure is the pushforward, values off the embedding's image
carry no L2 information. Thus pullback is onto, even if the point map is not.
This applies in particular to filling finitely many interior punctures while
preserving the physical boundary measure.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Function
namespace SteklovLean.L2MeasurableEmbeddingEquiv
variable {α β E 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedField 𝕜] [NormedSpace 𝕜 E]
  {μ : Measure α} {ν : Measure β} {f : α → β}

/-- Extending a representative off the image proves onto pullback. No
surjectivity of the underlying point map, or measure on missing points,
is assumed beyond the exact pushforward identity. -/
theorem pullback_surjective (hf : MeasurableEmbedding f) (hmp : MeasurePreserving f μ ν) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ 𝕜 f hmp : Lp E 2 ν →ₗᵢ[𝕜] Lp E 2 μ) := by
  intro u
  let F : β → E := Function.extend f (u : α → E) (fun _ ↦ 0)
  have hFcomp : F ∘ f = (u : α → E) := by
    funext x
    exact hf.injective.extend_apply (u : α → E) (fun _ ↦ 0) x
  have hF : MemLp F 2 ν := by
    rw [← hmp.map_eq]
    apply hf.memLp_map_measure_iff.mpr
    rw [hFcomp]
    exact Lp.memLp u
  refine ⟨hF.toLp F, ?_⟩
  change Lp.compMeasurePreserving f hmp (hF.toLp F) = u
  rw [Lp.toLp_compMeasurePreserving]
  apply Lp.ext
  exact ((hF.comp_measurePreserving hmp).coeFn_toLp).trans
    (Filter.Eventually.of_forall (congrFun hFcomp))

/-- The isometric L2 identification works over both real and complex scalars. -/
def equiv (hf : MeasurableEmbedding f) (hmp : MeasurePreserving f μ ν) :
    Lp E 2 ν ≃ₗᵢ[𝕜] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ 𝕜 f hmp)
    (pullback_surjective hf hmp)

/-- Pullback acts on actual representatives by composition almost everywhere. -/
theorem equiv_ae (hf : MeasurableEmbedding f) (hmp : MeasurePreserving f μ ν) (u : Lp E 2 ν) :
    (equiv (𝕜 := 𝕜) hf hmp u : α → E) =ᵐ[μ] (u : β → E) ∘ f :=
  Lp.coeFn_compMeasurePreserving u hmp

end SteklovLean.L2MeasurableEmbeddingEquiv

/-- info: 'SteklovLean.L2MeasurableEmbeddingEquiv.pullback_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2MeasurableEmbeddingEquiv.pullback_surjective

/-- info: 'SteklovLean.L2MeasurableEmbeddingEquiv.equiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.L2MeasurableEmbeddingEquiv.equiv_ae
