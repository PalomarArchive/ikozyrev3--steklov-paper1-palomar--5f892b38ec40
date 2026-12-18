module

public import SteklovLean.OriginalRobinRellichCover

@[expose] public section

noncomputable section
open Manifold Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.OriginalRobinRellichInnerCutoff
open FullChartAffineWeakJet AffineHaarWeakTransport BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open HalfSpaceW22Extension
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [FiniteDimensional ℝ E] in
/-- A fixed inner cutoff equals one near the whole physical covering core.
Its support stays in both the fixed Green unit region and the plateau of
the coefficient cutoff used by Rellich. Thus the Rellich coefficients are
the actual metric everywhere this inner jet can be nonzero. -/
theorem exists_cutoff (C : CountableChartCover (M := M) I) (P : Patch I C)
    (O : Set CoordinatePlane) (hO : IsOpen O) :
    let T := affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    (∀ y ∈ P.buffer, T y ∈ O) →
    ∃ a : CoordinatePlane → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      tsupport a ⊆ O ∧ (∀ x ∈ tsupport a, P.cutoff (T.symm x) = 1) ∧
      (∀ x, 0 ≤ a x ∧ a x ≤ 1) ∧
      ∀ p ∈ P.core, a =ᶠ[𝓝 (T (extChartAt I (C.centres P.chartIndex) p))] fun _ ↦ 1 := by
  intro T hinside
  let K := T '' (extChartAt I (C.centres P.chartIndex) '' P.core)
  have hK : IsCompact K :=
    (P.compact_core.image_of_continuousOn
      ((continuousOn_extChartAt (C.centres P.chartIndex)).mono P.core_subset_source)).image T.continuous
  let W := O ∩ interior {x | P.cutoff (T.symm x) = 1}
  have hW : IsOpen W := hO.inter isOpen_interior
  have hKW : K ⊆ W := by
    rintro _ ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨hinside _ (P.model_image_core_subset_buffer ⟨p, hp, rfl⟩), ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply (P.cutoff_one_on_core p hp).comp_tendsto
    simpa only [Homeomorph.symm_apply_apply] using
      (T.symm.continuous.tendsto (T (extChartAt I (C.centres P.chartIndex) p)))
  obtain ⟨a, _D, ha, hc, hs, hone, hnorm, _hD, _hd⟩ := HalfSpaceEnergyCutoff.exists_cutoff hK hW hKW
  refine ⟨a, ha, hc, fun _ hx ↦ (hs hx).1,
    fun x hx ↦ (interior_subset (s := {y | P.cutoff (T.symm y) = 1})) (hs hx).2,
    fun x ↦ ⟨(hnorm x).1, (hnorm x).2.1⟩, ?_⟩
  intro p hp
  exact hone _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩

end SteklovLean.OriginalRobinRellichInnerCutoff

/-- info: 'SteklovLean.OriginalRobinRellichInnerCutoff.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalRobinRellichInnerCutoff.exists_cutoff
