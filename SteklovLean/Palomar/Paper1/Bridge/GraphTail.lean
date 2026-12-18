module

public import SteklovLean.Palomar.Paper1.Bridge.GraphCoordinates

@[expose] public section

/-! The actual open far tail of the original graph-end chart. -/
noncomputable section
set_option autoImplicit false
open Manifold Set
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean RegularEndSmoothParametrization
variable {M : Type*} [TopologicalSpace M] {F : M → Ambient} (G : GraphEnd F)

def graphTailRadius : ℝ := max G.radius 2

def graphTailBaseMap (x : positiveExteriorBase (graphTailRadius G)) :
    {y : Plane // G.radius < ‖y‖} :=
  ⟨graphModelIsometry.symm x.1, by
    rw [graphModelIsometry.symm.norm_map]
    exact lt_of_le_of_lt (le_max_left _ _) x.2.1⟩

theorem graphTailBaseMap_isOpenMap : IsOpenMap (graphTailBaseMap G) := by
  apply IsOpenMap.subtype_mk
  exact graphModelIsometry.symm.toHomeomorph.isOpenMap.comp
    (isOpen_positiveExteriorBase_set _).isOpenMap_subtype_val

theorem graphTailBaseMap_continuous : Continuous (graphTailBaseMap G) := by
  unfold graphTailBaseMap
  fun_prop

theorem graphTailBaseMap_injective : Function.Injective (graphTailBaseMap G) := by
  intro x y h
  apply Subtype.ext
  exact graphModelIsometry.symm.injective (congrArg Subtype.val h)

def graphTailMap (x : positiveExteriorBase (graphTailRadius G)) : M :=
  G.chart (graphTailBaseMap G x)

theorem graphTailMap_isOpenEmbedding : Topology.IsOpenEmbedding (graphTailMap G) := by
  have hb : Topology.IsOpenEmbedding (graphTailBaseMap G) :=
    Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨graphTailBaseMap_continuous G, graphTailBaseMap_injective G,
        graphTailBaseMap_isOpenMap G⟩
  exact G.source_open.isOpenEmbedding_subtypeVal.comp (G.chart.isOpenEmbedding.comp hb)

def graphTailSet : Set M := range (graphTailMap G)

theorem graphTailSet_open : IsOpen (graphTailSet G) :=
  (graphTailMap_isOpenEmbedding G).isOpen_range

def graphTailChart : positiveExteriorBase (graphTailRadius G) ≃ₜ graphTailSet G :=
  (graphTailMap_isOpenEmbedding G).isEmbedding.toHomeomorph

@[simp] theorem graphTailChart_apply (x : positiveExteriorBase (graphTailRadius G)) :
    (graphTailChart G x : M) = G.chart (graphTailBaseMap G x) := rfl

end Palomar.Paper1.Bridge
