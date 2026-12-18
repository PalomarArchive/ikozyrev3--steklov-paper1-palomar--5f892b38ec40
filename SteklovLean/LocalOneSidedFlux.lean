module

public import SteklovLean.PlanarFluxOneSided
public import SteklovLean.BoundaryCoordinateFlux
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # Localizing a one-sided flux before reflection
A smooth cutoff preserves the original flux near the boundary point and
supplies the whole-half-plane regularity required by the reflection theorem.
-/
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace SteklovLean.LocalOneSidedFlux
open PlanarFluxReflection PlanarFluxReflectionGlue PlanarFluxOneSided

/-- Multiplication by a cutoff globalizes relative C1 regularity without
requiring any regularity outside the local domain. -/
theorem contDiffOn_cutoff {V : Plane → Plane} {χ : Plane → ℝ}
    {s U : Set Plane} (hU : IsOpen U) (hχ : ContDiff ℝ 1 χ)
    (hsupp : tsupport χ ∩ s ⊆ U) (hV : ContDiffOn ℝ 1 V (s ∩ U)) :
    ContDiffOn ℝ 1 (fun z ↦ χ z • V z) s := by
  intro z hz
  by_cases ht : z ∈ tsupport χ
  · have hu := hsupp ⟨ht, hz⟩
    have hv := (hV z ⟨hz, hu⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu)))
    exact hχ.contDiffWithinAt.smul hv
  · have he : χ =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds ht] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have he' : (fun y ↦ χ y • V y) =ᶠ[𝓝 z] (fun _ ↦ (0 : Plane)) := by
      filter_upwards [he] with y hy
      simp [hy]
    exact (contDiffAt_const.congr_of_eventuallyEq he').contDiffWithinAt

/-- A flux C1 on a relative ball has a C1 reflection on the whole plane
which agrees with the original flux on a smaller positive half-ball. -/
theorem exists_extension {V : Plane → Plane} {p : Plane} {R : ℝ}
    (hR : 0 < R) (hV : ContDiffOn ℝ 1 V (positive ∩ ball p R)) :
    ∃ W : Plane → Plane, ContDiff ℝ 1 W ∧
      EqOn W V (positive ∩ ball p (R / 4)) := by
  let χ : ContDiffBump p :=
    { rIn := R / 4, rOut := R / 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport χ ∩ positive ⊆ ball p R := by
    intro z hz
    rw [χ.tsupport_eq] at hz
    exact lt_of_le_of_lt hz.1 (by change R / 2 < R; linarith)
  have hc := contDiffOn_cutoff isOpen_ball χ.contDiff hs hV
  refine ⟨glued (fun z ↦ χ z • V z), contDiff_glued hc, ?_⟩
  intro z hz
  have hχ : χ z = 1 := (χ.eventuallyEq_one_of_mem_ball hz.2).self_of_nhds
  simp [glued, show 0 ≤ z.1 from hz.1, hχ]

/-- Relative neighborhood regularity suffices: the extension agrees with the
original flux on an actual smaller relative neighborhood of the point. -/
theorem exists_extension_of_nhdsWithin {V : Plane → Plane} {p : Plane}
    {s : Set Plane} (hs : s ∈ 𝓝[positive] p) (hV : ContDiffOn ℝ 1 V s) :
    ∃ W : Plane → Plane, ContDiff ℝ 1 W ∧ W =ᶠ[𝓝[positive] p] V := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
  have hv : ContDiffOn ℝ 1 V (positive ∩ ball p R) :=
    hV.mono (by intro z hz; exact hsub ⟨hz.2, hz.1⟩)
  obtain ⟨W, hW, heq⟩ := exists_extension hR hv
  refine ⟨W, hW, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (by positivity : 0 < R / 4))] with z hz hb
  exact heq ⟨hz, hb⟩

open Manifold
open scoped Manifold

/-- The intrinsic flux of the original immersion admits a local C1 extension
in a planar half-space model; its values agree as a relative germ. -/
theorem exists_geometric_extension {H M : Type*}
    [TopologicalSpace H] [TopologicalSpace M]
    {I : ModelWithCorners ℝ Plane H} [ChartedSpace H M] [IsManifold I ∞ M]
    (hI : range I = positive) (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (b : Module.Basis (Fin 2) ℝ Plane) (p : M) (a : Fin 3) :
    ∃ W : Plane → Plane, ContDiff ℝ 1 W ∧
      W =ᶠ[𝓝[positive] (extChartAt I p p)]
        (fun z ↦ (BoundaryCoordinateFlux.flux F b p a 0 ((extChartAt I p).symm z),
          BoundaryCoordinateFlux.flux F b p a 1 ((extChartAt I p).symm z))) := by
  have ht : (extChartAt I p).target ∈ 𝓝[positive] (extChartAt I p p) := by
    rw [← hI]
    exact extChartAt_target_mem_nhdsWithin p
  exact exists_extension_of_nhdsWithin ht
    ((BoundaryCoordinateFlux.contDiffOn_target F b p a 0).prodMk
      (BoundaryCoordinateFlux.contDiffOn_target F b p a 1))

end SteklovLean.LocalOneSidedFlux

/-- info: 'SteklovLean.LocalOneSidedFlux.contDiffOn_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalOneSidedFlux.contDiffOn_cutoff

/-- info: 'SteklovLean.LocalOneSidedFlux.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalOneSidedFlux.exists_extension

/-- info: 'SteklovLean.LocalOneSidedFlux.exists_extension_of_nhdsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalOneSidedFlux.exists_extension_of_nhdsWithin

/-- info: 'SteklovLean.LocalOneSidedFlux.exists_geometric_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalOneSidedFlux.exists_geometric_extension
