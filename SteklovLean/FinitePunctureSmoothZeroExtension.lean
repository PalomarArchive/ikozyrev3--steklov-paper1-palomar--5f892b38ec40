module

public import SteklovLean.SmoothLocalDiffeomorphExtension
public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.FinitePunctureSmoothEmbedding

@[expose] public section

/-! # Smooth compact zero extension from the original surface to its filling -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Manifold Set Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureSmoothZeroExtension
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions FinitePunctureSmoothEmbedding
variable {M J : Type*}

/-- Literal zero at the added points; the values on the original surface are retained. -/
def zeroExtension (u : M → ℝ) : Filling (M := M) (J := J) → ℝ :=
  Sum.elim u (fun _ ↦ 0)

@[simp] theorem zeroExtension_ofOriginal (u : M → ℝ) (q : M) :
    zeroExtension (J := J) u (ofOriginal q) = u q := rfl

@[simp] theorem zeroExtension_puncture (u : M → ℝ) (l : J) :
    zeroExtension u (puncture l) = 0 := rfl

variable [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (geom : StandingEndGeometry p R)
  (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
  (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)

include hp hpInv

/-- Compact support gives global smoothness and exact support transport, and
forces zero on a whole neighborhood of each added point. -/
theorem properties (u : M → ℝ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hc : HasCompactSupport u) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (zeroExtension (J := J) u) ∧
      HasCompactSupport (zeroExtension (J := J) u) ∧
      tsupport (zeroExtension (J := J) u) = ofOriginal '' tsupport u ∧
      ∀ l : J, zeroExtension u =ᶠ[𝓝 (puncture l)] 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq geom.source_disjoint
  let incl : M → Filling (M := M) (J := J) := ofOriginal
  have hon : ∀ x, zeroExtension (J := J) u (incl x) = u x := fun _ ↦ rfl
  have hoff : ∀ y, y ∉ range incl → zeroExtension u y = 0 := by
    intro y hy
    cases y with
    | inl x => exact False.elim (hy ⟨x, rfl⟩)
    | inr l => rfl
  have hcont : Continuous incl := continuous_ofOriginal p R geom.radius_pos
  have hts := SmoothLocalDiffeomorphExtension.tsupport_eq incl u (zeroExtension u) hon hoff hcont hc
  refine ⟨SmoothLocalDiffeomorphExtension.contMDiff (𝓡∂ 2) incl u (zeroExtension u) hon hoff
      (ofOriginal_isLocalDiffeomorph p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv)
      hu hc, ?_, hts, ?_⟩
  · change IsCompact (tsupport (zeroExtension (J := J) u))
    rw [hts]
    exact hc.image hcont
  · intro l
    have hnot : puncture l ∉ incl '' tsupport u := by
      rintro ⟨x, hx, h⟩
      cases h
    filter_upwards [(hc.image hcont).isClosed.isOpen_compl.mem_nhds hnot] with q hq
    apply image_eq_zero_of_notMem_tsupport
    rwa [hts]

end SteklovLean.FinitePunctureSmoothZeroExtension

/-- info: 'SteklovLean.FinitePunctureSmoothZeroExtension.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureSmoothZeroExtension.properties
