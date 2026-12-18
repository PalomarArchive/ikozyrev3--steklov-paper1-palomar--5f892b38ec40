module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

/-! Exact descent of local metric tensors on a fixed smooth manifold. -/
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.SmoothMetricOpenCover
variable {E H M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (U : J → Set M) (hcover : ∀ x, ∃ j, x ∈ U j)
  (b : J → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- Select one local form at each point; agreement makes the selection irrelevant. -/
def inner (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  b (hcover x).choose x

variable (hagree : ∀ i j x, x ∈ U i → x ∈ U j → b i x = b j x)

include hagree

/-- Exact agreement with every local tensor, not just the selected tensor. -/
theorem inner_eq (j : J) (x : M) (hx : x ∈ U j) :
    inner I U hcover b x = b j x :=
  hagree _ j x (hcover x).choose_spec hx

/-- Smoothness is local on the actual open cover, even if the chosen index
is discontinuous and the individual tensors are arbitrary off their domains. -/
theorem contMDiff_inner (hopen : ∀ j, IsOpen (U j))
    (hsmooth : ∀ j, ContMDiffOn I (I.prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (b j x)) (U j)) :
    ContMDiff I (I.prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (inner I U hcover b x)) := by
  intro x
  obtain ⟨j,hx⟩ := hcover x
  apply ((hsmooth j).contMDiffAt ((hopen j).mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [(hopen j).mem_nhds hx] with y hy
  rw [inner_eq I U hcover b hagree j y hy]

/-- Construct the global metric from local positivity, bounded unit balls,
and smooth tensor sections. No global metric is an input. -/
def metric (hopen : ∀ j, IsOpen (U j))
    (hsymm : ∀ j x, x ∈ U j → ∀ v w, b j x v w = b j x w v)
    (hpos : ∀ j x, x ∈ U j → ∀ v, v ≠ 0 → 0 < b j x v v)
    (hbounded : ∀ j x, x ∈ U j →
      Bornology.IsVonNBounded ℝ {v : TangentSpace I x | b j x v v < 1})
    (hsmooth : ∀ j, ContMDiffOn I (I.prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (b j x)) (U j)) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) where
  inner := inner I U hcover b
  symm x := hsymm (hcover x).choose x (hcover x).choose_spec
  pos x := hpos (hcover x).choose x (hcover x).choose_spec
  isVonNBounded x := hbounded (hcover x).choose x (hcover x).choose_spec
  contMDiff := contMDiff_inner I U hcover b hagree hopen hsmooth

omit hagree
include hcover

/-- Any two descended tensors agreeing with all local forms are identical. -/
theorem unique
    (a a' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (ha : ∀ j x, x ∈ U j → a x = b j x)
    (ha' : ∀ j x, x ∈ U j → a' x = b j x) : a = a' := by
  funext x
  obtain ⟨j,hx⟩ := hcover x
  exact (ha j x hx).trans (ha' j x hx).symm
end SteklovLean.SmoothMetricOpenCover

/-- info: 'SteklovLean.SmoothMetricOpenCover.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMetricOpenCover.metric
