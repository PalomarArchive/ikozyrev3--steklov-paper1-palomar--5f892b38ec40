module

public import SteklovLean.ConformalLocalMetricExtension
public import SteklovLean.ConformalFermiFiniteCollarExtension

@[expose] public section

/-! A local chart rectangle suffices for smooth metric continuation.
The bounded angular retraction avoids any periodicity or global chart assumption. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace SteklovLean.ConformalRectangleMetricExtension
open ProductHalfPlaneC1Splice ConformalFermiFiniteCollarExtension
open ConformalLocalMetricExtension

def angularRetract (δ θ x : ℝ) : ℝ :=
  θ - normalRetract δ (-normalRetract δ (x-θ))

theorem angularRetract_smooth (δ θ : ℝ) : ContDiff ℝ ∞ (angularRetract δ θ) :=
  contDiff_const.sub ((normalRetract_smooth δ).comp
    (((normalRetract_smooth δ).comp (contDiff_id.sub contDiff_const)).neg))

theorem angularRetract_eq {δ θ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Icc (θ-δ) (θ+δ)) : angularRetract δ θ x = x := by
  unfold angularRetract
  rw [normalRetract_eq δ (x-θ) (by linarith [hx.1]) hδ,
    normalRetract_eq δ (-(x-θ)) (by linarith [hx.2]) hδ]
  ring

theorem angularRetract_mem {δ θ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    angularRetract δ θ x ∈ Icc (θ-2*δ) (θ+2*δ) := by
  unfold angularRetract
  by_cases hx : x-θ ≤ 0
  · have hn := normalRetract_mem δ (x-θ) hδ hx
    rw [normalRetract_eq δ (-normalRetract δ (x-θ)) (by linarith [hn.2]) hδ]
    constructor <;> linarith [hn.1, hn.2]
  · rw [normalRetract_eq δ (x-θ) (by linarith) hδ]
    have hn := normalRetract_mem δ (-(x-θ)) hδ (by linarith)
    constructor <;> linarith [hn.1, hn.2]

def rectangleInput (φ : Plane → ℝ) (ε δ θ : ℝ) (p : Plane) : ℝ :=
  φ (normalRetract ε p.1, angularRetract δ θ p.2)

theorem rectangleInput_smooth {φ : Plane → ℝ} {ε δ θ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2*ε) 0 ×ˢ Icc (θ-2*δ) (θ+2*δ))) :
    ContDiffOn ℝ ∞ (rectangleInput φ ε δ θ) left := by
  have hs : ContDiff ℝ ∞ (fun p : Plane =>
      (normalRetract ε p.1, angularRetract δ θ p.2)) :=
    ((normalRetract_smooth ε).comp contDiff_fst).prodMk
      ((angularRetract_smooth δ θ).comp contDiff_snd)
  exact hφ.comp hs.contDiffOn (fun p hp =>
    ⟨normalRetract_mem ε p.1 hε hp.1, angularRetract_mem hδ p.2⟩)

theorem rectangleInput_eq {φ : Plane → ℝ} {ε δ θ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {p : Plane}
    (hp : p ∈ Icc (-ε) 0 ×ˢ Icc (θ-δ) (θ+δ)) :
    rectangleInput φ ε δ θ p = φ p := by
  unfold rectangleInput
  rw [normalRetract_eq ε p.1 hp.1.1 hε, angularRetract_eq hδ hp.2]

/-- Local continuation from a FINITE old chart rectangle, preserving all
mixed metric terms and positivity on an open neighborhood of its seam centre. -/
theorem exists_rectangle_metric_extension {a b c : Plane → ℝ} {ε δ θ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (ha : ContDiffOn ℝ ∞ a (Icc (-2*ε) 0 ×ˢ Icc (θ-2*δ) (θ+2*δ)))
    (hb : ContDiffOn ℝ ∞ b (Icc (-2*ε) 0 ×ˢ Icc (θ-2*δ) (θ+2*δ)))
    (hc : ContDiffOn ℝ ∞ c (Icc (-2*ε) 0 ×ˢ Icc (θ-2*δ) (θ+2*δ)))
    (ha0 : 0 < a (0, θ)) (hd0 : 0 < a (0, θ)*c (0, θ)-b (0, θ)^2) :
    ∃ (A B C : Plane → ℝ) (U : Set Plane), IsOpen U ∧ (0, θ) ∈ U ∧
      ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ B U ∧ ContDiffOn ℝ ∞ C U ∧
      EqOn A a (Icc (-ε) 0 ×ˢ Icc (θ-δ) (θ+δ)) ∧
      EqOn B b (Icc (-ε) 0 ×ˢ Icc (θ-δ) (θ+δ)) ∧
      EqOn C c (Icc (-ε) 0 ×ˢ Icc (θ-δ) (θ+δ)) ∧
      ∀ p ∈ U, ∀ v : Plane, v ≠ (0, 0) →
        0 < A p*v.1^2 + 2*B p*v.1*v.2 + C p*v.2^2 := by
  have hp0 : ((0, θ) : Plane) ∈ Icc (-ε) 0 ×ˢ Icc (θ-δ) (θ+δ) := by
    constructor <;> constructor <;> dsimp <;> linarith
  have he (φ : Plane → ℝ) := rectangleInput_eq (φ := φ) hε hδ hp0
  obtain ⟨A, B, C, U, ho, h0, hA, hB, hC, eA, eB, eC, hpos⟩ :=
    exists_local_positive_metric_extension (θ := θ)
      (rectangleInput_smooth hε hδ ha) (rectangleInput_smooth hε hδ hb)
      (rectangleInput_smooth hε hδ hc)
      (by simpa only [he a] using ha0)
      (by simpa only [he a, he b, he c] using hd0)
  refine ⟨A, B, C, U, ho, h0, hA, hB, hC, ?_, ?_, ?_, hpos⟩
  · intro p hp
    exact (eA ⟨hp.1.2, trivial⟩).trans (rectangleInput_eq hε hδ hp)
  · intro p hp
    exact (eB ⟨hp.1.2, trivial⟩).trans (rectangleInput_eq hε hδ hp)
  · intro p hp
    exact (eC ⟨hp.1.2, trivial⟩).trans (rectangleInput_eq hε hδ hp)
end SteklovLean.ConformalRectangleMetricExtension

/-- info: 'SteklovLean.ConformalRectangleMetricExtension.angularRetract_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRectangleMetricExtension.angularRetract_smooth

/-- info: 'SteklovLean.ConformalRectangleMetricExtension.angularRetract_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRectangleMetricExtension.angularRetract_mem

/-- info: 'SteklovLean.ConformalRectangleMetricExtension.rectangleInput_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRectangleMetricExtension.rectangleInput_smooth

/-- info: 'SteklovLean.ConformalRectangleMetricExtension.exists_rectangle_metric_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalRectangleMetricExtension.exists_rectangle_metric_extension
