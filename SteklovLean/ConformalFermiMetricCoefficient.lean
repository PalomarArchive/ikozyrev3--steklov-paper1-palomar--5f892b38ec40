module

public import SteklovLean.ConformalFermiSmoothCapBridge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Extracting the Fermi coefficient from a coordinate metric

For a positive smooth coordinate tensor, the angular coefficient is the
square root of its angular diagonal entry. Unit normal length and normal-
angular orthogonality then recover the full bilinear metric. These two
coordinate identities still require a geometric Fermi-chart construction.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace SteklovLean.ConformalFermiMetricCoefficient

open ProductHalfPlaneC1Splice

abbrev Tensor := Plane →L[ℝ] Plane →L[ℝ] ℝ

def normalVector : Plane := (1, 0)
def angularVector : Plane := (0, 1)

theorem angularVector_ne_zero : angularVector ≠ 0 := by
  intro h
  have := congrArg Prod.snd h
  norm_num [angularVector] at this

/-- The coefficient is extracted from the original tensor, not supplied
as an independent warping function. -/
def coefficient (G : Plane → Tensor) (p : Plane) : ℝ :=
  Real.sqrt (G p angularVector angularVector)

theorem coefficient_pos {G : Plane → Tensor} {p : Plane}
    (hpos : ∀ v : Plane, v ≠ 0 → 0 < G p v v) :
    0 < coefficient G p := by
  exact Real.sqrt_pos.mpr (hpos angularVector angularVector_ne_zero)

theorem coefficient_sq {G : Plane → Tensor} {p : Plane}
    (hpos : ∀ v : Plane, v ≠ 0 → 0 < G p v v) :
    coefficient G p ^ 2 = G p angularVector angularVector := by
  exact Real.sq_sqrt (hpos angularVector angularVector_ne_zero).le

theorem coefficient_contDiffOn {G : Plane → Tensor} {S : Set Plane}
    (hG : ContDiffOn ℝ ∞ G S)
    (hpos : ∀ p ∈ S, ∀ v : Plane, v ≠ 0 → 0 < G p v v) :
    ContDiffOn ℝ ∞ (coefficient G) S := by
  have hentry : ContDiffOn ℝ ∞
      (fun p => G p angularVector angularVector) S :=
    (hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  exact hentry.sqrt (fun p hp => (hpos p hp angularVector angularVector_ne_zero).ne')

theorem coefficient_periodic_of_tensor {G : Plane → Tensor} (T u θ : ℝ)
    (hper : G (u, θ + T) = G (u, θ)) :
    coefficient G (u, θ + T) = coefficient G (u, θ) := by
  simp only [coefficient, hper]

theorem vector_decomposition (v : Plane) :
    v = v.1 • normalVector + v.2 • angularVector := by
  ext <;> simp [normalVector, angularVector]

/-- The entire bilinear tensor, including cross terms, is recovered from
the extracted coefficient under the two Fermi coordinate identities. -/
theorem tensor_eq_fermi_form {G : Plane → Tensor} {p : Plane}
    (hpos : ∀ v : Plane, v ≠ 0 → 0 < G p v v)
    (hsymm : ∀ v w : Plane, G p v w = G p w v)
    (hnormal : G p normalVector normalVector = 1)
    (horthogonal : G p normalVector angularVector = 0)
    (v w : Plane) :
    G p v w = v.1 * w.1 + coefficient G p ^ 2 * v.2 * w.2 := by
  have hreverse : G p angularVector normalVector = 0 := by
    rw [hsymm, horthogonal]
  calc
    G p v w = G p (v.1 • normalVector + v.2 • angularVector)
        (w.1 • normalVector + w.2 • angularVector) := by
      rw [← vector_decomposition v, ← vector_decomposition w]
    _ = _ := by
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul,
        hnormal, horthogonal, hreverse, coefficient_sq hpos]
      ring

/-- A supplied smooth positive coordinate metric satisfying the Fermi
normal and orthogonality identities produces a smooth cap coefficient
whose full old-side bilinear metric is exactly the supplied tensor. -/
theorem exists_cap_matching_coordinate_metric
    {G : Plane → Tensor} {ε : ℝ}
    (hε : 0 < ε) (a c : ℝ) (hc : 0 < c)
    (hG : ContDiffOn ℝ ∞ G (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ),
      ∀ v : Plane, v ≠ 0 → 0 < G p v v)
    (hsymm : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ),
      ∀ v w : Plane, G p v w = G p w v)
    (hnormal : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ),
      G p normalVector normalVector = 1)
    (horthogonal : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ),
      G p normalVector angularVector = 0)
    (hperiod : ∀ u ∈ Icc (-2 * ε) 0, ∀ θ,
      G (u, θ + 2 * Real.pi) = G (u, θ)) :
    ∃ χ : Plane → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ), ∀ v w : Plane,
        G p v w = v.1 * w.1 + χ p ^ 2 * v.2 * w.2) ∧
      (∀ u θ : ℝ, 0 ≤ u → u < 3 + c → 0 < χ (u, θ)) ∧
      (∀ θ ρ : ℝ, 0 ≤ ρ → ρ ≤ c → χ (3 + c - ρ, θ) = ρ) ∧
      (∀ u θ : ℝ, χ (u, θ + 2 * Real.pi) = χ (u, θ)) := by
  have hcoefpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ),
      0 < coefficient G p := fun p hp => coefficient_pos (hpos p hp)
  have hcoefper : ∀ u ∈ Icc (-2 * ε) 0, ∀ θ,
      coefficient G (u, θ + 2 * Real.pi) = coefficient G (u, θ) := by
    intro u hu θ
    exact coefficient_periodic_of_tensor _ _ _ (hperiod u hu θ)
  obtain ⟨χ, hχsmooth, hχold, hχpos, hχflat, hχper⟩ :=
    ConformalFermiSmoothCapBridge.exists_smooth_flat_cap_coefficient hε a c hc
      (coefficient_contDiffOn hG hpos) hcoefpos hcoefper
  refine ⟨χ, hχsmooth, ?_, hχpos, hχflat, hχper⟩
  intro p hp v w
  have hpbig : p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith [hp.1.1], hp.1.2⟩, mem_univ _⟩
  rw [hχold hp]
  exact tensor_eq_fermi_form (hpos p hpbig) (hsymm p hpbig)
    (hnormal p hpbig) (horthogonal p hpbig) v w

end SteklovLean.ConformalFermiMetricCoefficient

/-- info: 'SteklovLean.ConformalFermiMetricCoefficient.coefficient_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMetricCoefficient.coefficient_contDiffOn

/-- info: 'SteklovLean.ConformalFermiMetricCoefficient.tensor_eq_fermi_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMetricCoefficient.tensor_eq_fermi_form

/-- info: 'SteklovLean.ConformalFermiMetricCoefficient.exists_cap_matching_coordinate_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiMetricCoefficient.exists_cap_matching_coordinate_metric
