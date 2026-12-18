module

public import SteklovLean.ConformalFermiGlobalSmoothExtension
public import SteklovLean.ConformalFermiFiniteCollarCn

@[expose] public section

/-!
# One smooth positive periodic extension of a finite Fermi collar

Unlike the earlier Cn extensions, this uses one diagonal continuation for
every derivative order. The source coefficient is retracted onto its
finite old collar, logarithmically extended, and exponentiated. The
result is globally positive and agrees exactly with the source on the
smaller collar.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace SteklovLean.ConformalFermiFiniteCollarCInfinity

open ProductHalfPlaneC1Splice
open ConformalFermiFiniteCollarExtension
open ConformalFermiCorrectionSummability
open ConformalFermiDiagonalPeriodic
open ConformalFermiGlobalSmoothExtension

/-- A single jointly smooth, globally positive, angularly periodic
coefficient extends the supplied positive finite old collar. -/
theorem exists_positive_periodic_extension_infty
    {φ : Plane → ℝ} {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (a : ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ)))
    (hpos : ∀ p ∈ Icc (-2 * ε) 0 ×ˢ (univ : Set ℝ), 0 < φ p)
    (hper : ∀ v ∈ Icc (-2 * ε) 0, ∀ η, φ (v, η + T) = φ (v, η)) :
    ∃ Φ : Plane → ℝ,
      ContDiff ℝ ∞ Φ ∧ (∀ p, 0 < Φ p) ∧
      EqOn Φ φ (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
      (∀ u θ, Φ (u, θ + T) = Φ (u, θ)) := by
  let ψ : Plane → ℝ := fun p => Real.log (oldHalfPlaneInput φ ε p)
  have hinput : ContDiffOn ℝ ∞ (oldHalfPlaneInput φ ε) left :=
    oldHalfPlaneInput_smoothOn hε hφ
  have hinputpos : ∀ p ∈ left, 0 < oldHalfPlaneInput φ ε p :=
    oldHalfPlaneInput_pos hε hpos
  have hψ : ContDiffOn ℝ ∞ ψ left :=
    hinput.log (fun p hp => (hinputpos p hp).ne')
  have hψper : ∀ v ≤ 0, ∀ η, ψ (v, η + T) = ψ (v, η) := by
    intro v hv η
    change Real.log (φ (normalRetract ε v, η + T)) =
      Real.log (φ (normalRetract ε v, η))
    exact congrArg Real.log
      (hper (normalRetract ε v) (normalRetract_mem ε v hε hv) η)
  let K : Set ℝ := Icc (a - T) (a + 2 * T)
  have hK : IsCompact K := isCompact_Icc
  have hinterval : Icc a (a + T) ⊆ interior K := by
    intro θ hθ
    change θ ∈ interior (Icc (a - T) (a + 2 * T))
    rw [interior_Icc]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  let Φ : Plane → ℝ := fun p => Real.exp (diagonalExtension hψ hK p)
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_exp.comp
      (diagonalExtension_contDiff_global hψ hK T a hT hinterval hψper)
  · intro p
    exact Real.exp_pos _
  · intro p hp
    have hleft : p.1 ≤ 0 := hp.1.2
    have hinputeq : oldHalfPlaneInput φ ε p = φ p :=
      oldHalfPlaneInput_eq φ ε p.1 p.2 hε hp.1.1
    change Real.exp (diagonalExtension hψ hK p) = φ p
    rw [diagonalExtension_old hψ hK hleft]
    change Real.exp (Real.log (oldHalfPlaneInput φ ε p)) = φ p
    rw [hinputeq, Real.exp_log]
    exact hpos p ⟨⟨by linarith [hp.1.1], hp.1.2⟩, mem_univ _⟩
  · intro u θ
    change Real.exp (diagonalExtension hψ hK (u, θ + T)) =
      Real.exp (diagonalExtension hψ hK (u, θ))
    rw [diagonalExtension_periodic_of_old hψ hK T u θ hψper]

end SteklovLean.ConformalFermiFiniteCollarCInfinity

/-- info: 'SteklovLean.ConformalFermiFiniteCollarCInfinity.exists_positive_periodic_extension_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFermiFiniteCollarCInfinity.exists_positive_periodic_extension_infty
