module

public import SteklovLean.RiemannianChartFlux
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The exact Beltrami coefficient of a positive symmetric det-one real
matrix. This is an algebraic reduction, not a Beltrami existence theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators
namespace SteklovLean.DetOneBeltrami

def denominator (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 0 + A 1 1 + 2

def mu (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ⟨(A 1 1-A 0 0)/denominator A, -2*A 0 1/denominator A⟩

theorem denominator_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hp : A.PosDef) :
    0 < denominator A := by
  have h0 : 0 < A 0 0 := hp.diag_pos
  have h1 : 0 < A 1 1 := hp.diag_pos
  unfold denominator
  linarith

/-- Exact distortion identity; symmetry and det-one remove the off diagonal. -/
theorem normSq_mu (A : Matrix (Fin 2) (Fin 2) ℝ) (hp : A.PosDef)
    (hs : A 1 0=A 0 1) (hd : A.det=1) :
    Complex.normSq (mu A) = (A 0 0+A 1 1-2)/denominator A := by
  have hne := (denominator_pos A hp).ne'
  have hd' : A 0 0*A 1 1-A 0 1*A 0 1=1 := by
    simpa only [Matrix.det_fin_two,hs] using hd
  simp only [mu,Complex.normSq_apply]
  field_simp
  unfold denominator at *
  nlinarith

/-- Strict ellipticity gives the actual strict Beltrami contraction. -/
theorem norm_mu_lt_one (A : Matrix (Fin 2) (Fin 2) ℝ) (hp : A.PosDef)
    (hs : A 1 0=A 0 1) (hd : A.det=1) : ‖mu A‖ < 1 := by
  have h : Complex.normSq (mu A) < 1 := by
    rw [normSq_mu A hp hs hd]
    apply (div_lt_one (denominator_pos A hp)).2
    unfold denominator
    linarith
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (mu A)]

/-- Twice the actual complex z derivative of u+iv, in two real directions. -/
def dz (ux uy vx vy : ℝ) : ℂ := ⟨ux+vy,vx-uy⟩

/-- Twice the actual complex conjugate-z derivative, with identical scaling. -/
def dbar (ux uy vx vy : ℝ) : ℂ := ⟨ux-vy,vx+uy⟩

/-- Exact equivalence, including both real equations; no solution or derivative
is supplied by this algebraic theorem. -/
theorem beltrami_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (hp : A.PosDef)
    (hs : A 1 0=A 0 1) (hd : A.det=1) (ux uy vx vy : ℝ) :
    dbar ux uy vx vy = mu A * dz ux uy vx vy ↔
      vx= -(A 0 1*ux+A 1 1*uy) ∧ vy=A 0 0*ux+A 0 1*uy := by
  have hpos := denominator_pos A hp
  have hne := hpos.ne'
  have hd' : A 0 0*A 1 1-A 0 1*A 0 1=1 := by
    simpa only [Matrix.det_fin_two,hs] using hd
  have h0 : 0 < A 0 0 := hp.diag_pos
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [dbar,dz,mu,Complex.mul_re,Complex.mul_im] at hr hi
    field_simp at hr hi
    have he1 : (1+A 1 1)*vy + A 0 1*vx = (1+A 0 0)*ux + A 0 1*uy := by
      unfold denominator at hr
      nlinarith
    have he2 : (1+A 0 0)*vx + A 0 1*vy = -A 0 1*ux-(1+A 1 1)*uy := by
      unfold denominator at hi
      nlinarith
    constructor
    · have hcancel : denominator A*(vx+(A 0 1*ux+A 1 1*uy))=0 := by
        unfold denominator
        nlinarith [congrArg (fun t : ℝ ↦ t*(1+A 1 1)) he2,
          congrArg (fun t : ℝ ↦ t*A 0 1) he1,
          congrArg (fun t : ℝ ↦ t*vx) hd',
          congrArg (fun t : ℝ ↦ t*uy) hd']
      have := (mul_eq_zero.mp hcancel).resolve_left hne
      linarith
    · have hcancel : denominator A*(vy-(A 0 0*ux+A 0 1*uy))=0 := by
        unfold denominator
        nlinarith [congrArg (fun t : ℝ ↦ t*(1+A 0 0)) he1,
          congrArg (fun t : ℝ ↦ t*A 0 1) he2,
          congrArg (fun t : ℝ ↦ t*vy) hd',
          congrArg (fun t : ℝ ↦ t*ux) hd']
      have := (mul_eq_zero.mp hcancel).resolve_left hne
      linarith
  · rintro ⟨rfl,rfl⟩
    apply Complex.ext <;>
      simp only [dbar,dz,mu,Complex.mul_re,Complex.mul_im] <;>
      field_simp <;> unfold denominator <;>
      nlinarith [congrArg (fun t : ℝ ↦ t*ux) hd',congrArg (fun t : ℝ ↦ t*uy) hd']

end SteklovLean.DetOneBeltrami
/-- info: 'SteklovLean.DetOneBeltrami.denominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DetOneBeltrami.denominator_pos
/-- info: 'SteklovLean.DetOneBeltrami.normSq_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DetOneBeltrami.normSq_mu
/-- info: 'SteklovLean.DetOneBeltrami.norm_mu_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DetOneBeltrami.norm_mu_lt_one
/-- info: 'SteklovLean.DetOneBeltrami.beltrami_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DetOneBeltrami.beltrami_iff
