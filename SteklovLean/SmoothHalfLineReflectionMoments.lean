module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# Reflection moments for finite-order half-line extensions

For every prescribed finite jet order, Lagrange interpolation gives a
finite family of reflected sample weights whose moments reproduce all
normal derivatives up to that order. This is the algebraic core of a
finite-order reflection extension. A single coherent smooth extension
for all orders remains a separate analytic obligation.
-/
noncomputable section
set_option autoImplicit false
open Finset Polynomial
open scoped Topology ContDiff
namespace SteklovLean.SmoothHalfLineReflectionMoments

def node (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  -((i.val : ℝ) + 1)

theorem node_injective (n : ℕ) : Function.Injective (node n) := by
  intro i j h
  apply Fin.ext
  dsimp [node] at h
  have h' : (i.val : ℝ) = (j.val : ℝ) :=
    add_right_cancel (neg_inj.mp h)
  exact_mod_cast h'

/-- Lagrange weights for evaluation at the point 1 using negative
integer nodes -1,...,-(n+1). -/
def weight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (Lagrange.basis (Finset.univ) (node n) i).eval 1

/-- Every polynomial normal jet through order n is reproduced by the
finite reflected samples. -/
theorem moment (n k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin (n + 1), weight n i * (node n i) ^ k = 1 := by
  let p : ℝ[X] := X ^ k
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    simp only [p, degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (v := node n) (f := p) (node_injective n).injOn hdeg
  have heval := congrArg (Polynomial.eval (1 : ℝ)) hinterp
  simpa [p, weight, Lagrange.interpolate_apply, node,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, mul_comm] using heval.symm

/-- The Lagrange reflection weights evaluate every polynomial of degree at
most `n` at the original normal coordinate `1`. This is the general algebraic
interface for all finite-order mixed normal/tangential derivative moments. -/
theorem polynomial_moment (n : ℕ) (p : ℝ[X])
    (hdeg : p.degree < (n + 1 : ℕ)) :
    ∑ i : Fin (n + 1), weight n i * p.eval (node n i) = p.eval 1 := by
  have hdeg' : p.degree <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    simpa using hdeg
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (v := node n) (f := p) (node_injective n).injOn hdeg'
  have heval := congrArg (Polynomial.eval (1 : ℝ)) hinterp
  simpa [weight, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, mul_comm] using heval.symm

/-- The same moment identity after an arbitrary normal-coordinate
rescaling; this is the exact polynomial jet relation used by reflection
extensions at the seam. -/
theorem scaled_moment (n k : ℕ) (hk : k ≤ n) (u : ℝ) :
    ∑ i : Fin (n + 1), weight n i * (node n i * u) ^ k = u ^ k := by
  calc
    ∑ i : Fin (n + 1), weight n i * (node n i * u) ^ k =
        ∑ i : Fin (n + 1), (weight n i * (node n i) ^ k) * u ^ k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_pow]
          ring
    _ = (∑ i : Fin (n + 1), weight n i * (node n i) ^ k) * u ^ k :=
      (Finset.sum_mul ..).symm
    _ = u ^ k := by rw [moment n k hk, one_mul]

/-- The reflected linear combination. For `u ≥ 0`, every sample
`node n i * u` lies in the original nonpositive half-line. -/
def reflected (n : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), weight n i * f (node n i * u)

theorem node_neg (n : ℕ) (i : Fin (n + 1)) : node n i < 0 := by
  dsimp [node]
  have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  linarith

theorem sample_nonpos (n : ℕ) (i : Fin (n + 1))
    {u : ℝ} (hu : 0 ≤ u) : node n i * u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (node_neg n i).le hu

/-- On the new half-line, reflection depends only on the original
nonpositive-side values, regardless of how the source function is defined
elsewhere. -/
theorem reflected_congr_nonpos (n : ℕ) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Iic 0)) {u : ℝ} (hu : 0 ≤ u) :
    reflected n f u = reflected n g u := by
  unfold reflected
  apply Finset.sum_congr rfl
  intro i _
  rw [hfg (sample_nonpos n i hu)]

theorem sum_weight (n : ℕ) :
    ∑ i : Fin (n + 1), weight n i = 1 := by
  simpa using moment n 0 (Nat.zero_le n)

/-- The reflected value agrees at the seam for arbitrary source data;
derivative matching requires the higher moment identities. -/
theorem reflected_zero (n : ℕ) (f : ℝ → ℝ) :
    reflected n f 0 = f 0 := by
  simp only [reflected, mul_zero]
  calc
    ∑ i : Fin (n + 1), weight n i * f 0 =
        (∑ i : Fin (n + 1), weight n i) * f 0 :=
      (Finset.sum_mul ..).symm
    _ = f 0 := by rw [sum_weight, one_mul]

/-- One-sided continuity transfers across the seam for the finite reflected
operator. The hypothesis only requires continuity from the original side. -/
theorem reflected_continuousWithinAt_zero (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f (Set.Iic 0) 0) :
    ContinuousWithinAt (reflected n f) (Set.Ici 0) 0 := by
  have hterm (i : Fin (n + 1)) :
      ContinuousWithinAt
        (fun u : ℝ => weight n i * f (node n i * u)) (Set.Ici 0) 0 := by
    have hlin : ContinuousWithinAt
        (fun u : ℝ => node n i * u) (Set.Ici 0) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hf' : ContinuousWithinAt f (Set.Iic 0)
        ((fun u : ℝ => node n i * u) 0) := by simpa using hf
    have hcomp := hf'.comp hlin (fun u hu => sample_nonpos n i hu)
    simpa only [Function.comp_def] using hcomp.const_mul (weight n i)
  change Filter.Tendsto
    (fun u : ℝ => ∑ i : Fin (n + 1), weight n i * f (node n i * u))
    (𝓝[Set.Ici 0] 0)
    (𝓝 (∑ i : Fin (n + 1), weight n i * f (node n i * 0)))
  exact tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1)))
    (fun i _ => hterm i)

/-- The original half-line and its finite reflected side, joined at zero. -/
def joined (n : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then f u else reflected n f u

theorem joined_old (n : ℕ) (f : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    joined n f u = f u := by simp [joined, hu]

theorem joined_new (n : ℕ) (f : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    joined n f u = reflected n f u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [joined, reflected_zero]
  · simp [joined, not_le.mpr hpos]

/-- A one-sided continuous function has a continuous finite-reflection
join at the seam. This does not claim differentiability there. -/
theorem joined_continuousAt_zero (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f (Set.Iic 0) 0) :
    ContinuousAt (joined n f) 0 := by
  apply continuousAt_iff_continuous_left_right.mpr
  constructor
  · exact hf.congr_of_mem (fun u hu => joined_old n f hu) (by simp)
  · exact (reflected_continuousWithinAt_zero n hf).congr_of_mem
      (fun u hu => joined_new n f hu) (by simp)

/-- On the entire new half-line, the normal derivative of the finite
reflected sum is the weighted sum of derivatives at original-side samples. -/
theorem reflected_hasDerivWithinAt (n : ℕ) {f : ℝ → ℝ}
    {d : Fin (n + 1) → ℝ} {u : ℝ} (_hu : 0 ≤ u)
    (hf : ∀ i, HasDerivWithinAt f (d i) (Set.Iic 0) (node n i * u)) :
    HasDerivWithinAt (reflected n f)
      (∑ i : Fin (n + 1), weight n i * (d i * node n i))
      (Set.Ici 0) u := by
  have hterm (i : Fin (n + 1)) :
      HasDerivWithinAt
        (fun v : ℝ => weight n i * f (node n i * v))
        (weight n i * (d i * node n i)) (Set.Ici 0) u := by
    have hlin : HasDerivAt (fun v : ℝ => node n i * v) (node n i) u := by
      simpa using HasDerivAt.const_mul (node n i) (hasDerivAt_id u)
    have hcomp := (hf i).comp u hlin.hasDerivWithinAt
      (fun v hv => sample_nonpos n i hv)
    convert HasDerivWithinAt.const_mul (weight n i) hcomp using 1; rfl
  have hsum := HasDerivWithinAt.fun_sum
    (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun i _ => hterm i)
  convert hsum using 1 <;> rfl

/-- One-sided differentiability on the whole old half-line transfers to
the reflected function on the whole new half-line. -/
theorem reflected_differentiableOn (n : ℕ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Iic 0)) :
    DifferentiableOn ℝ (reflected n f) (Set.Ici 0) := by
  intro u hu
  have h := reflected_hasDerivWithinAt n hu
    (d := fun i => derivWithin f (Set.Iic 0) (node n i * u))
    (fun i => (hf (node n i * u) (sample_nonpos n i hu)).hasDerivWithinAt)
  exact h.differentiableWithinAt

/-- Every finite reflection preserves any given differentiability order
on the new closed half-line, including `∞`. This concerns regularity away
from and up to the new-side boundary, not matching all jets across it. -/
theorem reflected_contDiffOn (n : ℕ) (m : ℕ∞ω) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f (Set.Iic 0)) :
    ContDiffOn ℝ m (reflected n f) (Set.Ici 0) := by
  have hterm (i : Fin (n + 1)) :
      ContDiffOn ℝ m
        (fun u : ℝ => weight n i * f (node n i * u)) (Set.Ici 0) := by
    have hlin : ContDiffOn ℝ m
        (fun u : ℝ => node n i * u) (Set.Ici 0) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hcomp := hf.comp hlin (fun u hu => sample_nonpos n i hu)
    simpa only [Function.comp_def] using (contDiffOn_const.mul hcomp)
  have hsum := ContDiffOn.sum
    (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => hterm i)
  convert hsum using 1; rfl

/-- The `C¹` specialization used by the finite seam-gluing theorem. -/
theorem reflected_contDiffOn_one (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Iic 0)) :
    ContDiffOn ℝ 1 (reflected n f) (Set.Ici 0) :=
  reflected_contDiffOn n 1 hf

/-- The `j`-th reflected derivative profile. Differentiation on the new
side increments `j`, as proved below. -/
def reflectedJet (n j : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin (n + 1),
    (weight n i * node n i ^ j) * f (node n i * u)

theorem reflectedJet_zero_order (n : ℕ) (f : ℝ → ℝ) :
    reflectedJet n 0 f = reflected n f := by
  funext u
  simp [reflectedJet, reflected]

/-- Each weighted jet profile retains all old-side smoothness orders on
the new half-line; the difficulty is matching it to the original profile
across the seam. -/
theorem reflectedJet_contDiffOn (n j : ℕ) (m : ℕ∞ω) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ m f (Set.Iic 0)) :
    ContDiffOn ℝ m (reflectedJet n j f) (Set.Ici 0) := by
  have hterm (i : Fin (n + 1)) :
      ContDiffOn ℝ m
        (fun u : ℝ => (weight n i * node n i ^ j) * f (node n i * u))
        (Set.Ici 0) := by
    have hlin : ContDiffOn ℝ m (fun u : ℝ => node n i * u) (Set.Ici 0) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hcomp := hf.comp hlin (fun u hu => sample_nonpos n i hu)
    simpa only [Function.comp_def] using (contDiffOn_const.mul hcomp)
  have hsum := ContDiffOn.sum
    (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => hterm i)
  convert hsum using 1; rfl

/-- Every reflected derivative profile through the interpolation order
has exactly the original seam value. -/
theorem reflectedJet_zero (n j : ℕ) (hj : j ≤ n) (f : ℝ → ℝ) :
    reflectedJet n j f 0 = f 0 := by
  simp only [reflectedJet, mul_zero]
  calc
    ∑ i : Fin (n + 1), (weight n i * node n i ^ j) * f 0 =
        (∑ i : Fin (n + 1), weight n i * node n i ^ j) * f 0 :=
      (Finset.sum_mul ..).symm
    _ = f 0 := by rw [moment n j hj, one_mul]

/-- The derivative of a reflected jet on the new closed half-line is the
next reflected jet of the old-side derivative. This is the recurrence needed
to propagate normal-jet matching to higher finite orders. -/
theorem derivWithin_reflectedJet (n j : ℕ) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Iic 0))
    {u : ℝ} (hu : 0 ≤ u) :
    derivWithin (reflectedJet n j f) (Set.Ici 0) u =
      reflectedJet n (j + 1) (derivWithin f (Set.Iic 0)) u := by
  have hterm (i : Fin (n + 1)) :
      HasDerivWithinAt
        (fun v : ℝ =>
          (weight n i * node n i ^ j) * f (node n i * v))
        ((weight n i * node n i ^ j) *
          (derivWithin f (Set.Iic 0) (node n i * u) * node n i))
        (Set.Ici 0) u := by
    have hlin : HasDerivAt (fun v : ℝ => node n i * v) (node n i) u := by
      simpa using HasDerivAt.const_mul (node n i) (hasDerivAt_id u)
    have hsource := (hf (node n i * u) (sample_nonpos n i hu)).hasDerivWithinAt
    have hcomp := hsource.comp u hlin.hasDerivWithinAt
      (fun v hv => sample_nonpos n i hv)
    convert HasDerivWithinAt.const_mul (weight n i * node n i ^ j) hcomp using 1; rfl
  have hsum := HasDerivWithinAt.fun_sum
    (u := (Finset.univ : Finset (Fin (n + 1))))
    (fun i _ => hterm i)
  have hderiv : HasDerivWithinAt (reflectedJet n j f)
      (∑ i : Fin (n + 1),
        (weight n i * node n i ^ j) *
          (derivWithin f (Set.Iic 0) (node n i * u) * node n i))
      (Set.Ici 0) u := by
    convert hsum using 1 <;> rfl
  rw [hderiv.derivWithin ((uniqueDiffOn_Ici 0) u hu)]
  unfold reflectedJet
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Every finite normal derivative of a smooth source's reflected side
has an explicit old-side sample formula. The same finite reflection
operator appears at every order, but its seam moments agree with the old
jets only through its chosen interpolation order. -/
theorem iteratedDerivWithin_reflected (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Iic 0)) (k : ℕ) :
    Set.EqOn
      (iteratedDerivWithin k (reflected n f) (Set.Ici 0))
      (reflectedJet n k (iteratedDerivWithin k f (Set.Iic 0)))
      (Set.Ici 0) := by
  induction k with
  | zero =>
      intro u hu
      simp [iteratedDerivWithin_zero, reflectedJet_zero_order]
  | succ k ih =>
      intro u hu
      have hg : DifferentiableOn ℝ
          (iteratedDerivWithin k f (Set.Iic 0)) (Set.Iic 0) :=
        hf.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast ENat.natCast_lt_top k) (uniqueDiffOn_Iic 0)
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      calc
        derivWithin (iteratedDerivWithin k (reflected n f) (Set.Ici 0))
            (Set.Ici 0) u =
          derivWithin
            (reflectedJet n k (iteratedDerivWithin k f (Set.Iic 0)))
            (Set.Ici 0) u := derivWithin_congr ih (ih hu)
        _ = reflectedJet n (k + 1)
            (derivWithin (iteratedDerivWithin k f (Set.Iic 0)) (Set.Iic 0)) u :=
          derivWithin_reflectedJet n k hg hu

/-- One fixed reflection order matches every one-sided normal derivative
through that order at the seam. The same finite operator generally fails
to match derivatives above its order. -/
theorem reflected_seam_jet (n k : ℕ) (hk : k ≤ n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Iic 0)) :
    iteratedDerivWithin k (reflected n f) (Set.Ici 0) 0 =
      iteratedDerivWithin k f (Set.Iic 0) 0 := by
  calc
    iteratedDerivWithin k (reflected n f) (Set.Ici 0) 0 =
        reflectedJet n k (iteratedDerivWithin k f (Set.Iic 0)) 0 :=
      iteratedDerivWithin_reflected n hf k (by simp)
    _ = iteratedDerivWithin k f (Set.Iic 0) 0 :=
      reflectedJet_zero n k hk _

/-- Normal reflection with a tangential parameter left untouched. -/
def reflectedProduct (n : ℕ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin (n + 1), weight n i * φ (node n i * p.1, p.2)

/-- Smoothness on the original product half-collar transfers to the new
product half-collar for any specified order, including `∞`. This is a
two-variable statement and keeps tangential dependence explicit. -/
theorem reflectedProduct_contDiffOn (n : ℕ) (m : ℕ∞ω)
    {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ m φ (Set.Iic (0 : ℝ) ×ˢ Set.univ)) :
    ContDiffOn ℝ m (reflectedProduct n φ)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  have hterm (i : Fin (n + 1)) :
      ContDiffOn ℝ m
        (fun p : ℝ × ℝ => weight n i * φ (node n i * p.1, p.2))
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    have hnormal : ContDiff ℝ m (fun p : ℝ × ℝ => node n i * p.1) :=
      contDiff_const.mul contDiff_fst
    have hmap : ContDiffOn ℝ m
        (fun p : ℝ × ℝ => (node n i * p.1, p.2))
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      (hnormal.prodMk contDiff_snd).contDiffOn
    have hmaps : Set.MapsTo
        (fun p : ℝ × ℝ => (node n i * p.1, p.2))
        (Set.Ici (0 : ℝ) ×ˢ Set.univ)
        (Set.Iic (0 : ℝ) ×ˢ Set.univ) := by
      intro p hp
      exact ⟨sample_nonpos n i hp.1, Set.mem_univ _⟩
    have hcomp := hφ.comp hmap hmaps
    simpa only [Function.comp_def] using (contDiffOn_const.mul hcomp)
  have hsum := ContDiffOn.sum
    (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => hterm i)
  convert hsum using 1; rfl

/-- At the seam the reflected product coefficient has exactly the old
value, with no tangential averaging. -/
theorem reflectedProduct_zero (n : ℕ) (φ : ℝ × ℝ → ℝ) (θ : ℝ) :
    reflectedProduct n φ (0, θ) = φ (0, θ) := by
  simp only [reflectedProduct, mul_zero]
  calc
    ∑ i : Fin (n + 1), weight n i * φ (0, θ) =
        (∑ i : Fin (n + 1), weight n i) * φ (0, θ) :=
      (Finset.sum_mul ..).symm
    _ = φ (0, θ) := by rw [sum_weight, one_mul]

/-- The product-coordinate coefficient obtained by preserving the old
half-collar and reflecting only in the normal variable on the new side. -/
def joinedProduct (n : ℕ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 0 then φ p else reflectedProduct n φ p

theorem joinedProduct_old (n : ℕ) (φ : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p.1 ≤ 0) :
    joinedProduct n φ p = φ p := by simp [joinedProduct, hp]

theorem joinedProduct_new (n : ℕ) (φ : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    joinedProduct n φ p = reflectedProduct n φ p := by
  rcases eq_or_lt_of_le hp with hzero | hpos
  · cases p with
    | mk u θ =>
      dsimp at hzero
      subst u
      simp [joinedProduct, reflectedProduct_zero]
  · simp [joinedProduct, not_le.mpr hpos]

/-- The two-coordinate join is continuous across the entire product
seam when the original coefficient is continuous on its closed old side. -/
theorem joinedProduct_continuous (n : ℕ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Iic (0 : ℝ) ×ˢ Set.univ)) :
    Continuous (joinedProduct n φ) := by
  let L : Set (ℝ × ℝ) := Set.Iic (0 : ℝ) ×ˢ Set.univ
  let R : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  have hR : ContinuousOn (reflectedProduct n φ) R := by
    exact contDiffOn_zero.mp
      (reflectedProduct_contDiffOn n 0 (contDiffOn_zero.mpr hφ))
  have hleft : ContinuousOn (joinedProduct n φ) L :=
    hφ.congr (fun p hp => joinedProduct_old n φ hp.1)
  have hright : ContinuousOn (joinedProduct n φ) R :=
    hR.congr (fun p hp => joinedProduct_new n φ hp.1)
  have hcover : L ∪ R = Set.univ := by
    ext p
    simp only [L, R, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
      iff_true]
    exact le_total p.1 0
  have h := hleft.union_of_isClosed hright
    (isClosed_Iic.prod isClosed_univ) (isClosed_Ici.prod isClosed_univ)
  rw [hcover] at h
  exact continuousOn_univ.mp h

/-- For an order at least one, the reflected side has the same first
derivative at the seam as the original side. -/
theorem reflected_hasDerivWithinAt_zero (n : ℕ) (hn : 1 ≤ n)
    {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Set.Iic 0) 0) :
    HasDerivWithinAt (reflected n f) d (Set.Ici 0) 0 := by
  have hsum : HasDerivWithinAt (reflected n f)
      (∑ i : Fin (n + 1), weight n i * (d * node n i))
      (Set.Ici 0) 0 := by
    apply reflected_hasDerivWithinAt n (d := fun _ => d) (by simp)
    intro i
    simpa using hf
  have hmoment : ∑ i : Fin (n + 1), weight n i * node n i = 1 := by
    simpa using moment n 1 hn
  have hderiv :
      (∑ i : Fin (n + 1), weight n i * (d * node n i)) = d := by
    calc
      (∑ i : Fin (n + 1), weight n i * (d * node n i)) =
          (∑ i : Fin (n + 1), weight n i * node n i) * d := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = d := by rw [hmoment, one_mul]
  rw [hderiv] at hsum
  exact hsum

/-- The finite reflection join is differentiable at the seam whenever the
old side has a one-sided derivative and at least the first moment is matched. -/
theorem joined_hasDerivAt_zero (n : ℕ) (hn : 1 ≤ n)
    {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Set.Iic 0) 0) :
    HasDerivAt (joined n f) d 0 := by
  have hleft : HasDerivWithinAt (joined n f) d (Set.Iic 0) 0 :=
    hf.congr_of_mem (fun u hu => joined_old n f hu) (by simp)
  have hright : HasDerivWithinAt (joined n f) d (Set.Ici 0) 0 :=
    (reflected_hasDerivWithinAt_zero n hn hf).congr_of_mem
      (fun u hu => joined_new n f hu) (by simp)
  have h := hleft.union hright
  rw [Set.Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

/-- The joined finite reflection is differentiable everywhere when the
original function is differentiable on the old closed half-line. -/
theorem joined_differentiable (n : ℕ) (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Iic 0)) :
    Differentiable ℝ (joined n f) := by
  intro u
  rcases lt_trichotomy u 0 with hneg | heq | hpos
  · have hleft : DifferentiableOn ℝ (joined n f) (Set.Iic 0) :=
      hf.congr (fun v hv => joined_old n f hv)
    exact (hleft u hneg.le).differentiableAt (Iic_mem_nhds hneg)
  · subst u
    exact (joined_hasDerivAt_zero n hn
      ((hf 0 (by simp)).hasDerivWithinAt)).differentiableAt
  · have hright : DifferentiableOn ℝ (joined n f) (Set.Ici 0) :=
      (reflected_differentiableOn n hf).congr
        (fun v hv => joined_new n f hv)
    exact (hright u hpos.le).differentiableAt (Ici_mem_nhds hpos)

/-- Generic gluing of a left and a right half-line function. The value at
zero is taken from the left. -/
def splice (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then f u else g u

theorem splice_old (f g : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    splice f g u = f u := by simp [splice, hu]

theorem splice_new (f g : ℝ → ℝ) (h0 : f 0 = g 0)
    {u : ℝ} (hu : 0 ≤ u) : splice f g u = g u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [splice, h0]
  · simp [splice, not_le.mpr hpos]

/-- Matching values and one-sided derivatives make a generic half-line
splice differentiable at its seam. -/
theorem splice_hasDerivAt_zero {f g : ℝ → ℝ} {d : ℝ}
    (h0 : f 0 = g 0)
    (hf : HasDerivWithinAt f d (Set.Iic 0) 0)
    (hg : HasDerivWithinAt g d (Set.Ici 0) 0) :
    HasDerivAt (splice f g) d 0 := by
  have hleft : HasDerivWithinAt (splice f g) d (Set.Iic 0) 0 :=
    hf.congr_of_mem (fun u hu => splice_old f g hu) (by simp)
  have hright : HasDerivWithinAt (splice f g) d (Set.Ici 0) 0 :=
    hg.congr_of_mem (fun u hu => splice_new f g h0 hu) (by simp)
  have h := hleft.union hright
  rw [Set.Iic_union_Ici] at h
  exact hasDerivWithinAt_univ.mp h

/-- A matched `C¹` splice has the expected derivative everywhere,
including at the seam. -/
theorem deriv_splice {f g : ℝ → ℝ}
    (h0 : f 0 = g 0)
    (hf : DifferentiableOn ℝ f (Set.Iic 0))
    (hg : DifferentiableOn ℝ g (Set.Ici 0))
    (h1 : derivWithin f (Set.Iic 0) 0 =
      derivWithin g (Set.Ici 0) 0) :
    deriv (splice f g) =
      splice (derivWithin f (Set.Iic 0))
        (derivWithin g (Set.Ici 0)) := by
  funext u
  rcases lt_trichotomy u 0 with hneg | heq | hpos
  · rw [splice_old _ _ hneg.le]
    calc
      deriv (splice f g) u = derivWithin (splice f g) (Set.Iic 0) u :=
        (derivWithin_of_mem_nhds (Iic_mem_nhds hneg)).symm
      _ = derivWithin f (Set.Iic 0) u :=
        derivWithin_congr (fun v hv => splice_old f g hv)
          (splice_old f g hneg.le)
  · subst u
    simp only [splice_old (derivWithin f (Set.Iic 0))
      (derivWithin g (Set.Ici 0)) le_rfl]
    exact (splice_hasDerivAt_zero h0
      ((hf 0 (by simp)).hasDerivWithinAt)
      (h1 ▸ (hg 0 (by simp)).hasDerivWithinAt)).deriv
  · rw [splice_new _ _ h1 hpos.le]
    calc
      deriv (splice f g) u = derivWithin (splice f g) (Set.Ici 0) u :=
        (derivWithin_of_mem_nhds (Ici_mem_nhds hpos)).symm
      _ = derivWithin g (Set.Ici 0) u :=
        derivWithin_congr (fun v hv => splice_new f g h0 hv)
          (splice_new f g h0 hpos.le)

/-- Matching boundary values glue two continuous closed half-lines into a
continuous function on ℝ. -/
theorem splice_continuous {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Iic 0))
    (hg : ContinuousOn g (Set.Ici 0))
    (h0 : f 0 = g 0) : Continuous (splice f g) := by
  have hleft : ContinuousOn (splice f g) (Set.Iic 0) :=
    hf.congr (fun u hu => splice_old f g hu)
  have hright : ContinuousOn (splice f g) (Set.Ici 0) :=
    hg.congr (fun u hu => splice_new f g h0 hu)
  have h := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici] at h
  exact continuousOn_univ.mp h

/-- Two `C¹` half-line functions with matching values and one-sided
derivatives form a globally `C¹` splice. -/
theorem splice_contDiff_one {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Iic 0))
    (hg : ContDiffOn ℝ 1 g (Set.Ici 0))
    (h0 : f 0 = g 0)
    (h1 : derivWithin f (Set.Iic 0) 0 =
      derivWithin g (Set.Ici 0) 0) :
    ContDiff ℝ 1 (splice f g) := by
  have hfd := hf.differentiableOn_one
  have hgd := hg.differentiableOn_one
  have hdiff : Differentiable ℝ (splice f g) := by
    intro u
    rcases lt_trichotomy u 0 with hneg | heq | hpos
    · have hleft : DifferentiableOn ℝ (splice f g) (Set.Iic 0) :=
        hfd.congr (fun v hv => splice_old f g hv)
      exact (hleft u hneg.le).differentiableAt (Iic_mem_nhds hneg)
    · subst u
      exact (splice_hasDerivAt_zero h0
        ((hfd 0 (by simp)).hasDerivWithinAt)
        (h1 ▸ (hgd 0 (by simp)).hasDerivWithinAt)).differentiableAt
    · have hright : DifferentiableOn ℝ (splice f g) (Set.Ici 0) :=
        hgd.congr (fun v hv => splice_new f g h0 hv)
      exact (hright u hpos.le).differentiableAt (Ici_mem_nhds hpos)
  have hderiv := deriv_splice h0 hfd hgd h1
  have hleft : ContinuousOn (deriv (splice f g)) (Set.Iic 0) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).congr
      (fun u hu => by rw [hderiv]; exact splice_old _ _ hu)
  have hright : ContinuousOn (deriv (splice f g)) (Set.Ici 0) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).congr
      (fun u hu => by rw [hderiv]; exact splice_new _ _ h1 hu)
  have hcontinuous : Continuous (deriv (splice f g)) := by
    have h := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
    rw [Set.Iic_union_Ici] at h
    exact continuousOn_univ.mp h
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, hcontinuous⟩

/-- Closed half-line functions of class `C^N` splice to a globally `C^N`
function when their one-sided jets agree at every order through `N`. -/
theorem splice_contDiff_nat (N : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ N f (Set.Iic 0))
    (hg : ContDiffOn ℝ N g (Set.Ici 0))
    (hjets : ∀ k ≤ N,
      iteratedDerivWithin k f (Set.Iic 0) 0 =
        iteratedDerivWithin k g (Set.Ici 0) 0) :
    ContDiff ℝ N (splice f g) := by
  induction N generalizing f g with
  | zero =>
      have h0 : f 0 = g 0 := by
        simpa using hjets 0 (Nat.zero_le 0)
      exact contDiff_zero.mpr
        (splice_continuous hf.continuousOn hg.continuousOn h0)
  | succ N ih =>
      have hf1 : ContDiffOn ℝ 1 f (Set.Iic 0) := hf.of_le (by norm_cast; omega)
      have hg1 : ContDiffOn ℝ 1 g (Set.Ici 0) := hg.of_le (by norm_cast; omega)
      have h0 : f 0 = g 0 := by
        simpa using hjets 0 (Nat.zero_le (N + 1))
      have h1 : derivWithin f (Set.Iic 0) 0 =
          derivWithin g (Set.Ici 0) 0 := by
        simpa using hjets 1 (Nat.succ_le_succ (Nat.zero_le N))
      have hf' : ContDiffOn ℝ N (derivWithin f (Set.Iic 0)) (Set.Iic 0) :=
        hf.derivWithin (uniqueDiffOn_Iic 0) (by norm_cast)
      have hg' : ContDiffOn ℝ N (derivWithin g (Set.Ici 0)) (Set.Ici 0) :=
        hg.derivWithin (uniqueDiffOn_Ici 0) (by norm_cast)
      have hjets' : ∀ k ≤ N,
          iteratedDerivWithin k (derivWithin f (Set.Iic 0)) (Set.Iic 0) 0 =
            iteratedDerivWithin k (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 := by
        intro k hk
        simpa only [iteratedDerivWithin_succ'] using
          hjets (k + 1) (Nat.succ_le_succ hk)
      have hderiv := deriv_splice h0 hf1.differentiableOn_one
        hg1.differentiableOn_one h1
      have hnext : ContDiff ℝ N (deriv (splice f g)) := by
        rw [hderiv]
        exact ih hf' hg' hjets'
      have hC1 := splice_contDiff_one hf1 hg1 h0 h1
      have hsucc : ContDiff ℝ ((N : ℕ∞ω) + 1) (splice f g) :=
        contDiff_succ_iff_deriv.mpr
          ⟨hC1.differentiable (by norm_num), (by simp), hnext⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hsucc

/-- The reflection of order `n` is an actual `C^n` extension of arbitrary
old-side smooth data in one normal variable. This is a finite-order result:
the extension operator itself depends on `n`. -/
theorem joined_contDiff_order (n : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Iic 0)) :
    ContDiff ℝ n (joined n f) := by
  have hfN : ContDiffOn ℝ n f (Set.Iic 0) := hf.of_le (by norm_cast; exact le_top)
  have hgN : ContDiffOn ℝ n (reflected n f) (Set.Ici 0) :=
    reflected_contDiffOn n n hfN
  have hjets : ∀ k ≤ n,
      iteratedDerivWithin k f (Set.Iic 0) 0 =
        iteratedDerivWithin k (reflected n f) (Set.Ici 0) 0 := by
    intro k hk
    exact (reflected_seam_jet n k hk hf).symm
  have h := splice_contDiff_nat n hfN hgN hjets
  convert h using 1; rfl

/-- `C¹` data on the old closed half-line have a genuinely `C¹` finite
reflection join on all of ℝ. The first moment forces the one-sided
derivatives to agree at the seam. -/
theorem joined_contDiff_one (n : ℕ) (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Iic 0)) :
    ContDiff ℝ 1 (joined n f) := by
  have hfd : DifferentiableOn ℝ f (Set.Iic 0) := hf.differentiableOn_one
  have hfd₀ : HasDerivWithinAt f (derivWithin f (Set.Iic 0) 0) (Set.Iic 0) 0 :=
    (hfd 0 (by simp)).hasDerivWithinAt
  have hleftEq : Set.EqOn (deriv (joined n f))
      (derivWithin f (Set.Iic 0)) (Set.Iic 0) := by
    intro u hu
    change u ≤ 0 at hu
    rcases lt_or_eq_of_le hu with hneg | rfl
    · calc
        deriv (joined n f) u = derivWithin (joined n f) (Set.Iic 0) u :=
          (derivWithin_of_mem_nhds (Iic_mem_nhds hneg)).symm
        _ = derivWithin f (Set.Iic 0) u :=
          derivWithin_congr (fun v hv => joined_old n f hv) (joined_old n f hu)
    · exact (joined_hasDerivAt_zero n hn hfd₀).deriv
  have hrightEq : Set.EqOn (deriv (joined n f))
      (derivWithin (reflected n f) (Set.Ici 0)) (Set.Ici 0) := by
    intro u hu
    change 0 ≤ u at hu
    rcases eq_or_lt_of_le hu with rfl | hpos
    · have hJ := (joined_hasDerivAt_zero n hn hfd₀).deriv
      have hR := (reflected_hasDerivWithinAt_zero n hn hfd₀).derivWithin
        ((uniqueDiffOn_Ici 0) 0 (by simp))
      exact hJ.trans hR.symm
    · calc
        deriv (joined n f) u = derivWithin (joined n f) (Set.Ici 0) u :=
          (derivWithin_of_mem_nhds (Ici_mem_nhds hpos)).symm
        _ = derivWithin (reflected n f) (Set.Ici 0) u :=
          derivWithin_congr (fun v hv => joined_new n f hv) (joined_new n f hu)
  have hleft : ContinuousOn (deriv (joined n f)) (Set.Iic 0) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).congr hleftEq
  have hright : ContinuousOn (deriv (joined n f)) (Set.Ici 0) :=
    ((reflected_contDiffOn_one n hf).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) (by norm_num)).congr hrightEq
  have hcontinuous : Continuous (deriv (joined n f)) := by
    have h := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
    rw [Set.Iic_union_Ici] at h
    exact continuousOn_univ.mp h
  exact contDiff_one_iff_deriv.mpr ⟨joined_differentiable n hn hfd, hcontinuous⟩

/-- Each fixed tangential fiber of the product construction is genuinely
`C¹` across the seam. Joint `C¹` regularity is a further obligation. -/
theorem joinedProduct_normalFiber_contDiff_one (n : ℕ) (hn : 1 ≤ n)
    {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Iic (0 : ℝ) ×ˢ Set.univ))
    (θ : ℝ) :
    ContDiff ℝ 1 (fun u : ℝ => joinedProduct n φ (u, θ)) := by
  have hline : ContDiffOn ℝ 1 (fun u : ℝ => φ (u, θ)) (Set.Iic 0) := by
    have hmap : ContDiffOn ℝ 1 (fun u : ℝ => (u, θ)) (Set.Iic 0) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hmaps : Set.MapsTo (fun u : ℝ => (u, θ))
        (Set.Iic 0) (Set.Iic (0 : ℝ) ×ˢ Set.univ) := by
      intro u hu
      exact ⟨hu, Set.mem_univ _⟩
    simpa only [Function.comp_def] using hφ.comp hmap hmaps
  have heq : (fun u : ℝ => joinedProduct n φ (u, θ)) =
      joined n (fun u : ℝ => φ (u, θ)) := by
    funext u
    rfl
  rw [heq]
  exact joined_contDiff_one n hn hline

/-- For every fixed tangential coordinate, the product reflection of
order `n` gives a `C^n` normal extension of smooth old-side data. Joint
mixed-derivative regularity remains separate. -/
theorem joinedProduct_normalFiber_contDiff_order (n : ℕ)
    {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Iic (0 : ℝ) ×ˢ Set.univ))
    (θ : ℝ) :
    ContDiff ℝ n (fun u : ℝ => joinedProduct n φ (u, θ)) := by
  have hline : ContDiffOn ℝ ∞ (fun u : ℝ => φ (u, θ)) (Set.Iic 0) := by
    have hmap : ContDiffOn ℝ ∞ (fun u : ℝ => (u, θ)) (Set.Iic 0) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hmaps : Set.MapsTo (fun u : ℝ => (u, θ))
        (Set.Iic 0) (Set.Iic (0 : ℝ) ×ˢ Set.univ) := by
      intro u hu
      exact ⟨hu, Set.mem_univ _⟩
    simpa only [Function.comp_def] using hφ.comp hmap hmaps
  have heq : (fun u : ℝ => joinedProduct n φ (u, θ)) =
      joined n (fun u : ℝ => φ (u, θ)) := by
    funext u
    rfl
  rw [heq]
  exact joined_contDiff_order n hline

/-- The normal `k`-jet traces on the old and reflected product sides
agree as entire functions of the tangential coordinate, for `k ≤ n`. -/
theorem reflectedProduct_normalJetTrace (n k : ℕ) (hk : k ≤ n)
    {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Iic (0 : ℝ) ×ˢ Set.univ)) :
    (fun θ : ℝ =>
      iteratedDerivWithin k
        (fun u : ℝ => reflectedProduct n φ (u, θ)) (Set.Ici 0) 0) =
    (fun θ : ℝ =>
      iteratedDerivWithin k
        (fun u : ℝ => φ (u, θ)) (Set.Iic 0) 0) := by
  funext θ
  have hline : ContDiffOn ℝ ∞ (fun u : ℝ => φ (u, θ)) (Set.Iic 0) := by
    have hmap : ContDiffOn ℝ ∞ (fun u : ℝ => (u, θ)) (Set.Iic 0) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hmaps : Set.MapsTo (fun u : ℝ => (u, θ))
        (Set.Iic 0) (Set.Iic (0 : ℝ) ×ˢ Set.univ) := by
      intro u hu
      exact ⟨hu, Set.mem_univ _⟩
    simpa only [Function.comp_def] using hφ.comp hmap hmaps
  have heq : (fun u : ℝ => reflectedProduct n φ (u, θ)) =
      reflected n (fun u : ℝ => φ (u, θ)) := by
    funext u
    rfl
  rw [heq]
  exact reflected_seam_jet n k hk hline

/-- Consequently every tangential derivative of each matched normal
jet trace is equal. This is a trace identity, not yet joint `C^n` gluing. -/
theorem reflectedProduct_mixedJetTrace (n k j : ℕ) (hk : k ≤ n)
    {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (Set.Iic (0 : ℝ) ×ˢ Set.univ))
    (θ : ℝ) :
    iteratedDeriv j
      (fun η : ℝ => iteratedDerivWithin k
        (fun u : ℝ => reflectedProduct n φ (u, η)) (Set.Ici 0) 0) θ =
    iteratedDeriv j
      (fun η : ℝ => iteratedDerivWithin k
        (fun u : ℝ => φ (u, η)) (Set.Iic 0) 0) θ := by
  rw [reflectedProduct_normalJetTrace n k hk hφ]

/-- A polynomial normal profile with coefficients indexed by the finite
jet order. -/
def jetPolynomial (n : ℕ) (a : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), a k * u ^ (k : ℕ)

/-- Reflection reproduces the complete finite normal polynomial profile,
not merely each monomial separately. -/
theorem reflected_jetPolynomial (n : ℕ) (a : Fin (n + 1) → ℝ) (u : ℝ) :
    reflected n (jetPolynomial n a) u = jetPolynomial n a u := by
  unfold reflected jetPolynomial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin (n + 1), ∑ i : Fin (n + 1),
        weight n i * (a k * (node n i * u) ^ (k : ℕ)) =
      ∑ k : Fin (n + 1), a k *
        ∑ i : Fin (n + 1), weight n i * (node n i * u) ^ (k : ℕ) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = ∑ k : Fin (n + 1), a k * u ^ (k : ℕ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [scaled_moment n k (Nat.le_of_lt_succ k.isLt) u]

end SteklovLean.SmoothHalfLineReflectionMoments

/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.moment
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.scaled_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.scaled_moment
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflected_jetPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflected_jetPolynomial
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joined_continuousAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joined_continuousAt_zero
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joined_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joined_hasDerivAt_zero
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflected_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflected_hasDerivWithinAt
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joined_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joined_differentiable
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joined_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joined_contDiff_one
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflected_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflected_contDiffOn
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflectedProduct_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflectedProduct_contDiffOn
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_normalFiber_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_normalFiber_contDiff_one
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.derivWithin_reflectedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.derivWithin_reflectedJet
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.iteratedDerivWithin_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.iteratedDerivWithin_reflected
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflected_seam_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflected_seam_jet
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.splice_contDiff_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.splice_contDiff_nat
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joined_contDiff_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joined_contDiff_order
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_normalFiber_contDiff_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_normalFiber_contDiff_order
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.joinedProduct_continuous
/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.reflectedProduct_mixedJetTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.reflectedProduct_mixedJetTrace

/-- info: 'SteklovLean.SmoothHalfLineReflectionMoments.polynomial_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothHalfLineReflectionMoments.polynomial_moment
