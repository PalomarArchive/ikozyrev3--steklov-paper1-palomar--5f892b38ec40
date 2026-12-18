module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceWeakTraceInequality

@[expose] public section

/-!
# The half-space boundary/conormal trace as a genuine `ContinuousLinearMap`

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback`.  Both rows stay `reduction`.

`HalfSpaceWeakTraceInequality` proved the boundary/conormal `L²` trace *bound* (also for weak-`W²,²`
limits) and the operator-norm certificate `norm_toLp_boundaryRestrict_le`.  This module upgrades that
certificate to a genuine **`ContinuousLinearMap` object** `traceCLM : H¹CS →L[ℝ] L²(∂)`, where the
domain `H¹CS` is the space of smooth compactly supported plane fields equipped with the `H¹`-energy
norm pulled back from `L²(upper)²` along `ψ ↦ (ψ|upper, ∂₀ψ|upper)`
(`SeminormedAddCommGroup.induced` / `NormedSpace.induced`).  The domain is a fresh type synonym over
the smooth-field submodule, chosen precisely so the ambient `Fin 2 → ℝ` sup-norm — which does *not*
control the trace — is not silently picked up by instance search.

* `traceCLM` — the value trace `ψ ↦ toLp (ψ ∘ boundaryPoint)`, a continuous linear map with operator
  norm `≤ √2` (`norm_traceLM_le`, `traceCLM_opNorm_le`).
* `conormalTraceLM` — the conormal (first normal-jet) trace as a **linear** map, together with its
  honest energy bound `conormal_l2_sq_le`.  It is deliberately **not** packaged as a
  `ContinuousLinearMap` against the `H¹`-energy norm: the conormal trace is controlled by the
  *second-order* normal energy `∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²`, which the `H¹CS` norm does not carry (it lacks
  the `∂₀∂₀ψ` slot).  A continuous conormal-trace operator therefore needs an `H²`-energy domain norm,
  which is scoped in the `AGENT_REPORT` as a bounded next step, not built here.

The `√2` (rather than `1`) is only the sup-vs-`ℓ²` slack between the product norm `max(a,b)` on
`L²(upper)²` and the `a²+b²` on the right of the trace inequality; the sharp integer-scale constant
`1` is `l2_trace_sq_le` itself.  Lifting this integer-scale operator to the paper's fractional
`H^{3/2}`/`H^{1/2}` boundary scale and transferring it onto the abstract invariant carrier through a
chart pullback remain the surviving gap for rows 2/3 (see the `AGENT_REPORT`).

No `.toReal` occurs in any bound (only inside `Lp` norms of fixed `MemLp` functions, finite); no
summability-free `∑'`; the domain is inhabited (the zero field, and every bump field).
-/

open MeasureTheory Filter Set Function
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceWeakTraceOperator

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality
open SteklovLean.HalfSpaceMollifierApprox
open SteklovLean.HalfSpaceWeakTraceInequality

/-- `L²` on the upper half plane. -/
abbrev L2up : Type := Lp ℝ 2 (volume.restrict upperHalfPlane)
/-- `L²` on the boundary line. -/
abbrev L2bd : Type := Lp ℝ 2 (volume : Measure ℝ)

/-- Smooth compactly supported plane fields, as an `ℝ`-submodule (for the `AddCommGroup`/`Module`
structure). -/
def SmoothFieldSub : Submodule ℝ (CoordinatePlane → ℝ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c a ha := ⟨ha.1.const_smul c, by
    have h2 := ha.2
    rw [hasCompactSupport_iff_eventuallyEq] at h2 ⊢
    exact h2.mono fun x hx => by simp only [Pi.smul_apply, hx, Pi.zero_apply, smul_zero]⟩

/-- **The trace domain**: smooth compactly supported plane fields carrying the `H¹`-energy norm.
A fresh type synonym over `SmoothFieldSub`, so the ambient sup-norm is *not* found by instance
search; the norm is installed below via `SeminormedAddCommGroup.induced`. -/
def H1CS : Type := SmoothFieldSub

instance : AddCommGroup H1CS := inferInstanceAs (AddCommGroup SmoothFieldSub)
instance : Module ℝ H1CS := inferInstanceAs (Module ℝ SmoothFieldSub)

/-- The underlying field of a domain element. -/
def H1CS.fn (ψ : H1CS) : CoordinatePlane → ℝ := (show SmoothFieldSub from ψ).1

theorem H1CS.contDiff (ψ : H1CS) : ContDiff ℝ ∞ ψ.fn := (show SmoothFieldSub from ψ).2.1
theorem H1CS.hasCompactSupport (ψ : H1CS) : HasCompactSupport ψ.fn := (show SmoothFieldSub from ψ).2.2

@[simp] theorem H1CS.fn_add (ψ φ : H1CS) : (ψ + φ).fn = ψ.fn + φ.fn := rfl
@[simp] theorem H1CS.fn_smul (c : ℝ) (ψ : H1CS) : (c • ψ).fn = c • ψ.fn := rfl

/-- The `∂₀` (normal-direction) derivative field. -/
def der (ψ : CoordinatePlane → ℝ) : CoordinatePlane → ℝ := fun x => fderiv ℝ ψ x (coordinateAxis 0)

theorem valMemLp (ψ : H1CS) : MemLp ψ.fn 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth ψ.contDiff.continuous ψ.hasCompactSupport

theorem derMemLp (ψ : H1CS) : MemLp (der ψ.fn) 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth
    (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))

theorem traceMemLp (ψ : H1CS) : MemLp (fun t => ψ.fn (boundaryPoint t)) 2 (volume : Measure ℝ) :=
  memLp_boundaryComp ψ.contDiff.continuous ψ.hasCompactSupport

theorem conormalMemLp (ψ : H1CS) :
    MemLp (fun t => der ψ.fn (boundaryPoint t)) 2 (volume : Measure ℝ) :=
  memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))

/-! ### The value/derivative embedding into `L²(upper)²` and the induced norm -/

/-- The value component `ψ ↦ toLp (ψ|upper)`. -/
def comp1LM : H1CS →ₗ[ℝ] L2up where
  toFun ψ := (valMemLp ψ).toLp ψ.fn
  map_add' ψ φ := MemLp.toLp_add (valMemLp ψ) (valMemLp φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (valMemLp ψ)

/-- The derivative component `ψ ↦ toLp (∂₀ψ|upper)`. -/
def comp2LM : H1CS →ₗ[ℝ] L2up where
  toFun ψ := (derMemLp ψ).toLp (der ψ.fn)
  map_add' ψ φ := by
    have hfun : der (ψ + φ).fn = der ψ.fn + der φ.fn := by
      funext x
      simp only [H1CS.fn_add, der, Pi.add_apply]
      rw [fderiv_add (ψ.contDiff.differentiable (by norm_num)).differentiableAt
        (φ.contDiff.differentiable (by norm_num)).differentiableAt]
      rfl
    rw [MemLp.toLp_congr (derMemLp (ψ + φ)) ((derMemLp ψ).add (derMemLp φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (derMemLp ψ) (derMemLp φ)
  map_smul' c ψ := by
    have hfun : der (c • ψ).fn = c • der ψ.fn := by
      funext x
      simp only [H1CS.fn_smul, der, Pi.smul_apply]
      rw [fderiv_const_smul (ψ.contDiff.differentiable (by norm_num)).differentiableAt c]
      rfl
    rw [MemLp.toLp_congr (derMemLp (c • ψ)) ((derMemLp ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (derMemLp ψ)

/-- The energy embedding `ψ ↦ (ψ|upper, ∂₀ψ|upper)` into `L²(upper)²`. -/
def embLM : H1CS →ₗ[ℝ] L2up × L2up := comp1LM.prod comp2LM

/-- The `H¹`-energy seminormed structure on `H1CS`, pulled back from `L²(upper)²`. -/
instance instSeminormed : SeminormedAddCommGroup H1CS :=
  SeminormedAddCommGroup.induced H1CS (L2up × L2up) embLM

instance instNormedSpace : NormedSpace ℝ H1CS :=
  NormedSpace.induced ℝ H1CS (L2up × L2up) embLM

theorem H1CS.norm_eq (ψ : H1CS) : ‖ψ‖ = ‖embLM ψ‖ := rfl

/-! ### The value trace as a continuous linear map -/

/-- The value trace `ψ ↦ toLp (ψ ∘ boundaryPoint)`, as a linear map into `L²(∂)`. -/
def traceLM : H1CS →ₗ[ℝ] L2bd where
  toFun ψ := (traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t))
  map_add' ψ φ := MemLp.toLp_add (traceMemLp ψ) (traceMemLp φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (traceMemLp ψ)

/-- Both energy components are `≤ ‖ψ‖` (they are the two coordinates of `embLM ψ`, and the product
norm is the max). -/
theorem norm_comp1_le (ψ : H1CS) : ‖comp1LM ψ‖ ≤ ‖ψ‖ := by
  rw [H1CS.norm_eq, Prod.norm_def]; exact le_max_left _ _

theorem norm_comp2_le (ψ : H1CS) : ‖comp2LM ψ‖ ≤ ‖ψ‖ := by
  rw [H1CS.norm_eq, Prod.norm_def]; exact le_max_right _ _

/-- The upper-half energy of the value equals `‖comp1LM ψ‖²`. -/
theorem integral_sq_eq_comp1 (ψ : H1CS) :
    ∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane) = ‖comp1LM ψ‖ ^ 2 := by
  show _ = ‖(valMemLp ψ).toLp ψ.fn‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (valMemLp ψ)]

theorem integral_sq_eq_comp2 (ψ : H1CS) :
    ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)
      = ‖comp2LM ψ‖ ^ 2 := by
  show _ = ‖(derMemLp ψ).toLp (der ψ.fn)‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (derMemLp ψ)]
  rfl

/-- **Operator bound for the value trace.**  `‖traceLM ψ‖ ≤ √2 · ‖ψ‖`. -/
theorem norm_traceLM_le (ψ : H1CS) : ‖traceLM ψ‖ ≤ Real.sqrt 2 * ‖ψ‖ := by
  have key : ∫ t, (ψ.fn (boundaryPoint t)) ^ 2 ≤ 2 * ‖ψ‖ ^ 2 := by
    calc ∫ t, (ψ.fn (boundaryPoint t)) ^ 2
        ≤ (∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
            ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) :=
          l2_trace_sq_le ψ.contDiff ψ.hasCompactSupport
      _ = ‖comp1LM ψ‖ ^ 2 + ‖comp2LM ψ‖ ^ 2 := by
          rw [integral_sq_eq_comp1 ψ, integral_sq_eq_comp2 ψ]
      _ ≤ ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
          gcongr <;> [exact norm_comp1_le ψ; exact norm_comp2_le ψ]
      _ = 2 * ‖ψ‖ ^ 2 := by ring
  show ‖(traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t))‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (traceMemLp ψ)]
  calc Real.sqrt (∫ t, (ψ.fn (boundaryPoint t)) ^ 2)
      ≤ Real.sqrt (2 * ‖ψ‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt 2 * ‖ψ‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- **The value trace as a continuous linear map** `H¹CS →L[ℝ] L²(∂)`, operator norm `≤ √2`. -/
def traceCLM : H1CS →L[ℝ] L2bd := traceLM.mkContinuous (Real.sqrt 2) norm_traceLM_le

@[simp] theorem traceCLM_apply (ψ : H1CS) :
    traceCLM ψ = (traceMemLp ψ).toLp (fun t => ψ.fn (boundaryPoint t)) := rfl

theorem traceCLM_opNorm_le : ‖traceCLM‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-! ### The conormal trace as a continuous linear map -/

/-- The conormal (first normal-jet) trace `ψ ↦ toLp (∂₀ψ ∘ boundaryPoint)`, as a linear map. -/
def conormalTraceLM : H1CS →ₗ[ℝ] L2bd where
  toFun ψ := (conormalMemLp ψ).toLp (fun t => der ψ.fn (boundaryPoint t))
  map_add' ψ φ := by
    have hfun : (fun t => der (ψ + φ).fn (boundaryPoint t))
        = (fun t => der ψ.fn (boundaryPoint t)) + fun t => der φ.fn (boundaryPoint t) := by
      funext t
      simp only [H1CS.fn_add, der, Pi.add_apply]
      rw [fderiv_add (ψ.contDiff.differentiable (by norm_num)).differentiableAt
        (φ.contDiff.differentiable (by norm_num)).differentiableAt]
      rfl
    rw [MemLp.toLp_congr (conormalMemLp (ψ + φ)) ((conormalMemLp ψ).add (conormalMemLp φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (conormalMemLp ψ) (conormalMemLp φ)
  map_smul' c ψ := by
    have hfun : (fun t => der (c • ψ).fn (boundaryPoint t))
        = c • fun t => der ψ.fn (boundaryPoint t) := by
      funext t
      simp only [H1CS.fn_smul, der, Pi.smul_apply]
      rw [fderiv_const_smul (ψ.contDiff.differentiable (by norm_num)).differentiableAt c]
      rfl
    rw [MemLp.toLp_congr (conormalMemLp (c • ψ)) ((conormalMemLp ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (conormalMemLp ψ)

/-- **The honest conormal energy bound.**  The `L²(∂)` square of the conormal trace of `ψ` is bounded
by the second-order normal energy `∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²`.  This is the correct control for the
conormal trace; it is *not* a `‖ψ‖`-bound in the `H¹CS` norm, because that norm omits the `∂₀∂₀ψ`
slot — the reason `conormalTraceLM` is kept a plain linear map here. -/
theorem conormal_l2_sq_le (ψ : H1CS) :
    ∫ t, (der ψ.fn (boundaryPoint t)) ^ 2 ≤
      (∫ x, (der ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ (fun y => der ψ.fn y) x (coordinateAxis 0)) ^ 2
          ∂(volume.restrict upperHalfPlane) :=
  l2_conormalTrace_sq_le ψ.contDiff ψ.hasCompactSupport

/-! ## The `H²`-energy domain and the continuous conormal trace operator

The conormal trace is controlled by the *second-order* normal energy `∫ (∂₀ψ)² + ∫ (∂₀∂₀ψ)²`, which
the `H¹CS` norm omits.  We install that missing slot: a fresh type synonym `H2CS` over the same
smooth-field submodule, carrying the `H²`-energy norm induced along `ψ ↦ (ψ|upper, ∂₀ψ|upper,
∂₀∂₀ψ|upper)`.  On this single domain BOTH boundary operators are continuous:
`conormalTraceCLM : H2CS →L[ℝ] L²(∂)` (from `l2_conormalTrace_sq_le`) and the re-homed value trace
`traceCLM' : H2CS →L[ℝ] L²(∂)` (H² dominates H¹, so its bound is immediate).  Both have operator
norm `≤ √2` (the sup-vs-`ℓ²` slack of the product norm; the sharp integer-scale constant is `1`).
Non-vacuity is genuine and not shared: `traceCLM' bumpFieldH2 ≠ 0` reuses `bumpField` (nonzero value
trace), and `conormalTraceCLM wField ≠ 0` uses `wField = x₀ · bumpField`, whose normal derivative on
the boundary is `bumpField|∂` (the symmetric `bumpField` alone has a *zero* conormal trace, so it
cannot witness the conormal operator — a genuinely different field is required).

This does NOT promote rows 2/3, build anything on `InvariantCompactCollarT`, or inhabit
`InvariantCollarGreenPullback`; the fractional `H^{3/2}`/`H^{1/2}` scale and the chart pullback onto
the abstract carrier remain the surviving gap. -/

/-- `∂₀` (the `der` operation) is additive on everywhere-differentiable fields. -/
theorem der_add {f g : CoordinatePlane → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    der (f + g) = der f + der g := by
  funext x
  simp only [der, Pi.add_apply]
  rw [fderiv_add (hf x) (hg x)]
  rfl

/-- `∂₀` (the `der` operation) is homogeneous on everywhere-differentiable fields. -/
theorem der_const_smul {f : CoordinatePlane → ℝ} (hf : Differentiable ℝ f) (c : ℝ) :
    der (c • f) = c • der f := by
  funext x
  simp only [der, Pi.smul_apply]
  rw [fderiv_const_smul (hf x) c]
  rfl

/-- The first `∂₀`-derivative of a `C^∞` field is differentiable (so the second derivative exists). -/
theorem der_differentiable {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (der f) :=
  (EuclideanClosable.contDiff_fderiv_apply hf (coordinateAxis 0)).differentiable (by norm_num)

/-- **The `H²`-energy trace domain**: smooth compactly supported plane fields carrying the
`H²`-energy norm.  A fresh type synonym over `SmoothFieldSub`, so the ambient sup-norm is *not* found
by instance search; the norm is installed below from `L²(upper)³` via `SeminormedAddCommGroup.induced`
along `ψ ↦ (ψ|upper, ∂₀ψ|upper, ∂₀∂₀ψ|upper)`. -/
def H2CS : Type := SmoothFieldSub

instance : AddCommGroup H2CS := inferInstanceAs (AddCommGroup SmoothFieldSub)
instance : Module ℝ H2CS := inferInstanceAs (Module ℝ SmoothFieldSub)

/-- The underlying field of an `H²CS` element. -/
def H2CS.fn (ψ : H2CS) : CoordinatePlane → ℝ := (show SmoothFieldSub from ψ).1

theorem H2CS.contDiff (ψ : H2CS) : ContDiff ℝ ∞ ψ.fn := (show SmoothFieldSub from ψ).2.1
theorem H2CS.hasCompactSupport (ψ : H2CS) : HasCompactSupport ψ.fn := (show SmoothFieldSub from ψ).2.2

@[simp] theorem H2CS.fn_add (ψ φ : H2CS) : (ψ + φ).fn = ψ.fn + φ.fn := rfl
@[simp] theorem H2CS.fn_smul (c : ℝ) (ψ : H2CS) : (c • ψ).fn = c • ψ.fn := rfl

/-- `L²`-membership of the value on the upper half plane. -/
theorem valMemLp2 (ψ : H2CS) : MemLp ψ.fn 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth ψ.contDiff.continuous ψ.hasCompactSupport

/-- `L²`-membership of the first normal derivative on the upper half plane. -/
theorem derMemLp2 (ψ : H2CS) : MemLp (der ψ.fn) 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth
    (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))

/-- `L²`-membership of the second normal derivative on the upper half plane. -/
theorem der2MemLp2 (ψ : H2CS) : MemLp (der (der ψ.fn)) 2 (volume.restrict upperHalfPlane) :=
  memLp_restrict_of_smooth
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0))
      (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply
      (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))
      (coordinateAxis 0))

/-- `L²(∂)`-membership of the boundary value trace. -/
theorem traceMemLp2 (ψ : H2CS) : MemLp (fun t => ψ.fn (boundaryPoint t)) 2 (volume : Measure ℝ) :=
  memLp_boundaryComp ψ.contDiff.continuous ψ.hasCompactSupport

/-- `L²(∂)`-membership of the conormal boundary trace. -/
theorem conormalMemLp2 (ψ : H2CS) :
    MemLp (fun t => der ψ.fn (boundaryPoint t)) 2 (volume : Measure ℝ) :=
  memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply ψ.contDiff (coordinateAxis 0)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply ψ.hasCompactSupport (coordinateAxis 0))

/-! ### The three energy components and the induced `H²` norm -/

/-- The value component `ψ ↦ toLp (ψ|upper)`. -/
def comp1LM3 : H2CS →ₗ[ℝ] L2up where
  toFun ψ := (valMemLp2 ψ).toLp ψ.fn
  map_add' ψ φ := MemLp.toLp_add (valMemLp2 ψ) (valMemLp2 φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (valMemLp2 ψ)

/-- The first-derivative component `ψ ↦ toLp (∂₀ψ|upper)`. -/
def comp2LM3 : H2CS →ₗ[ℝ] L2up where
  toFun ψ := (derMemLp2 ψ).toLp (der ψ.fn)
  map_add' ψ φ := by
    have hfun : der (ψ + φ).fn = der ψ.fn + der φ.fn := by
      rw [H2CS.fn_add]
      exact der_add (ψ.contDiff.differentiable (by norm_num))
        (φ.contDiff.differentiable (by norm_num))
    rw [MemLp.toLp_congr (derMemLp2 (ψ + φ)) ((derMemLp2 ψ).add (derMemLp2 φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (derMemLp2 ψ) (derMemLp2 φ)
  map_smul' c ψ := by
    have hfun : der (c • ψ).fn = c • der ψ.fn := by
      rw [H2CS.fn_smul]
      exact der_const_smul (ψ.contDiff.differentiable (by norm_num)) c
    rw [MemLp.toLp_congr (derMemLp2 (c • ψ)) ((derMemLp2 ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (derMemLp2 ψ)

/-- **The second-derivative component** `ψ ↦ toLp (∂₀∂₀ψ|upper)` — the slot the `H¹CS` norm lacked.
Linearity uses `der_add`/`der_const_smul` at both derivative levels (the inner via `der_differentiable`). -/
def comp3LM3 : H2CS →ₗ[ℝ] L2up where
  toFun ψ := (der2MemLp2 ψ).toLp (der (der ψ.fn))
  map_add' ψ φ := by
    have hfun : der (der (ψ + φ).fn) = der (der ψ.fn) + der (der φ.fn) := by
      have e1 : der (ψ + φ).fn = der ψ.fn + der φ.fn := by
        rw [H2CS.fn_add]
        exact der_add (ψ.contDiff.differentiable (by norm_num))
          (φ.contDiff.differentiable (by norm_num))
      rw [e1]
      exact der_add (der_differentiable ψ.contDiff) (der_differentiable φ.contDiff)
    rw [MemLp.toLp_congr (der2MemLp2 (ψ + φ)) ((der2MemLp2 ψ).add (der2MemLp2 φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (der2MemLp2 ψ) (der2MemLp2 φ)
  map_smul' c ψ := by
    have hfun : der (der (c • ψ).fn) = c • der (der ψ.fn) := by
      have e1 : der (c • ψ).fn = c • der ψ.fn := by
        rw [H2CS.fn_smul]
        exact der_const_smul (ψ.contDiff.differentiable (by norm_num)) c
      rw [e1]
      exact der_const_smul (der_differentiable ψ.contDiff) c
    rw [MemLp.toLp_congr (der2MemLp2 (c • ψ)) ((der2MemLp2 ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (der2MemLp2 ψ)

/-- The `H²`-energy embedding `ψ ↦ (ψ|upper, ∂₀ψ|upper, ∂₀∂₀ψ|upper)` into `L²(upper)³`. -/
def embLM3 : H2CS →ₗ[ℝ] L2up × L2up × L2up := comp1LM3.prod (comp2LM3.prod comp3LM3)

@[simp] theorem embLM3_apply (ψ : H2CS) :
    embLM3 ψ = (comp1LM3 ψ, comp2LM3 ψ, comp3LM3 ψ) := rfl

/-- The `H²`-energy seminormed structure on `H2CS`, pulled back from `L²(upper)³`. -/
instance instSeminormed2 : SeminormedAddCommGroup H2CS :=
  SeminormedAddCommGroup.induced H2CS (L2up × L2up × L2up) embLM3

instance instNormedSpace2 : NormedSpace ℝ H2CS :=
  NormedSpace.induced ℝ H2CS (L2up × L2up × L2up) embLM3

theorem H2CS.norm_eq (ψ : H2CS) : ‖ψ‖ = ‖embLM3 ψ‖ := rfl

/-- Each energy component is `≤ ‖ψ‖` (they are the coordinates of `embLM3 ψ`, product norm = max). -/
theorem norm_comp1_le3 (ψ : H2CS) : ‖comp1LM3 ψ‖ ≤ ‖ψ‖ := by
  rw [H2CS.norm_eq, embLM3_apply, Prod.norm_def]; exact le_max_left _ _

theorem norm_comp2_le3 (ψ : H2CS) : ‖comp2LM3 ψ‖ ≤ ‖ψ‖ := by
  rw [H2CS.norm_eq, embLM3_apply, Prod.norm_def, Prod.norm_def]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem norm_comp3_le3 (ψ : H2CS) : ‖comp3LM3 ψ‖ ≤ ‖ψ‖ := by
  rw [H2CS.norm_eq, embLM3_apply, Prod.norm_def, Prod.norm_def]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- The upper-half energy of the value equals `‖comp1LM3 ψ‖²`. -/
theorem integral_sq_eq_comp1_3 (ψ : H2CS) :
    ∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane) = ‖comp1LM3 ψ‖ ^ 2 := by
  show _ = ‖(valMemLp2 ψ).toLp ψ.fn‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (valMemLp2 ψ)]

/-- The upper-half energy of `∂₀ψ` equals `‖comp2LM3 ψ‖²`. -/
theorem integral_sq_eq_comp2_3 (ψ : H2CS) :
    ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)
      = ‖comp2LM3 ψ‖ ^ 2 := by
  show _ = ‖(derMemLp2 ψ).toLp (der ψ.fn)‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (derMemLp2 ψ)]
  rfl

/-- The upper-half energy of `∂₀∂₀ψ` equals `‖comp3LM3 ψ‖²`. -/
theorem integral_sq_eq_comp3_3 (ψ : H2CS) :
    ∫ x, (fderiv ℝ (fun y => fderiv ℝ ψ.fn y (coordinateAxis 0)) x (coordinateAxis 0)) ^ 2
        ∂(volume.restrict upperHalfPlane)
      = ‖comp3LM3 ψ‖ ^ 2 := by
  show _ = ‖(der2MemLp2 ψ).toLp (der (der ψ.fn))‖ ^ 2
  rw [Lp.norm_toLp, toReal_eLpNorm_sq (der2MemLp2 ψ)]
  rfl

/-! ### The value trace re-homed on the `H²` domain -/

/-- The value trace `ψ ↦ toLp (ψ ∘ boundaryPoint)`, as a linear map into `L²(∂)`. -/
def traceLM2 : H2CS →ₗ[ℝ] L2bd where
  toFun ψ := (traceMemLp2 ψ).toLp (fun t => ψ.fn (boundaryPoint t))
  map_add' ψ φ := MemLp.toLp_add (traceMemLp2 ψ) (traceMemLp2 φ)
  map_smul' c ψ := MemLp.toLp_const_smul c (traceMemLp2 ψ)

/-- **Operator bound for the value trace on the `H²` domain.**  `‖traceLM2 ψ‖ ≤ √2 · ‖ψ‖` (H²
dominates H¹, so the H¹ bound `l2_trace_sq_le` applies verbatim). -/
theorem norm_traceLM2_le (ψ : H2CS) : ‖traceLM2 ψ‖ ≤ Real.sqrt 2 * ‖ψ‖ := by
  have key : ∫ t, (ψ.fn (boundaryPoint t)) ^ 2 ≤ 2 * ‖ψ‖ ^ 2 := by
    calc ∫ t, (ψ.fn (boundaryPoint t)) ^ 2
        ≤ (∫ x, (ψ.fn x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
            ∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane) :=
          l2_trace_sq_le ψ.contDiff ψ.hasCompactSupport
      _ = ‖comp1LM3 ψ‖ ^ 2 + ‖comp2LM3 ψ‖ ^ 2 := by
          rw [integral_sq_eq_comp1_3 ψ, integral_sq_eq_comp2_3 ψ]
      _ ≤ ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
          gcongr <;> [exact norm_comp1_le3 ψ; exact norm_comp2_le3 ψ]
      _ = 2 * ‖ψ‖ ^ 2 := by ring
  show ‖(traceMemLp2 ψ).toLp (fun t => ψ.fn (boundaryPoint t))‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (traceMemLp2 ψ)]
  calc Real.sqrt (∫ t, (ψ.fn (boundaryPoint t)) ^ 2)
      ≤ Real.sqrt (2 * ‖ψ‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt 2 * ‖ψ‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- **The value trace as a continuous linear map** `H²CS →L[ℝ] L²(∂)`, operator norm `≤ √2`.  Both
boundary operators now live on the single domain `H2CS`. -/
def traceCLM' : H2CS →L[ℝ] L2bd := traceLM2.mkContinuous (Real.sqrt 2) norm_traceLM2_le

@[simp] theorem traceCLM'_apply (ψ : H2CS) :
    traceCLM' ψ = (traceMemLp2 ψ).toLp (fun t => ψ.fn (boundaryPoint t)) := rfl

theorem traceCLM'_opNorm_le : ‖traceCLM'‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-! ### The conormal trace as a continuous linear map on the `H²` domain -/

/-- The conormal (first normal-jet) trace `ψ ↦ toLp (∂₀ψ ∘ boundaryPoint)`, as a linear map. -/
def conormalTraceLM2 : H2CS →ₗ[ℝ] L2bd where
  toFun ψ := (conormalMemLp2 ψ).toLp (fun t => der ψ.fn (boundaryPoint t))
  map_add' ψ φ := by
    have hfun : (fun t => der (ψ + φ).fn (boundaryPoint t))
        = (fun t => der ψ.fn (boundaryPoint t)) + fun t => der φ.fn (boundaryPoint t) := by
      have e1 : der (ψ + φ).fn = der ψ.fn + der φ.fn := by
        rw [H2CS.fn_add]
        exact der_add (ψ.contDiff.differentiable (by norm_num))
          (φ.contDiff.differentiable (by norm_num))
      funext t; simp only [e1, Pi.add_apply]
    rw [MemLp.toLp_congr (conormalMemLp2 (ψ + φ)) ((conormalMemLp2 ψ).add (conormalMemLp2 φ))
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_add (conormalMemLp2 ψ) (conormalMemLp2 φ)
  map_smul' c ψ := by
    have hfun : (fun t => der (c • ψ).fn (boundaryPoint t))
        = c • fun t => der ψ.fn (boundaryPoint t) := by
      have e1 : der (c • ψ).fn = c • der ψ.fn := by
        rw [H2CS.fn_smul]
        exact der_const_smul (ψ.contDiff.differentiable (by norm_num)) c
      funext t; simp only [e1, Pi.smul_apply]
    rw [MemLp.toLp_congr (conormalMemLp2 (c • ψ)) ((conormalMemLp2 ψ).const_smul c)
      (Filter.EventuallyEq.of_eq hfun)]
    exact MemLp.toLp_const_smul c (conormalMemLp2 ψ)

/-- **Operator bound for the conormal trace on the `H²` domain.**  `‖conormalTraceLM2 ψ‖ ≤ √2 · ‖ψ‖`,
via the honest second-order bound `l2_conormalTrace_sq_le` — the `∂₀∂₀ψ` slot the `H²` norm carries
is exactly what makes this bound `‖ψ‖`-controlled (impossible in the `H¹CS` norm). -/
theorem norm_conormalTraceLM2_le (ψ : H2CS) : ‖conormalTraceLM2 ψ‖ ≤ Real.sqrt 2 * ‖ψ‖ := by
  have key : ∫ t, (der ψ.fn (boundaryPoint t)) ^ 2 ≤ 2 * ‖ψ‖ ^ 2 := by
    calc ∫ t, (der ψ.fn (boundaryPoint t)) ^ 2
        ≤ (∫ x, (fderiv ℝ ψ.fn x (coordinateAxis 0)) ^ 2 ∂(volume.restrict upperHalfPlane)) +
            ∫ x, (fderiv ℝ (fun y => fderiv ℝ ψ.fn y (coordinateAxis 0)) x (coordinateAxis 0)) ^ 2
              ∂(volume.restrict upperHalfPlane) :=
          l2_conormalTrace_sq_le ψ.contDiff ψ.hasCompactSupport
      _ = ‖comp2LM3 ψ‖ ^ 2 + ‖comp3LM3 ψ‖ ^ 2 := by
          rw [integral_sq_eq_comp2_3 ψ, integral_sq_eq_comp3_3 ψ]
      _ ≤ ‖ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
          gcongr <;> [exact norm_comp2_le3 ψ; exact norm_comp3_le3 ψ]
      _ = 2 * ‖ψ‖ ^ 2 := by ring
  show ‖(conormalMemLp2 ψ).toLp (fun t => der ψ.fn (boundaryPoint t))‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm_eq_sqrt (conormalMemLp2 ψ)]
  calc Real.sqrt (∫ t, (der ψ.fn (boundaryPoint t)) ^ 2)
      ≤ Real.sqrt (2 * ‖ψ‖ ^ 2) := Real.sqrt_le_sqrt key
    _ = Real.sqrt 2 * ‖ψ‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

/-- **The conormal trace as a continuous linear map** `H²CS →L[ℝ] L²(∂)`, operator norm `≤ √2`.
This is the residual named in the previous wave's report: the conormal trace, previously only a plain
`LinearMap` because its bound needs the second-order slot, is now a genuine `ContinuousLinearMap` on
the `H²`-energy domain. -/
def conormalTraceCLM : H2CS →L[ℝ] L2bd := conormalTraceLM2.mkContinuous (Real.sqrt 2)
  norm_conormalTraceLM2_le

@[simp] theorem conormalTraceCLM_apply (ψ : H2CS) :
    conormalTraceCLM ψ = (conormalMemLp2 ψ).toLp (fun t => der ψ.fn (boundaryPoint t)) := rfl

theorem conormalTraceCLM_opNorm_le : ‖conormalTraceCLM‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-! ### Non-vacuity: the operators act nontrivially on genuine fields -/

/-- The boundary-point map `t ↦ (0, t)` is continuous. -/
theorem continuous_boundaryPoint : Continuous (boundaryPoint : ℝ → CoordinatePlane) := by
  have h : (boundaryPoint : ℝ → CoordinatePlane) = fun t => cle.symm (0, t) := by
    funext t; rw [cle_symm_zero_snd]
  rw [h]
  exact cle.symm.continuous.comp (continuous_const.prodMk continuous_id)

/-- `bumpField` as an element of the `H²`-energy domain. -/
def bumpFieldH2 : H2CS := (⟨bumpField, bumpField_contDiff, bumpField_hasCompactSupport⟩ : SmoothFieldSub)

/-- **Non-vacuity of the value trace operator.**  `traceCLM'` maps the genuine bump field to a
*nonzero* element of `L²(∂)`: its boundary value trace `t ↦ bumpField (0, t) = b₁(t)` is continuous
and equal to `1` at `t = 0`, so it is not a.e. zero.  The value operator is therefore not the zero
map, and the domain `H2CS` is genuinely inhabited by a field of positive `H²` energy. -/
theorem traceCLM'_bumpField_ne_zero : traceCLM' bumpFieldH2 ≠ 0 := by
  intro h
  have hcoe := (traceMemLp2 bumpFieldH2).coeFn_toLp
  rw [show (traceMemLp2 bumpFieldH2).toLp (fun t => bumpFieldH2.fn (boundaryPoint t))
        = traceCLM' bumpFieldH2 from rfl, h] at hcoe
  have hae : (fun t => bumpFieldH2.fn (boundaryPoint t)) =ᵐ[(volume : Measure ℝ)] 0 :=
    hcoe.symm.trans (Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ)))
  have hcont : Continuous (fun t => bumpFieldH2.fn (boundaryPoint t)) :=
    bumpField_contDiff.continuous.comp continuous_boundaryPoint
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont continuous_zero).mp hae
  have hz : bumpFieldH2.fn (boundaryPoint 0) = 0 := by
    have := congrFun heq 0; simpa using this
  have hpt : bumpFieldH2.fn (boundaryPoint 0) = 1 := by
    show bumpField (boundaryPoint 0) = 1
    have hb0 : b1 (0 : ℝ) = 1 := b1.one_of_mem_closedBall (by simpa using b1.rIn_pos.le)
    have e0 : (boundaryPoint (0 : ℝ)) 0 = 0 := by simp [boundaryPoint]
    have e1 : (boundaryPoint (0 : ℝ)) 1 = 0 := by simp [boundaryPoint]
    rw [bumpField, e0, e1, hb0]; ring
  exact one_ne_zero (hpt.symm.trans hz)

/-- A field with a **nonzero** conormal trace: `wField x = x₀ · bumpField x`.  The symmetric
`bumpField` has a *zero* conormal trace (its normal derivative vanishes on the boundary by symmetry),
so a genuinely different field is needed to witness the conormal operator. -/
def wField : CoordinatePlane → ℝ := fun x => x 0 * bumpField x

theorem wField_contDiff : ContDiff ℝ ∞ wField :=
  (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).mul bumpField_contDiff

theorem wField_hasCompactSupport : HasCompactSupport wField := by
  have h : wField = (fun x : CoordinatePlane => x 0) * bumpField := rfl
  rw [h]; exact bumpField_hasCompactSupport.mul_left

/-- **The conormal trace of `wField` at the boundary origin is `1`.**  At the boundary the first
term of the product rule `∂₀(x₀·bumpField) = bumpField + x₀·∂₀bumpField` survives (`x₀ = 0`), giving
`bumpField(0,0) = 1`. -/
theorem wField_conormal_at_origin : der wField (boundaryPoint 0) = 1 := by
  have hb0 : b1 (0 : ℝ) = 1 := b1.one_of_mem_closedBall (by simpa using b1.rIn_pos.le)
  have hbf : bumpField (0 : CoordinatePlane) = 1 := by
    rw [bumpField]; simp [hb0]
  have h0 : boundaryPoint (0 : ℝ) = (0 : CoordinatePlane) := by
    funext i; simp [boundaryPoint]
  have hp : HasFDerivAt (fun x : CoordinatePlane => x 0)
      (ContinuousLinearMap.proj 0 : CoordinatePlane →L[ℝ] ℝ) (0 : CoordinatePlane) :=
    (ContinuousLinearMap.proj 0 : CoordinatePlane →L[ℝ] ℝ).hasFDerivAt (x := (0 : CoordinatePlane))
  have hb : HasFDerivAt bumpField (fderiv ℝ bumpField 0) (0 : CoordinatePlane) :=
    (bumpField_contDiff.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hw : HasFDerivAt wField
      ((fun x : CoordinatePlane => x 0) 0 • fderiv ℝ bumpField 0
        + bumpField 0 • (ContinuousLinearMap.proj 0 : CoordinatePlane →L[ℝ] ℝ))
      (0 : CoordinatePlane) :=
    hp.mul hb
  show der wField (boundaryPoint 0) = 1
  rw [h0]
  show fderiv ℝ wField 0 (coordinateAxis 0) = 1
  rw [hw.fderiv]
  simp [ContinuousLinearMap.proj_apply, coordinateAxis_apply, hbf]

/-- `wField` as an element of the `H²`-energy domain. -/
def wFieldH2 : H2CS := (⟨wField, wField_contDiff, wField_hasCompactSupport⟩ : SmoothFieldSub)

/-- **Non-vacuity of the conormal trace operator.**  `conormalTraceCLM` maps `wField` to a *nonzero*
element of `L²(∂)`: its conormal boundary trace `t ↦ ∂₀wField (0, t)` is continuous and equal to `1`
at `t = 0`, so it is not a.e. zero.  The conormal operator is therefore genuinely nonzero — and this
requires a field the symmetric `bumpField` cannot supply. -/
theorem conormalTraceCLM_wField_ne_zero : conormalTraceCLM wFieldH2 ≠ 0 := by
  intro h
  have hcoe := (conormalMemLp2 wFieldH2).coeFn_toLp
  rw [show (conormalMemLp2 wFieldH2).toLp (fun t => der wFieldH2.fn (boundaryPoint t))
        = conormalTraceCLM wFieldH2 from rfl, h] at hcoe
  have hae : (fun t => der wFieldH2.fn (boundaryPoint t)) =ᵐ[(volume : Measure ℝ)] 0 :=
    hcoe.symm.trans (Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ)))
  have hcont : Continuous (fun t => der wFieldH2.fn (boundaryPoint t)) :=
    (EuclideanClosable.contDiff_fderiv_apply wField_contDiff (coordinateAxis 0)).continuous.comp
      continuous_boundaryPoint
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont continuous_zero).mp hae
  have hz : der wFieldH2.fn (boundaryPoint 0) = 0 := by
    have := congrFun heq 0; simpa using this
  have hpt : der wFieldH2.fn (boundaryPoint 0) = 1 := wField_conormal_at_origin
  exact one_ne_zero (hpt.symm.trans hz)

end SteklovLean.HalfSpaceWeakTraceOperator

section AxiomCheck
open SteklovLean.HalfSpaceWeakTraceOperator

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceCLM

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.norm_traceLM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.norm_traceLM_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceCLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceCLM_opNorm_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceLM

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.H2CS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.H2CS

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.comp3LM3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.comp3LM3

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.embLM3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.embLM3

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.H2CS.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.H2CS.norm_eq

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.norm_comp3_le3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.norm_comp3_le3

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.integral_sq_eq_comp3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.integral_sq_eq_comp3_3

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceLM2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceLM2

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.norm_traceLM2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.norm_traceLM2_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'_opNorm_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceLM2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceLM2

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.norm_conormalTraceLM2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.norm_conormalTraceLM2_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM_opNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM_opNorm_le

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.wField_conormal_at_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.wField_conormal_at_origin

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'_bumpField_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.traceCLM'_bumpField_ne_zero

/-- info: 'SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM_wField_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTraceOperator.conormalTraceCLM_wField_ne_zero

end AxiomCheck
