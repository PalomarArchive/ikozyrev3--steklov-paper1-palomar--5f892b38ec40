module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.HalfSpaceTraceInequality

@[expose] public section

/-!
# The half-space Green identities for a weak `W²,²` element, by density transfer

**What this does and does NOT do, stated first.**  This module does **not** promote ledger rows 2
(`tr`) or 3 (`conormal`), does **not** construct any object on the abstract invariant weak carrier
`InvariantCompactCollarT`, and does **not** build an inhabitant of
`InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback`.  Both rows stay `reduction`.
The residual it removes is stated precisely at the end.

What was already present in the tree:

* `HalfSpaceSmoothGreenWitness.green_of_smooth` / `.smoothUpperGreenW22Data` — the two one-sided
  Green integration-by-parts identities *with genuine one-dimensional boundary traces*, but **only
  for a `ContDiff ℝ ∞` compactly-supported field**;
* `HalfSpaceTraceInequality.l2_trace_sq_le` — the quantitative trace bound
  `∫ ψ(0,·)² ≤ ∫_{x₀≥0} ψ² + ∫_{x₀≥0} (∂₀ψ)²`, again on smooth compactly-supported fields;
* `EuclideanClosable.abs_integral_mul_le` — the `L²` Cauchy–Schwarz pairing bound.

What was **missing** is the transfer of the two Green identities off the smooth-compactly-supported
class onto a genuine (possibly non-smooth) weak-`W²,²` element presented as the `L²(upper half
plane)` limit of a smooth-compactly-supported sequence together with its jets — i.e. the analytic
heart of the half-space Sobolev trace theorem.  This module supplies exactly that, honestly and
non-vacuously:

* `integral_mul_tendsto` — if `aₙ → a∞` in `L²(μ)` and `w ∈ L²(μ)`, then the pairings
  `∫ aₙ·w → ∫ a∞·w`.  This is the limit-passage primitive (Cauchy–Schwarz + squeeze), stated over an
  arbitrary measure so that it serves both the interior pairings (on `volume.restrict upperHalfPlane`)
  and the boundary pairings (on `volume` on `ℝ`).
* `l2_traceDiff_sq_le` — the trace map is **Cauchy-continuous** in the `H¹` seminorm: for smooth
  compactly-supported `ψ, χ` the squared `L²` distance of their boundary traces is bounded by the
  `H¹` distance of `ψ, χ` on the upper half plane.  This is `l2_trace_sq_le` applied to `ψ - χ`; it
  is exactly what makes the trace fields of the datum below determined (not free) by the field data.
* `UpperHalfW22Approx` — a **concrete** approximation datum on the coordinate plane: a smooth
  compactly-supported sequence `seq n`, its `L²(upper)` limits `f`, `g i`, `hh i j` of the value and
  the (second-order) jets, and its `L²(ℝ)` boundary-trace limits `valueTrace`, `firstTrace i`.  This
  is the standard presentation of a weak-`W²,²` element as an `H²`-limit of test functions with
  converging traces — it is **not** the abstract carrier and **not** a carried Green hypothesis.
* `UpperHalfW22Approx.toUpperGreenW22Data` — **the density transfer.**  From such an approximation
  datum it *derives* (does not assume) a genuine `UpperGreenW22Data f g hh`: the two one-sided Green
  identities `firstGreen`/`secondGreen`, with the one-dimensional boundary traces `valueTrace` /
  `firstTrace i`, now hold for the (possibly non-smooth) limit `f`.  Each identity is obtained by
  passing `green_of_smooth (seq n)` to the limit term by term via `integral_mul_tendsto`.

## Non-vacuity

`smoothApprox` exhibits, for every `ContDiff ℝ ∞` compactly-supported `ψ`, an inhabitant of
`UpperHalfW22Approx` (the constant sequence `seq n = ψ`), so the datum's hypotheses are satisfiable
and self-consistent; `transfer_nondegenerate` shows the produced Green carrier has a genuinely
nonzero boundary value trace (the `bumpField` witness).  The constant sequence only recovers the
already-known smooth case; the **point** of the datum is that it also accepts a genuine mollifier
sequence converging to a non-smooth weak element, and the transfer theorem is what makes such a
sequence yield the Green carrier.  Building that mollifier for a chart pullback of the abstract
carrier is the surviving residual (below); it is not attempted here.

## The honest residual after this module

An inhabitant of `InvariantCollarGreenPullbackReduction.InvariantCollarGreenPullback` now reduces to:
for each abstract carrier element `u : InvariantCompactCollarT`, present a chart pullback of `u` as a
`UpperHalfW22Approx` (a smooth-compactly-supported sequence in the boundary chart converging in
`L²(upper)` to `u`'s value and jets, with converging traces) together with the finite `upperData_le`
bound.  The Green identities and the reflection/extension are then automatic (this module, plus the
existing seam/connector).  What remains genuinely open is that presentation, which requires the still
uninstantiated concrete `ChartedSpace`/`IsManifold` model of the abstract carrier and the mollifier
construction on the chart — verified absent from the tree.  No `.toReal` appears in any conclusion;
no summability-free `∑'`; no vacuous or endpoint hypothesis (`smoothApprox` inhabits the datum).
-/

open MeasureTheory Set Function Filter
open scoped ENNReal Topology ContDiff BigOperators

noncomputable section

namespace SteklovLean.HalfSpaceGreenDensityTransfer

open SteklovLean.HalfSpaceW22Extension
open SteklovLean.HalfSpaceW22SeamClosure
open SteklovLean.HalfSpaceSmoothGreenWitness
open SteklovLean.HalfSpaceTraceInequality

/-! ### The `L²` limit-passage primitive -/

/-- **`L²`-continuity of the pairing.**  If `aₙ → a∞` in `L²(μ)` (measured by the `toReal` `L²` norm
of the difference) and `w ∈ L²(μ)`, then `∫ aₙ·w → ∫ a∞·w`.  Proved from Cauchy–Schwarz
(`abs_integral_mul_le`) and the squeeze theorem, exactly the idiom of
`EuclideanClosable.ae_eq_zero_of_tendsto_L2`.  Stated over an arbitrary measurable space so it serves
both the interior (`CoordinatePlane`) and boundary (`ℝ`) pairings. -/
theorem integral_mul_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → α → ℝ} {b w : α → ℝ}
    (hw : MemLp w 2 μ) (ha : ∀ n, MemLp (a n) 2 μ) (hb : MemLp b 2 μ)
    (hconv : Tendsto (fun n => (eLpNorm (fun x => a n x - b x) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * w x ∂μ) atTop (𝓝 (∫ x, b x * w x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero
    (g := fun n => (eLpNorm (fun x => a n x - b x) 2 μ).toReal * (eLpNorm w 2 μ).toReal)
    (fun n => norm_nonneg _) (fun n => ?_) ?_
  · have h1 : Integrable (fun x => a n x * w x) μ := (ha n).integrable_mul hw
    have h2 : Integrable (fun x => b x * w x) μ := hb.integrable_mul hw
    have hsub : (∫ x, a n x * w x ∂μ) - ∫ x, b x * w x ∂μ
        = ∫ x, (a n x - b x) * w x ∂μ := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      ring
    rw [Real.norm_eq_abs, hsub]
    exact SteklovLean.EuclideanClosable.abs_integral_mul_le ((ha n).sub hb) hw
  · simpa using hconv.mul_const ((eLpNorm w 2 μ).toReal)

/-! ### The trace is Cauchy-continuous in the `H¹` seminorm -/

/-- **Cauchy-continuity of the boundary trace.**  For smooth compactly-supported `ψ, χ` the squared
`L²` distance of their boundary value traces is bounded by their `H¹` distance on the upper half
plane.  This is `l2_trace_sq_le` applied to `ψ - χ`; it shows the value-trace field of an
`UpperHalfW22Approx` is *determined* by the field data (a Cauchy field sequence forces a Cauchy trace
sequence), i.e. the trace fields are not a free hypothesis. -/
theorem l2_traceDiff_sq_le {ψ χ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ t, (ψ (boundaryPoint t) - χ (boundaryPoint t)) ^ 2 ≤
      (∫ x, (ψ x - χ x) ^ 2 ∂(volume.restrict upperHalfPlane)) +
        ∫ x, (fderiv ℝ ψ x (coordinateAxis 0) - fderiv ℝ χ x (coordinateAxis 0)) ^ 2
          ∂(volume.restrict upperHalfPlane) := by
  have key := l2_trace_sq_le (hψ.sub hχ) (hψc.sub hχc)
  have hfd : ∀ x, fderiv ℝ (fun y => ψ y - χ y) x (coordinateAxis 0)
      = fderiv ℝ ψ x (coordinateAxis 0) - fderiv ℝ χ x (coordinateAxis 0) := fun x => by
    rw [fderiv_fun_sub (hψ.differentiable (by simp)).differentiableAt
      (hχ.differentiable (by simp)).differentiableAt, ContinuousLinearMap.sub_apply]
  simp only [hfd] at key
  exact key

/-! ### The concrete approximation datum -/

/-- A **concrete** `L²`-approximation datum of a weak-`W²,²` element on the coordinate half plane: a
smooth compactly-supported sequence `seq n`, the `L²(upper half plane)` limits `f`, `g i`, `hh i j`
of its value and (second-order) jets, and the `L²(ℝ)` limits `valueTrace`, `firstTrace i` of its
boundary value/normal traces.  This is the standard presentation of a weak element as an `H²`-limit
of test functions with converging traces.  It is deliberately **not** the abstract carrier
`InvariantCompactCollarT` and **not** a carried Green premise: the Green identities are *derived* from
it in `toUpperGreenW22Data`. -/
structure UpperHalfW22Approx (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ)
    (hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ) where
  /-- The approximating smooth compactly-supported sequence. -/
  seq : ℕ → CoordinatePlane → ℝ
  seq_contDiff : ∀ n, ContDiff ℝ ∞ (seq n)
  seq_hasCompactSupport : ∀ n, HasCompactSupport (seq n)
  /-- The `L²(ℝ)` boundary value trace of the limit. -/
  valueTrace : ℝ → ℝ
  /-- The `L²(ℝ)` boundary jet traces of the limit. -/
  firstTrace : Fin 2 → ℝ → ℝ
  value_memLp : MemLp f 2 (volume.restrict upperHalfPlane)
  first_memLp : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane)
  second_memLp : ∀ i j, MemLp (hh i j) 2 (volume.restrict upperHalfPlane)
  valueTrace_memLp : MemLp valueTrace 2 (volume : Measure ℝ)
  firstTrace_memLp : ∀ i, MemLp (firstTrace i) 2 (volume : Measure ℝ)
  /-- `L²(upper)` convergence of the value. -/
  tendsto_value : Tendsto (fun n =>
    (eLpNorm (fun x => seq n x - f x) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  /-- `L²(upper)` convergence of the first jets. -/
  tendsto_first : ∀ i, Tendsto (fun n =>
    (eLpNorm (fun x => fderiv ℝ (seq n) x (coordinateAxis i) - g i x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  /-- `L²(upper)` convergence of the ordered second jets. -/
  tendsto_second : ∀ i j, Tendsto (fun n =>
    (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (seq n) y (coordinateAxis i)) x (coordinateAxis j)
      - hh i j x) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  /-- `L²(ℝ)` convergence of the boundary value trace. -/
  tendsto_valueTrace : Tendsto (fun n =>
    (eLpNorm (fun t => (seq n) (boundaryPoint t) - valueTrace t) 2 (volume : Measure ℝ)).toReal)
      atTop (𝓝 0)
  /-- `L²(ℝ)` convergence of the boundary jet traces. -/
  tendsto_firstTrace : ∀ i, Tendsto (fun n =>
    (eLpNorm (fun t => fderiv ℝ (seq n) (boundaryPoint t) (coordinateAxis i) - firstTrace i t) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0)

/-- **The density transfer.**  From a concrete `L²`-approximation datum, the two one-sided half-space
Green identities with one-dimensional boundary traces hold for the (possibly non-smooth) weak limit
`f`, `g`, `hh`.  Each identity is `green_of_smooth (seq n)` passed to the `L²` limit term by term via
`integral_mul_tendsto`; nothing is assumed about `f` beyond the `L²` convergences carried by `A`. -/
def UpperHalfW22Approx.toUpperGreenW22Data
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : UpperHalfW22Approx f g hh) : UpperGreenW22Data f g hh where
  valueTrace := A.valueTrace
  firstTrace := A.firstTrace
  value_memLp := A.value_memLp
  first_memLp := A.first_memLp
  second_memLp := A.second_memLp
  valueTrace_memLp := A.valueTrace_memLp
  firstTrace_memLp := A.firstTrace_memLp
  firstGreen := by
    intro i φ hφ hφc
    simp only [boundaryPairing]
    -- test-function `L²` facts
    have hdφ : MemLp (fun x => fderiv ℝ φ x (coordinateAxis i)) 2
        (volume.restrict upperHalfPlane) :=
      ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))).restrict _
    have hφμ : MemLp φ 2 (volume.restrict upperHalfPlane) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
    have hφbd : MemLp (fun t => φ (boundaryPoint t)) 2 (volume : Measure ℝ) :=
      memLp_boundaryComp hφ.continuous hφc
    -- sequence `L²` facts
    have hseqμ : ∀ n, MemLp (A.seq n) 2 (volume.restrict upperHalfPlane) := fun n =>
      ((A.seq_contDiff n).continuous.memLp_of_hasCompactSupport (A.seq_hasCompactSupport n)).restrict _
    have hjetμ : ∀ n, MemLp (fun x => fderiv ℝ (A.seq n) x (coordinateAxis i)) 2
        (volume.restrict upperHalfPlane) := fun n =>
      ((EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n)
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis i))).restrict _
    have hseqbd : ∀ n, MemLp (fun t => A.seq n (boundaryPoint t)) 2 (volume : Measure ℝ) := fun n =>
      memLp_boundaryComp (A.seq_contDiff n).continuous (A.seq_hasCompactSupport n)
    -- the three term-by-term limits
    have limL := integral_mul_tendsto hdφ hseqμ A.value_memLp A.tendsto_value
    have limR := integral_mul_tendsto hφμ hjetμ (A.first_memLp i) (A.tendsto_first i)
    have limB := integral_mul_tendsto hφbd hseqbd A.valueTrace_memLp A.tendsto_valueTrace
    -- the smooth Green identity for each term of the sequence
    have green : ∀ n, ∫ x, A.seq n x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane)
        = -(if i = 0 then ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else 0)
          - ∫ x, fderiv ℝ (A.seq n) x (coordinateAxis i) * φ x
            ∂(volume.restrict upperHalfPlane) :=
      fun n => green_of_smooth (A.seq_contDiff n) (A.seq_hasCompactSupport n) i hφ hφc
    -- assemble the right-hand side limit
    have limIf : Tendsto (fun n => (if i = 0 then
          ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else (0 : ℝ))) atTop
        (𝓝 (if i = 0 then ∫ t, A.valueTrace t * φ (boundaryPoint t) else 0)) := by
      by_cases hi : i = 0
      · simp only [if_pos hi]; exact limB
      · simp only [if_neg hi]; exact tendsto_const_nhds
    have limRHS := (limIf.neg).sub limR
    exact tendsto_nhds_unique (Filter.Tendsto.congr green limL) limRHS
  secondGreen := by
    intro i j φ hφ hφc
    simp only [boundaryPairing]
    have hdφj : MemLp (fun x => fderiv ℝ φ x (coordinateAxis j)) 2
        (volume.restrict upperHalfPlane) :=
      ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis j))).restrict _
    have hφμ : MemLp φ 2 (volume.restrict upperHalfPlane) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
    have hφbd : MemLp (fun t => φ (boundaryPoint t)) 2 (volume : Measure ℝ) :=
      memLp_boundaryComp hφ.continuous hφc
    have hjetμ_i : ∀ n, MemLp (fun x => fderiv ℝ (A.seq n) x (coordinateAxis i)) 2
        (volume.restrict upperHalfPlane) := fun n =>
      ((EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n)
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis i))).restrict _
    have hsecμ : ∀ n, MemLp (fun x =>
        fderiv ℝ (fun y => fderiv ℝ (A.seq n) y (coordinateAxis i)) x (coordinateAxis j)) 2
        (volume.restrict upperHalfPlane) := fun n =>
      ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply
          (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
            (coordinateAxis i)) (coordinateAxis j))).restrict _
    have hjetbd_i : ∀ n, MemLp
        (fun t => fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis i)) 2
        (volume : Measure ℝ) := fun n =>
      memLp_boundaryComp
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i)).continuous
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis i))
    have limL2 := integral_mul_tendsto hdφj hjetμ_i (A.first_memLp i) (A.tendsto_first i)
    have limR2 := integral_mul_tendsto hφμ hsecμ (A.second_memLp i j) (A.tendsto_second i j)
    have limB2 := integral_mul_tendsto hφbd hjetbd_i (A.firstTrace_memLp i) (A.tendsto_firstTrace i)
    have green2 : ∀ n, ∫ x, fderiv ℝ (A.seq n) x (coordinateAxis i) * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane)
        = -(if j = 0 then
              ∫ t, fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis i) * φ (boundaryPoint t)
            else 0)
          - ∫ x, fderiv ℝ (fun y => fderiv ℝ (A.seq n) y (coordinateAxis i)) x (coordinateAxis j)
              * φ x ∂(volume.restrict upperHalfPlane) :=
      fun n => green_of_smooth
        (EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i))
        (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n)
          (coordinateAxis i)) j hφ hφc
    have limIf2 : Tendsto (fun n => (if j = 0 then
          ∫ t, fderiv ℝ (A.seq n) (boundaryPoint t) (coordinateAxis i) * φ (boundaryPoint t)
          else (0 : ℝ))) atTop
        (𝓝 (if j = 0 then ∫ t, A.firstTrace i t * φ (boundaryPoint t) else 0)) := by
      by_cases hj : j = 0
      · simp only [if_pos hj]; exact limB2
      · simp only [if_neg hj]; exact tendsto_const_nhds
    have limRHS2 := (limIf2.neg).sub limR2
    exact tendsto_nhds_unique (Filter.Tendsto.congr green2 limL2) limRHS2

/-! ### Non-vacuity: the smooth constant sequence inhabits the datum -/

/-- The constant sequence `seq n = ψ` of a smooth compactly-supported field inhabits
`UpperHalfW22Approx` with `f = ψ`, jets the partial derivatives of `ψ`, and traces the boundary
restrictions.  Every convergence hypothesis holds because the differences vanish identically.  This
witnesses that the datum's premise is satisfiable (not self-contradictory) and reproduces the
already-known smooth Green carrier; a genuinely-weak inhabitant needs a mollifier sequence, not built
here. -/
def smoothApprox {ψ : CoordinatePlane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    UpperHalfW22Approx ψ (fun i x => fderiv ℝ ψ x (coordinateAxis i))
      (fun i j x => fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis i)) x (coordinateAxis j)) where
  seq := fun _ => ψ
  seq_contDiff := fun _ => hψ
  seq_hasCompactSupport := fun _ => hψc
  valueTrace := fun t => ψ (boundaryPoint t)
  firstTrace := fun i t => fderiv ℝ ψ (boundaryPoint t) (coordinateAxis i)
  value_memLp := (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict _
  first_memLp := fun i =>
    ((EuclideanClosable.contDiff_fderiv_apply hψ
        (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))).restrict _
  second_memLp := fun i j =>
    ((EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i))
        (coordinateAxis j)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply
        (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))
        (coordinateAxis j))).restrict _
  valueTrace_memLp := memLp_boundaryComp hψ.continuous hψc
  firstTrace_memLp := fun i => memLp_boundaryComp
    (EuclideanClosable.contDiff_fderiv_apply hψ (coordinateAxis i)).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply hψc (coordinateAxis i))
  tendsto_value := by
    have h : (fun _ : ℕ => (eLpNorm (fun x => ψ x - ψ x) 2
        (volume.restrict upperHalfPlane)).toReal) = fun _ => (0 : ℝ) := by
      funext n; simp
    rw [h]; exact tendsto_const_nhds
  tendsto_first := fun i => by
    have h : (fun _ : ℕ => (eLpNorm (fun x =>
        fderiv ℝ ψ x (coordinateAxis i) - fderiv ℝ ψ x (coordinateAxis i)) 2
        (volume.restrict upperHalfPlane)).toReal) = fun _ => (0 : ℝ) := by
      funext n; simp
    rw [h]; exact tendsto_const_nhds
  tendsto_second := fun i j => by
    have h : (fun _ : ℕ => (eLpNorm (fun x =>
        fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis i)) x (coordinateAxis j)
          - fderiv ℝ (fun y => fderiv ℝ ψ y (coordinateAxis i)) x (coordinateAxis j)) 2
        (volume.restrict upperHalfPlane)).toReal) = fun _ => (0 : ℝ) := by
      funext n; simp
    rw [h]; exact tendsto_const_nhds
  tendsto_valueTrace := by
    have h : (fun _ : ℕ => (eLpNorm (fun t => ψ (boundaryPoint t) - ψ (boundaryPoint t)) 2
        (volume : Measure ℝ)).toReal) = fun _ => (0 : ℝ) := by
      funext n; simp
    rw [h]; exact tendsto_const_nhds
  tendsto_firstTrace := fun i => by
    have h : (fun _ : ℕ => (eLpNorm (fun t =>
        fderiv ℝ ψ (boundaryPoint t) (coordinateAxis i)
          - fderiv ℝ ψ (boundaryPoint t) (coordinateAxis i)) 2
        (volume : Measure ℝ)).toReal) = fun _ => (0 : ℝ) := by
      funext n; simp
    rw [h]; exact tendsto_const_nhds

/-- **Non-degeneracy of the transfer.**  The Green carrier produced by the density transfer from the
smooth constant approximation of `bumpField` has a genuinely nonzero boundary value trace at the
origin (`bumpField (0,0) = 1`).  Hence `toUpperGreenW22Data` is a non-vacuous producer, not one whose
only output is the degenerate zero carrier. -/
theorem transfer_nondegenerate :
    (smoothApprox bumpField_contDiff bumpField_hasCompactSupport).toUpperGreenW22Data.valueTrace 0
      ≠ 0 :=
  bumpField_boundaryTrace_ne_zero

end SteklovLean.HalfSpaceGreenDensityTransfer

section AxiomCheck
open SteklovLean.HalfSpaceGreenDensityTransfer

/-- info: 'SteklovLean.HalfSpaceGreenDensityTransfer.integral_mul_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenDensityTransfer.integral_mul_tendsto

/-- info: 'SteklovLean.HalfSpaceGreenDensityTransfer.l2_traceDiff_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenDensityTransfer.l2_traceDiff_sq_le

/-- info: 'SteklovLean.HalfSpaceGreenDensityTransfer.UpperHalfW22Approx.toUpperGreenW22Data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenDensityTransfer.UpperHalfW22Approx.toUpperGreenW22Data

/-- info: 'SteklovLean.HalfSpaceGreenDensityTransfer.smoothApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenDensityTransfer.smoothApprox

/-- info: 'SteklovLean.HalfSpaceGreenDensityTransfer.transfer_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenDensityTransfer.transfer_nondegenerate

end AxiomCheck
