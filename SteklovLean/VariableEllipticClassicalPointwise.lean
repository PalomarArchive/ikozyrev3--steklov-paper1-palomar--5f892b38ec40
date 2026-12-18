module

public import SteklovLean.VariableEllipticSourceCancellation
public import SteklovLean.EuclideanClosable

@[expose] public section

/-!
# From a classical local divergence identity to its pointwise equation

A `C²` scalar whose classical gradient satisfies the homogeneous local weak
divergence identity solves the corresponding variable-coefficient equation
pointwise.  The proof uses compact integration by parts and the localized
fundamental lemma of the calculus of variations.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff BigOperators Topology

namespace SteklovLean.VariableEllipticClassicalPointwise

open EuclideanClosable VariableEllipticWeakDivergence WeakDeriv
open VariableEllipticSourceCancellation

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- A local divergence equation is unchanged when its gradient field is
replaced almost everywhere on the test domain.  Outside that domain every
admitted test derivative vanishes, so no equality of the two fields is
needed there. -/
theorem EquationOn.congr_gradient_ae_on
    {w : Fin 2 → E} {a : Fin 2 → Fin 2 → E → ℝ}
    {G P : Fin 2 → E → ℝ} {source : E → ℝ} {U : Set E}
    (h : EquationOn (μ := volume) w a G source U)
    (hGP : ∀ j, ∀ᵐ x ∂volume, x ∈ U → G j x = P j x) :
    EquationOn (μ := volume) w a P source U := by
  intro φ hφ hφc hφU
  obtain ⟨hleft, hright, hid⟩ := h φ hφ hφc hφU
  have heq :
      (fun x ↦ ∑ i, flux a G i x * fderiv ℝ φ x (w i)) =ᵐ[volume]
        fun x ↦ ∑ i, flux a P i x * fderiv ℝ φ x (w i) := by
    filter_upwards [hGP 0, hGP 1] with x hx0 hx1
    by_cases hxU : x ∈ U
    · simp only [flux, Fin.sum_univ_two, hx0 hxU, hx1 hxU]
    · have hxt : x ∉ tsupport φ := fun hx ↦ hxU (hφU hx)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      simp only [Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
  refine ⟨hleft.congr heq, hright, ?_⟩
  exact (integral_congr_ae heq).symm.trans hid

/-- The classical directional derivatives of a `C¹` scalar form its local
weak gradient.  This normed-space version avoids imposing an inner product on
the coordinate model. -/
theorem classicalFirst_weak_graph
    (w : Fin 2 → E) {r : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2 volume r (classicalFirst w r i) (w i) U := by
  have hdf : ContinuousOn (classicalFirst w r i) U :=
    (hr.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := w i))
  refine ⟨hasWeakLineDerivAtOn_of_differentiableOn hU (w i)
    (fun x hx ↦ ((hr.differentiableOn (by norm_num)) x hx).differentiableAt
      (hU.mem_nhds hx)) hr.continuousOn hdf, ?_⟩
  intro K hK hKU
  have hm {q : E → ℝ} (hq : ContinuousOn q K) :
      MemLp q 2 (volume.restrict K) := by
    let : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hq
    exact MemLp.of_bound (hq.aemeasurable hK.measurableSet).aestronglyMeasurable B
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hB x hx)
  exact ⟨hm (hr.continuousOn.mono hKU), hm (hdf.mono hKU)⟩

/-- A homogeneous weak divergence identity for the classical gradient of a
`C²` scalar is the pointwise classical divergence equation. -/
theorem divergence_eq_zero_of_equationOn
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    {r : E → ℝ} {U : Set E} (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hr : ContDiffOn ℝ 2 r U)
    (heq : EquationOn (μ := volume) w a (classicalFirst w r) 0 U) :
    ∀ x ∈ U,
      ∑ i, fderiv ℝ (flux a (classicalFirst w r) i) x (w i) = 0 := by
  have hfirst (j : Fin 2) : ContDiffOn ℝ 1 (classicalFirst w r j) U := by
    unfold classicalFirst
    exact (hr.fderiv_of_isOpen hU (by norm_num)).clm_apply
      (contDiffOn_const (c := w j))
  have hflux (i : Fin 2) :
      ContDiffOn ℝ 1 (flux a (classicalFirst w r) i) U := by
    unfold flux
    exact ContDiffOn.sum fun j _ ↦ (ha i j).mul (hfirst j)
  have hdiv (i : Fin 2) : ContinuousOn
      (fun x ↦ fderiv ℝ (flux a (classicalFirst w r) i) x (w i)) U :=
    ((hflux i).continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := w i))
  let q : E → ℝ := fun x ↦
    ∑ i, fderiv ℝ (flux a (classicalFirst w r) i) x (w i)
  have hq : ContinuousOn q U :=
    continuousOn_finsetSum _ fun i _ ↦ hdiv i
  have htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ x, φ x • q x) = 0 := by
    intro φ hφ hφc hφU
    have hweak := (heq φ (hφ.of_le (by norm_num)) hφc hφU).2.2
    have hweak0 : (∫ x, ∑ i,
        flux a (classicalFirst w r) i x * fderiv ℝ φ x (w i)) = 0 := by
      simpa using hweak
    have hparts (i : Fin 2) :
        (∫ x, fderiv ℝ (flux a (classicalFirst w r) i) x (w i) * φ x) =
          -∫ x, flux a (classicalFirst w r) i x * fderiv ℝ φ x (w i) := by
      exact integral_fderiv_mul_test (μ := (volume : Measure E)) (w i) hU
        (fun x hx ↦ ((hflux i).differentiableOn (by norm_num) x hx).differentiableAt
          (hU.mem_nhds hx))
        (hflux i).continuousOn (hdiv i) hφ hφc hφU
    have hterm (i : Fin 2) : Integrable
        (fun x ↦ fderiv ℝ (flux a (classicalFirst w r) i) x (w i) * φ x) :=
      (continuous_mul_of_continuousOn hU (hdiv i) hφ.continuous hφU).integrable_of_hasCompactSupport
        hφc.mul_left
    have hfluxTerm (i : Fin 2) : Integrable
        (fun x ↦ flux a (classicalFirst w r) i x * fderiv ℝ φ x (w i)) := by
      exact (continuous_mul_of_continuousOn hU (hflux i).continuousOn
        (contDiff_fderiv_apply hφ (w i)).continuous
        ((tsupport_fderiv_apply_subset (w i)).trans hφU)).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply hφc (w i)).mul_left
    have hre : (fun x ↦ φ x • q x) = fun x ↦
        fderiv ℝ (flux a (classicalFirst w r) 0) x (w 0) * φ x +
        fderiv ℝ (flux a (classicalFirst w r) 1) x (w 1) * φ x := by
      funext x
      simp only [q, Fin.sum_univ_two, smul_eq_mul]
      ring
    rw [hre, integral_add (hterm 0) (hterm 1), hparts 0, hparts 1]
    have hsum :
        (∫ x, flux a (classicalFirst w r) 0 x * fderiv ℝ φ x (w 0)) +
          ∫ x, flux a (classicalFirst w r) 1 x * fderiv ℝ φ x (w 1) = 0 := by
      rw [← integral_add (hfluxTerm 0) (hfluxTerm 1)]
      simpa only [Fin.sum_univ_two] using hweak0
    linarith
  have hae : ∀ᵐ x ∂volume, x ∈ U → q x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hq.locallyIntegrableOn hU.measurableSet) htest
  have hzero : Set.EqOn q 0 U :=
    Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' hU.measurableSet).mpr hae) hU
        hq continuousOn_const
  intro x hx
  exact hzero hx

/-- If a weak solution has a `C²` representative almost everywhere, then
weak-derivative uniqueness identifies the supplied Sobolev gradient with the
classical gradient and the variable-coefficient equation holds pointwise. -/
theorem divergence_eq_zero_of_weak_equationOn
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    {f r : E → ℝ} {G : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hr : ContDiffOn ℝ 2 r U)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (G i) (w i) U)
    (heq : EquationOn (μ := volume) w a G 0 U)
    (hfr : f =ᵐ[volume.restrict U] r) :
    ∀ x ∈ U,
      ∑ i, fderiv ℝ (flux a (classicalFirst w r) i) x (w i) = 0 := by
  have hfr' : ∀ᵐ x ∂volume, x ∈ U → f x = r x :=
    ae_imp_of_ae_restrict hfr
  have Hr (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume r (G i) (w i) U :=
    (H i).congr_ae_on hfr' (.of_forall fun _ _ ↦ rfl)
  have Hclass (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume r (classicalFirst w r i) (w i) U :=
    classicalFirst_weak_graph w hU (hr.of_le (by norm_num)) i
  have hgrad (i : Fin 2) :
      ∀ᵐ x ∂volume, x ∈ U → G i x = classicalFirst w r i x :=
    (Hr i).unique_on hU (Hclass i)
  exact divergence_eq_zero_of_equationOn w a hU ha hr
    (EquationOn.congr_gradient_ae_on heq hgrad)

/-- Pointwise equation for the form used by geometric source cancellation:
a weak correction plus a classical `C²` principal scalar.  Only the
correction needs an almost-everywhere `C²` representative. -/
theorem divergence_eq_zero_of_weak_correction_add_classical
    (w : Fin 2 → E) (a : Fin 2 → Fin 2 → E → ℝ)
    {f r p : E → ℝ} {G : Fin 2 → E → ℝ} {U : Set E}
    (hU : IsOpen U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hr : ContDiffOn ℝ 2 r U) (hp : ContDiffOn ℝ 2 p U)
    (H : ∀ i, HasWeakLineDerivAtOnLocallyL2 volume f (G i) (w i) U)
    (heq : EquationOn (μ := volume) w a (G + classicalFirst w p) 0 U)
    (hfr : f =ᵐ[volume.restrict U] r) :
    ∀ x ∈ U,
      ∑ i, fderiv ℝ
        (flux a (classicalFirst w (fun y ↦ r y + p y)) i) x (w i) = 0 := by
  have Hp (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume p (classicalFirst w p i) (w i) U :=
    classicalFirst_weak_graph w hU (hp.of_le (by norm_num)) i
  have Hsum (i : Fin 2) : HasWeakLineDerivAtOnLocallyL2 volume
      (fun x ↦ f x + p x) ((G + classicalFirst w p) i) (w i) U := by
    change HasWeakLineDerivAtOnLocallyL2 volume (fun x ↦ f x + p x)
      (fun x ↦ G i x + classicalFirst w p i x) (w i) U
    exact (H i).add (Hp i)
  have hsum :
      (fun x ↦ f x + p x) =ᵐ[volume.restrict U] fun x ↦ r x + p x :=
    hfr.mono fun x hx ↦ congrArg (fun q : ℝ ↦ q + p x) hx
  exact divergence_eq_zero_of_weak_equationOn w a hU ha (hr.add hp)
    Hsum heq hsum

end SteklovLean.VariableEllipticClassicalPointwise

/-- info: 'SteklovLean.VariableEllipticClassicalPointwise.EquationOn.congr_gradient_ae_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticClassicalPointwise.EquationOn.congr_gradient_ae_on

/-- info: 'SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_equationOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_equationOn

/-- info: 'SteklovLean.VariableEllipticClassicalPointwise.classicalFirst_weak_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticClassicalPointwise.classicalFirst_weak_graph

/-- info: 'SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_weak_equationOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_weak_equationOn

/-- info: 'SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_weak_correction_add_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticClassicalPointwise.divergence_eq_zero_of_weak_correction_add_classical
