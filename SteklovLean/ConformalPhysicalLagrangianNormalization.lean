module

public import SteklovLean.ConformalBoundedAsymptoticSurjectivity
public import SteklovLean.ConformalKernelIsotropy
public import SteklovLean.ConformalLagrangianDictionary
public import SteklovLean.ConformalPhysicalDtNSymmetry
public import SteklovLean.ConformalPhysicalSpectralRealization

@[expose] public section

/-!
# Physical Lagrangian normalizations

This module identifies the article's literal asymptotic data and genuine
harmonic extensions with the finite-dimensional Lagrangian dictionary.  In
particular it proves the exact Green coefficient formula for every admissible
harmonic field, not only for the bounded reference lift.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

open Bundle InnerProductSpace Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold

namespace SteklovLean.ConformalPhysicalLagrangianNormalization

open ConformalArticleAsymptoticExtraction
open ConformalBoundedAsymptoticSurjectivity
open ConformalGlobalAdmissibleSpace
open ConformalHarmonicSelection
open ConformalHarmonicSelectionParametrization
open ConformalKernelIsotropy
open ConformalKreinClassification
open ConformalLagrangianDictionary
open ConformalPhysicalConormalDecomposition
open ConformalPhysicalGram
open ConformalPhysicalInteractionMap
open ConformalSmoothBoundaryData
open ConformalSmoothBoundaryL2
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Flattened principal coefficients, in the Euclidean carrier used by the
physical transpose `Psi^T`. -/
def euclideanPrincipalMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ] EuclideanCoefficients J order :=
  (coefficientLinearEquiv J order).symm.toLinearMap.comp
    (principalCoefficientMap order G)

/-- Flattened regular coefficients. -/
def euclideanRegularMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ] EuclideanCoefficients J order :=
  (coefficientLinearEquiv J order).symm.toLinearMap.comp
    (regularCoefficientMap order G)

/-- The literal asymptotic-data map in its canonical Euclidean presentation. -/
def euclideanDataMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ]
      EuclideanCoefficients J order × EuclideanCoefficients J order :=
  (euclideanPrincipalMap order G).prod (euclideanRegularMap order G)

/-- The physical interaction map conjugated by coefficient flattening. -/
def euclideanInteractionMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G) :
    EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order :=
  (coefficientLinearEquiv J order).symm.toLinearMap.comp
    ((interactionMap order G D).comp
      (coefficientLinearEquiv J order).toLinearMap)

/-- The endwise pairing is exactly the Euclidean inner product after
flattening. -/
theorem pairing_eq_inner
    (order : J → ℕ) (c d : Coefficients J order) :
    pairing J order c d =
      inner ℝ ((coefficientLinearEquiv J order).symm c)
        ((coefficientLinearEquiv J order).symm d) := by
  classical
  unfold ConformalVariableOrderAsymptoticData.pairing
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  change (∑ n, c l n * d l n) = ∑ n, d l n * c l n
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The genuine physical interaction map is symmetric on the Euclidean
coefficient carrier. -/
theorem euclideanInteractionMap_symmetric
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (horder : ∀ l, 1 ≤ order l) :
    (euclideanInteractionMap order G D).IsSymmetric := by
  intro c d
  have h := interactionMap_symmetric order G D horder
    (coefficientLinearEquiv J order c)
    (coefficientLinearEquiv J order d)
  rw [pairing_eq_inner order, pairing_eq_inner order] at h
  change inner ℝ
      ((coefficientLinearEquiv J order).symm
        (interactionMap order G D (coefficientLinearEquiv J order c))) d =
    inner ℝ c
      ((coefficientLinearEquiv J order).symm
        (interactionMap order G D (coefficientLinearEquiv J order d)))
  exact h.symm

/-- Every admissible harmonic field satisfies the exact Green coefficient
formula `d = -(2*pi)^(-1) Psi^T(trace u) + Qc`. -/
theorem euclideanRegular_formula
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G) (u : HarmonicSpace order G) :
    euclideanRegularMap order G u =
      (-(2 * Real.pi)⁻¹) •
        coreTranspose
          (toL2 (metricAtOne G.metric) (boundaryCompact G))
          (psi G.metric (boundaryCompact G) D)
          (boundaryTrace order R p G.metric u) +
        euclideanInteractionMap order G D
          (euclideanPrincipalMap order G u) := by
  let f := boundaryTrace order R p G.metric u
  let c := euclideanPrincipalMap order G u
  have hdec := decomposition order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos D u
  have hreg := congrArg (euclideanRegularMap order G) hdec
  rw [map_add] at hreg
  rw [hreg]
  have href := regularCoefficient_referenceHarmonicLift
    order G horder hcomponent D f
  change euclideanRegularMap order G
      (referenceHarmonicLift order G hcomponent f) =
    (-(2 * Real.pi)⁻¹) •
      coreTranspose
        (toL2 (metricAtOne G.metric) (boundaryCompact G))
        (psi G.metric (boundaryCompact G) D) f at href
  have hmode := asymptoticDataMap_mode order G D
    (coefficientLinearEquiv J order c)
  have hmodeReg := congrArg Prod.snd hmode
  change regularCoefficientMap order G
      (modeToPaper order R p G.metric D c) =
    coefficientLinearEquiv J order
      (euclideanInteractionMap order G D c) at hmodeReg
  have hmodeRegE := congrArg (coefficientLinearEquiv J order).symm hmodeReg
  simp only [LinearEquiv.symm_apply_apply] at hmodeRegE
  change euclideanRegularMap order G
      (modeToPaper order R p G.metric D c) =
    euclideanInteractionMap order G D c at hmodeRegE
  have hc : coefficients order R p G.metric G.standing.radius_pos u = c := rfl
  rw [hc, hmodeRegE]
  change euclideanRegularMap order G
      (referenceHarmonicLift order G hcomponent f) +
        euclideanInteractionMap order G D c =
    (-(2 * Real.pi)⁻¹) •
        coreTranspose
          (toL2 (metricAtOne G.metric) (boundaryCompact G))
          (psi G.metric (boundaryCompact G) D) f +
      euclideanInteractionMap order G D c
  rw [href]

/-- The harmonic extension with prescribed boundary trace and Euclidean
principal vector. -/
def extensionWithPrincipal
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (f : smoothBoundaryData (M := M))
    (c : EuclideanCoefficients J order) : HarmonicSpace order G :=
  referenceHarmonicLift order G hcomponent f +
    modeToPaper order R p G.metric D c

@[simp] theorem boundaryTrace_extensionWithPrincipal
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (f : smoothBoundaryData (M := M))
    (c : EuclideanCoefficients J order) :
    boundaryTrace order R p G.metric
      (extensionWithPrincipal order G hcomponent D f c) = f := by
  unfold extensionWithPrincipal
  rw [map_add]
  have href := trace_reference order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos f
  change boundaryTrace order R p G.metric
      (referenceHarmonicLift order G hcomponent f) = f at href
  rw [href, boundaryTrace_mode, add_zero]

@[simp] theorem euclideanPrincipal_extensionWithPrincipal
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (f : smoothBoundaryData (M := M))
    (c : EuclideanCoefficients J order) :
    euclideanPrincipalMap order G
      (extensionWithPrincipal order G hcomponent D f c) = c := by
  unfold extensionWithPrincipal euclideanPrincipalMap
  change coefficients order R p G.metric G.standing.radius_pos
      (referenceHarmonicLift order G hcomponent f +
        modeToPaper order R p G.metric D c) = c
  rw [map_add]
  have href := coefficients_reference order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos f
  change coefficients order R p G.metric G.standing.radius_pos
      (referenceHarmonicLift order G hcomponent f) = 0 at href
  rw [href, coefficients_mode, zero_add]

/-- Every admissible harmonic field is exactly the extension determined by
its literal trace and principal coefficients. -/
theorem eq_extensionWithPrincipal
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G) (u : HarmonicSpace order G) :
    u = extensionWithPrincipal order G hcomponent D
      (boundaryTrace order R p G.metric u) (euclideanPrincipalMap order G u) := by
  exact decomposition order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos D u

/-- Exact Euclidean asymptotic data of the extension with prescribed trace
and principal vector. -/
theorem euclideanData_extensionWithPrincipal
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (f : smoothBoundaryData (M := M))
    (c : EuclideanCoefficients J order) :
    euclideanDataMap order G
        (extensionWithPrincipal order G hcomponent D f c) =
      (c, (-(2 * Real.pi)⁻¹) •
          coreTranspose
            (toL2 (metricAtOne G.metric) (boundaryCompact G))
            (psi G.metric (boundaryCompact G) D) f +
        euclideanInteractionMap order G D c) := by
  apply Prod.ext
  · exact euclideanPrincipal_extensionWithPrincipal order G hcomponent D f c
  · change euclideanRegularMap order G
      (extensionWithPrincipal order G hcomponent D f c) = _
    rw [euclideanRegular_formula order G horder hcomponent D,
      boundaryTrace_extensionWithPrincipal,
      euclideanPrincipal_extensionWithPrincipal]

/-- The literal Euclidean data map is onto. -/
theorem euclideanDataMap_surjective
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G) :
    Function.Surjective (euclideanDataMap order G) := by
  intro x
  obtain ⟨u, hu⟩ := asymptoticDataMap_surjective
    order G horder hcomponent D
      (coefficientLinearEquiv J order x.1,
        coefficientLinearEquiv J order x.2)
  refine ⟨u, ?_⟩
  apply Prod.ext
  · exact congrArg (fun y : Data J order ↦
      (coefficientLinearEquiv J order).symm y.1) hu
  · exact congrArg (fun y : Data J order ↦
      (coefficientLinearEquiv J order).symm y.2) hu

/-- Exact asymptotic data formula for an arbitrary literal admissible
harmonic field. -/
theorem euclideanData_formula
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G) (u : HarmonicSpace order G) :
    euclideanDataMap order G u =
      (euclideanPrincipalMap order G u,
        (-(2 * Real.pi)⁻¹) •
          coreTranspose
            (toL2 (metricAtOne G.metric) (boundaryCompact G))
            (psi G.metric (boundaryCompact G) D)
            (boundaryTrace order R p G.metric u) +
          euclideanInteractionMap order G D
            (euclideanPrincipalMap order G u)) := by
  apply Prod.ext
  · rfl
  · exact euclideanRegular_formula order G horder hcomponent D u

/-- A subspace selects exactly one genuine admissible harmonic extension of
every smooth boundary datum iff it complements the physical kernel graph. -/
theorem unique_extension_iff_isCompl
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (L : Submodule ℝ
      (EuclideanCoefficients J order × EuclideanCoefficients J order)) :
    (∀ f : smoothBoundaryData (M := M), ∃! u : HarmonicSpace order G,
      boundaryTrace order R p G.metric u = f ∧
        euclideanDataMap order G u ∈ L) ↔
      IsCompl (euclideanInteractionMap order G D).graph L := by
  let T := coreTranspose
    (toL2 (metricAtOne G.metric) (boundaryCompact G))
    (psi G.metric (boundaryCompact G) D)
  have hT : Function.Surjective T :=
    transpose_surjective G.metric (boundaryCompact G) D hcomponent
      G.standing.radius_pos
  rw [← unique_selection_iff_isCompl
    (euclideanInteractionMap order G D) L T hT]
  constructor
  · intro hu f
    obtain ⟨u, ⟨hutrace, huL⟩, huuniq⟩ := hu f
    let c := euclideanPrincipalMap order G u
    refine ⟨c, ?_, ?_⟩
    · have hdata := euclideanData_formula order G horder hcomponent D u
      rw [hutrace] at hdata
      change (c, (-(2 * Real.pi)⁻¹) • T f +
        euclideanInteractionMap order G D c) ∈ L
      rw [← hdata]
      exact huL
    · intro c' hc'L
      let u' := extensionWithPrincipal order G hcomponent D f c'
      have hu'trace := boundaryTrace_extensionWithPrincipal
        order G hcomponent D f c'
      have hu'data := euclideanData_extensionWithPrincipal
        order G horder hcomponent D f c'
      have hu'L : euclideanDataMap order G u' ∈ L := hu'data.symm ▸ hc'L
      have huu' := huuniq u' ⟨hu'trace, hu'L⟩
      change c' = c
      have hp := congrArg (euclideanPrincipalMap order G) huu'
      simpa only [u', c,
        euclideanPrincipal_extensionWithPrincipal] using hp
  · intro hc f
    obtain ⟨c, hcL, hcuniq⟩ := hc f
    let u := extensionWithPrincipal order G hcomponent D f c
    have hutrace := boundaryTrace_extensionWithPrincipal
      order G hcomponent D f c
    have hudata := euclideanData_extensionWithPrincipal
      order G horder hcomponent D f c
    refine ⟨u, ⟨hutrace, hudata.symm ▸ hcL⟩, ?_⟩
    intro v hv
    let c' := euclideanPrincipalMap order G v
    have hvdata := euclideanData_formula order G horder hcomponent D v
    rw [hv.1] at hvdata
    have hc'L :
        (c', (-(2 * Real.pi)⁻¹) • T f +
          euclideanInteractionMap order G D c') ∈ L := hvdata ▸ hv.2
    have hcc' : c' = c := hcuniq c' hc'L
    calc
      v = extensionWithPrincipal order G hcomponent D
          (boundaryTrace order R p G.metric v) c' :=
        eq_extensionWithPrincipal order G hcomponent D v
      _ = u := by rw [hv.1, hcc']

/-- Substitution of the genuine physical asymptotic-data formula into the
article's normalization gives exactly the Krein coefficient rule, including
the sign and the factor `2*pi`. -/
theorem extension_data_mem_physical_normalization
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (f : smoothBoundaryData (M := M)) (c : EuclideanCoefficients J order) :
    euclideanDataMap order G
        (extensionWithPrincipal order G hcomponent D f c) ∈
      normalization (euclideanInteractionMap order G D) M₀ ↔
    c = M₀ (coreTranspose
      (toL2 (metricAtOne G.metric) (boundaryCompact G))
      (psi G.metric (boundaryCompact G) D) f) := by
  rw [euclideanData_extensionWithPrincipal order G horder hcomponent D]
  exact extension_data_mem_normalization
    (euclideanInteractionMap order G D) M₀ c
      (coreTranspose
        (toL2 (metricAtOne G.metric) (boundaryCompact G))
        (psi G.metric (boundaryCompact G) D) f)

/-- Literal matrix classification of the Lagrangian complements of the
physical kernel-data graph. -/
theorem physical_matrix_lagrangian_dictionary
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (D : CorrectedModes order G)
    [DecidableEq (ModeIndex J order)]
    (L : Submodule ℝ
      (EuclideanCoefficients J order × EuclideanCoefficients J order)) :
    (IsCompl (euclideanInteractionMap order G D).graph L ∧
        IsLagrangian ConformalLagrangianDictionary.omega L) ↔
      ∃! M₀ : Matrix (ModeIndex J order) (ModeIndex J order) ℝ,
        M₀.IsSymm ∧ L = normalization
          (euclideanInteractionMap order G D) M₀.toEuclideanLin := by
  classical
  exact matrix_lagrangian_dictionary
    (euclideanInteractionMap order G D)
    (euclideanInteractionMap_symmetric order G D horder) L

/-- The conormal of any extension satisfying the physical normalization is
the article's literal smooth Krein operator `S_M`. -/
theorem normalized_extension_normal_eq_smoothAction
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (f : smoothBoundaryData (M := M)) (u : HarmonicSpace order G)
    (htrace : boundaryTrace order R p G.metric u = f)
    (hdata : euclideanDataMap order G u ∈
      normalization (euclideanInteractionMap order G D) M₀) :
    normalTrace order R p G.metric u =
      ConformalPhysicalSpectralRealization.smoothAction p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) D M₀ f := by
  let c := euclideanPrincipalMap order G u
  let T := coreTranspose
    (toL2 (metricAtOne G.metric) (boundaryCompact G))
    (psi G.metric (boundaryCompact G) D)
  have hformula := euclideanData_formula order G horder hcomponent D u
  rw [htrace] at hformula
  have hmem : (c, (-(2 * Real.pi)⁻¹) • T f +
      euclideanInteractionMap order G D c) ∈
        normalization (euclideanInteractionMap order G D) M₀ := by
    simpa only [c, T] using hformula ▸ hdata
  have hc : c = M₀ (T f) :=
    (extension_data_mem_normalization
      (euclideanInteractionMap order G D) M₀ c (T f)).mp hmem
  have hdec := eq_extensionWithPrincipal order G hcomponent D u
  rw [htrace] at hdec
  rw [hdec]
  unfold extensionWithPrincipal
  rw [map_add]
  have href := normal_reference order p R G.standing G.chart_smooth
    G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
    hcomponent G.factor_pos f
  change normalTrace order R p G.metric
      (referenceHarmonicLift order G hcomponent f) =
    ConformalPhysicalDtN.dtn p R G.standing G.chart_smooth
      G.chart_inverse_smooth hcomponent G.metric G.factor G.conformal
      G.factor_smooth G.factor_pos f at href
  have hc' : euclideanPrincipalMap order G u = M₀ (T f) := by
    simpa only [c] using hc
  rw [href, normalTrace_mode, hc']
  rfl

/-- On a physical kernel complement, symmetry of the genuine conormal
operator of a harmonic selection is equivalent to Lagrangianity. -/
theorem symmetric_normal_iff_lagrangian
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (D : CorrectedModes order G)
    (L : Submodule ℝ
      (EuclideanCoefficients J order × EuclideanCoefficients J order))
    (hL : IsCompl (euclideanInteractionMap order G D).graph L)
    (W : smoothBoundaryData (M := M) →ₗ[ℝ] HarmonicSpace order G)
    (hW : ∀ f, boundaryTrace order R p G.metric (W f) = f)
    (hWL : ∀ f, euclideanDataMap order G (W f) ∈ L) :
    (∀ f h, pairing (metricAtOne G.metric) (boundaryCompact G)
        (normalTrace order R p G.metric (W f)) h =
      pairing (metricAtOne G.metric) (boundaryCompact G)
        f (normalTrace order R p G.metric (W h))) ↔
      IsLagrangian ConformalLagrangianDictionary.omega L := by
  let a := toL2 (metricAtOne G.metric) (boundaryCompact G)
  let S₀ := ConformalPhysicalDtN.dtn p R G.standing G.chart_smooth
    G.chart_inverse_smooth hcomponent G.metric G.factor G.conformal
    G.factor_smooth G.factor_pos
  let Ψ := psi G.metric (boundaryCompact G) D
  let C := (euclideanPrincipalMap order G).comp W
  have hQ := euclideanInteractionMap_symmetric order G D horder
  have hΨ : Function.Injective Ψ :=
    psi_injective G.metric (boundaryCompact G) D hcomponent
      G.standing.radius_pos
  have hcore : LinearMap.range Ψ.toLinearMap ≤ LinearMap.range a :=
    range_psi_le G.metric (boundaryCompact G) D
  have hS₀ : ∀ f h, inner ℝ ((a.comp S₀) f) (a h) =
      inner ℝ (a f) ((a.comp S₀) h) := by
    intro f h
    change pairing (metricAtOne G.metric) (boundaryCompact G) (S₀ f) h =
      pairing (metricAtOne G.metric) (boundaryCompact G) f (S₀ h)
    exact ConformalPhysicalDtNSymmetry.symmetric p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) f h
  have hdata : ∀ f, (C f,
      (-(2 * Real.pi)⁻¹) • coreTranspose a Ψ f +
        euclideanInteractionMap order G D (C f)) ∈ L := by
    intro f
    have hf := euclideanData_formula order G horder hcomponent D (W f)
    rw [hW f] at hf
    have hfL := hf ▸ hWL f
    simpa only [C, a, Ψ, LinearMap.comp_apply] using hfL
  have hnormal (f : smoothBoundaryData (M := M)) :
      a (normalTrace order R p G.metric (W f)) =
        (a.comp S₀) f + Ψ (C f) := by
    have hN := normal_operator_eq order p R G.standing G.chart_smooth
      G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
      hcomponent G.factor_pos D W hW
    have hNf := congrArg
      (fun A : smoothBoundaryData (M := M) →ₗ[ℝ]
        smoothBoundaryData (M := M) ↦ A f) hN
    change normalTrace order R p G.metric (W f) =
      S₀ f + normalModes G.metric D
        (coefficientLinearEquiv J order (C f)) at hNf
    rw [hNf, map_add]
    change a (S₀ f) + _ = _
    rw [psi_apply]
    rfl
  change (∀ f h, inner ℝ
      (a (normalTrace order R p G.metric (W f))) (a h) =
    inner ℝ (a f) (a (normalTrace order R p G.metric (W h)))) ↔ _
  simp_rw [hnormal]
  exact symmetric_selection_iff_lagrangian
    (euclideanInteractionMap order G D) hQ L hL a (a.comp S₀) Ψ
      hΨ hcore hS₀ C hdata

end SteklovLean.ConformalPhysicalLagrangianNormalization

/-! Axiom audit. -/

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.euclideanRegular_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.euclideanRegular_formula

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.euclideanDataMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.euclideanDataMap_surjective

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.unique_extension_iff_isCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.unique_extension_iff_isCompl

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.extension_data_mem_physical_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.extension_data_mem_physical_normalization

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.physical_matrix_lagrangian_dictionary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.physical_matrix_lagrangian_dictionary

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.normalized_extension_normal_eq_smoothAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.normalized_extension_normal_eq_smoothAction

/-- info: 'SteklovLean.ConformalPhysicalLagrangianNormalization.symmetric_normal_iff_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalLagrangianNormalization.symmetric_normal_iff_lagrangian
