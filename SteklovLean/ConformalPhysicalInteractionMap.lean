module

public import SteklovLean.ConformalArticleAsymptoticExtraction
public import SteklovLean.ConformalArticleHarmonicStructure

@[expose] public section

/-!
# The physical interaction map on corrected kernel modes

Once the literal regular coefficient map `d` exists, its restriction to the
geometrically constructed corrected modes defines the article's interaction
map `Q`.  This file proves `q(w_c) = (c,Qc)` and, when the corrected modes
span the physical kernel, identifies `q(K)` with `graph Q`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold
open scoped ContDiff Manifold

namespace SteklovLean.ConformalPhysicalInteractionMap

open ConformalArticleAsymptoticExtraction
open ConformalGlobalAdmissibleSpace
open ConformalGlobalCorrectedModes
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The literal zero-boundary kernel for the same geometry used by the full
asymptotic-data extractor. -/
abbrev KernelSpace (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :=
  paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne G.metric)

/-- Corrected modes with their literal harmonicity, boundary condition and
principal coefficients. -/
abbrev CorrectedModes (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :=
  ConformalGlobalCorrectedModes.Data order R p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric))
    (boundaryRestriction (𝓡∂ 2))

/-- The corrected modes with the codomain presented literally as
`KernelSpace`; this removes only a reducible abbreviation mismatch. -/
def correctedModeMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G) :
    Coefficients J order →ₗ[ℝ] KernelSpace order G :=
  D.modes

/-- Forget the zero-boundary condition while retaining literal membership in
the article's `H`. -/
def kernelToHarmonic (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    KernelSpace order G →ₗ[ℝ] HarmonicSpace order G :=
  zeroBoundaryToHarmonic order R p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric))
    (boundaryRestriction (𝓡∂ 2))

/-- The canonical principal coefficient map on the literal kernel. -/
def kernelPrincipalCoefficientMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    KernelSpace order G →ₗ[ℝ] Coefficients J order :=
  kernelCoefficientMap order R G.standing.radius_pos p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric))
    (boundaryRestriction (𝓡∂ 2))

/-- The physical interaction map: take a corrected mode with principal vector
`c` and read its regular vector `d`. -/
def interactionMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G) :
    Coefficients J order →ₗ[ℝ] Coefficients J order :=
  (regularCoefficientMap order G).comp
    ((kernelToHarmonic order G).comp (correctedModeMap order G D))

/-- A corrected mode has exactly the asymptotic datum `(c,Qc)`. -/
theorem asymptoticDataMap_mode (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (c : Coefficients J order) :
    asymptoticDataMap order G
        (kernelToHarmonic order G (correctedModeMap order G D c)) =
      (c, interactionMap order G D c) := by
  apply Prod.ext
  · change kernelPrincipalCoefficientMap order G (D.modes c) = c
    exact D.kernelCoefficientMap_modes G.standing.radius_pos c
  · rfl

/-- The asymptotic data of the corrected-mode family is exactly `graph Q`. -/
theorem range_modeData_eq_graph (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G) :
    Set.range (fun c : Coefficients J order ↦
      asymptoticDataMap order G
        (kernelToHarmonic order G (correctedModeMap order G D c))) =
      (interactionMap order G D).graph := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    change asymptoticDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D c)) ∈
        (interactionMap order G D).graph
    rw [asymptoticDataMap_mode order G D]
    rfl
  · intro hx
    change x.2 = interactionMap order G D x.1 at hx
    refine ⟨x.1, ?_⟩
    change asymptoticDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D x.1)) = x
    rw [asymptoticDataMap_mode order G D]
    exact Prod.ext rfl hx.symm

/-- Bijectivity of the principal coefficient map makes the corrected modes
span the entire physical kernel. -/
theorem modes_surjective_of_coefficient_bijective (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (hbij : Function.Bijective (kernelPrincipalCoefficientMap order G)) :
    Function.Surjective (correctedModeMap order G D) := by
  intro u
  let c := kernelPrincipalCoefficientMap order G u
  refine ⟨c, hbij.1 ?_⟩
  change kernelPrincipalCoefficientMap order G (D.modes c) =
    kernelPrincipalCoefficientMap order G u
  exact D.kernelCoefficientMap_modes G.standing.radius_pos c

/-- For the actual kernel, `q(K)=graph Q` once the already proved geometric
coefficient bijectivity is supplied. -/
theorem range_kernelData_eq_graph (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (hbij : Function.Bijective (kernelPrincipalCoefficientMap order G)) :
    Set.range (fun u : KernelSpace order G ↦
      asymptoticDataMap order G (kernelToHarmonic order G u)) =
      (interactionMap order G D).graph := by
  have hsurj := modes_surjective_of_coefficient_bijective order G D hbij
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj u
    change asymptoticDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D c)) ∈
        (interactionMap order G D).graph
    rw [asymptoticDataMap_mode order G D]
    rfl
  · intro hx
    change x.2 = interactionMap order G D x.1 at hx
    refine ⟨correctedModeMap order G D x.1, ?_⟩
    change asymptoticDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D x.1)) = x
    rw [asymptoticDataMap_mode order G D]
    exact Prod.ext rfl hx.symm

/-- The geometry constructed earlier in the article supplies a physical
interaction map whose graph is exactly the asymptotic image of the full
zero-boundary kernel.  Thus neither the corrected modes nor coefficient
bijectivity remain external inputs at this stage. -/
theorem exists_interactionMap_with_kernel_graph (order : J → ℕ)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (G : Geometry p R)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M) :
    ∃ D : CorrectedModes order G,
      Function.Bijective (kernelPrincipalCoefficientMap order G) ∧
      Module.finrank ℝ (KernelSpace order G) =
        ∑ l, (2 * order l + 1) ∧
      Set.range (fun u : KernelSpace order G ↦
        asymptoticDataMap order G (kernelToHarmonic order G u)) =
        (interactionMap order G D).graph := by
  obtain ⟨D, hbij, hdim, _hind⟩ :=
    ConformalArticleHarmonicStructure.exists_modes_with_independent_conormals
      order p R G.standing G.chart_smooth G.chart_inverse_smooth hcomponent
      G.metric G.factor G.conformal G.factor_smooth G.factor_pos
  refine ⟨D, hbij, hdim, ?_⟩
  exact range_kernelData_eq_graph order G D hbij

/-- Isotropy of the physical kernel data forces symmetry of the interaction
map in the exact endwise Euclidean pairing.  The future Green-identity step
will discharge precisely the `hisotropic` hypothesis. -/
theorem interactionMap_symmetric_of_kernel_isotropic (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (hisotropic : ∀ u v : KernelSpace order G,
      omega J order
        (asymptoticDataMap order G (kernelToHarmonic order G u))
        (asymptoticDataMap order G (kernelToHarmonic order G v)) = 0) :
    ∀ c d, pairing J order c (interactionMap order G D d) =
      pairing J order (interactionMap order G D c) d := by
  intro c d
  have h := hisotropic (correctedModeMap order G D c)
    (correctedModeMap order G D d)
  rw [asymptoticDataMap_mode, asymptoticDataMap_mode, omega_apply] at h
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact sub_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left hpi)

end SteklovLean.ConformalPhysicalInteractionMap

/-- info: 'SteklovLean.ConformalPhysicalInteractionMap.asymptoticDataMap_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalInteractionMap.asymptoticDataMap_mode

/-- info: 'SteklovLean.ConformalPhysicalInteractionMap.exists_interactionMap_with_kernel_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalInteractionMap.exists_interactionMap_with_kernel_graph

/-- info: 'SteklovLean.ConformalPhysicalInteractionMap.interactionMap_symmetric_of_kernel_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalInteractionMap.interactionMap_symmetric_of_kernel_isotropic
