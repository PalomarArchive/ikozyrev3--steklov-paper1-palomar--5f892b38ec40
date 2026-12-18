module

public import SteklovLean.FullChartBoundaryConormalLocalization
public import SteklovLean.BoundaryLipschitzPeriodization
public import SteklovLean.BoundaryH12MultiplierOperator

@[expose] public section

/-!
# Genuine metric conormal coefficients act boundedly on the local H¹/² carrier

The original C² immersion determines the boundary coefficients. Compact
geometry supplies a cutoff and a support margin. At every sufficiently large
common scale, actual periodization gives Lipschitz circle coefficients, hence
bounded real H¹/² multiplication with its literal almost-everywhere L² reading.
No coefficient regularity, multiplier estimate, or output trace is assumed.
-/

noncomputable section

open Bundle Manifold Set Module Filter Function MeasureTheory
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartConormalMultiplier

open FullChartBoundaryParameter FullChartBoundaryConormalLocalization
open ImmersionCoordinates ImmersionChartConormal FullChartAffineWeakJet
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryLipschitzPeriodization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : M) [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The actual localized physical metric coefficient in the circle
parameter used by the real boundary Fourier traces. -/
def circleCoeff (ψ : ℝ → ℝ) (scale : ℝ) (i : Fin 2) : AddCircle (2 * Real.pi) → ℝ :=
  periodize scale (localizedCoeff e z c F ψ i)

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M] in
theorem circleCoeff_eq_actual (ψ : ℝ → ℝ) (scale : ℝ) (i : Fin 2)
    (θ : AddCircle (2 * Real.pi)) (hθ : ψ (BoundaryLinePeriodization.parameter scale θ) = 1) :
    circleCoeff e z c F ψ scale i θ = conormalCoeff F (halfSpaceBasis e) c i
      (physicalPoint e z c (BoundaryLinePeriodization.parameter scale θ)) :=
  localizedCoeff_eq_of_cutoff_one e z c F ψ i hθ

private theorem cutoff_endpoints_zero {ψ : ℝ → ℝ} {R scale : ℝ}
    (hR : ∀ t ∈ tsupport ψ, ‖t‖ ≤ R) (hfit : R < scale * Real.pi) :
    ψ (-scale * Real.pi) = 0 ∧ ψ (scale * Real.pi) = 0 := by
  have hplus : scale * Real.pi ∉ tsupport ψ := by
    intro h
    have hb := hR _ h
    rw [Real.norm_eq_abs] at hb
    linarith [le_abs_self (scale * Real.pi)]
  have hminus : -scale * Real.pi ∉ tsupport ψ := by
    intro h
    have hb := hR _ h
    rw [neg_mul, norm_neg, Real.norm_eq_abs] at hb
    linarith [le_abs_self (scale * Real.pi)]
  exact ⟨image_eq_zero_of_notMem_tsupport hminus, image_eq_zero_of_notMem_tsupport hplus⟩

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M] in
/-- The support margin controls the cut of the actual angular parameter.
The Lipschitz constant includes the physical scale factor. -/
theorem circleCoeff_lipschitzWith (ψ : ℝ → ℝ) {R scale : ℝ}
    (hR : ∀ t ∈ tsupport ψ, ‖t‖ ≤ R) (hfit : R < scale * Real.pi)
    (i : Fin 2) {L : ℝ≥0} (hL : LipschitzWith L (localizedCoeff e z c F ψ i)) :
    LipschitzWith (L * ‖scale‖₊) (circleCoeff e z c F ψ scale i) := by
  obtain ⟨hm, hp⟩ := cutoff_endpoints_zero hR hfit
  apply periodize_lipschitzWith hL
  simp only [localizedCoeff, hm, hp, zero_mul]

/-- A compact part of the actual physical boundary determines the cutoff
and support margin before the scale or input trace is chosen. At every
larger scale both genuine metric coefficients have bounded H¹/² operators,
whose real L² synthesis is the literal geometric product. -/
theorem exists_geometric_conormal_multipliers
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSV : S ⊆ parameterDomain e z c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ parameterDomain e z c ∧ (∀ᶠ t in 𝓝ˢ S, ψ t = 1) ∧
      ∃ R : ℝ, 0 < R ∧ (∀ t ∈ tsupport ψ, ‖t‖ ≤ R) ∧
        ∀ scale : ℝ, R < scale * Real.pi → ∀ i : Fin 2,
          ∃ T : B12 Unit →L[ℝ] B12 Unit, ∃ C : ℝ, 0 ≤ C ∧
            ∀ f : B12 Unit, ‖T f‖ ^ 2 ≤ C * ‖f‖ ^ 2 ∧
              (i12 (T f) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[AddCircle.haarAddCircle]
                fun θ ↦ circleCoeff e z c F ψ scale i θ *
                  (i12 f () : AddCircle (2 * Real.pi) → ℝ) θ := by
  obtain ⟨ψ, hψ, hψc, hψV, hψone, L, _, _, hcoeff⟩ :=
    exists_localized_conormal_coefficients e z c F hz hS hSV
  obtain ⟨R, hR, hbound⟩ := hψc.isBounded.exists_pos_norm_le
  refine ⟨ψ, hψ, hψc, hψV, hψone, R, hR, hbound, ?_⟩
  intro scale hfit i
  exact BoundaryH12MultiplierOperator.exists_multiplier
    (circleCoeff_lipschitzWith e z c F ψ hbound hfit i (hcoeff i).2.2.1)

end SteklovLean.FullChartConormalMultiplier

section AxiomCheck

/-- info: 'SteklovLean.FullChartConormalMultiplier.circleCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalMultiplier.circleCoeff

/-- info: 'SteklovLean.FullChartConormalMultiplier.circleCoeff_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalMultiplier.circleCoeff_eq_actual

/-- info: 'SteklovLean.FullChartConormalMultiplier.circleCoeff_lipschitzWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalMultiplier.circleCoeff_lipschitzWith

/-- info: 'SteklovLean.FullChartConormalMultiplier.exists_geometric_conormal_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartConormalMultiplier.exists_geometric_conormal_multipliers

end AxiomCheck
