module

public import SteklovLean.LocalHaarJacobian

@[expose] public section

/-! # C1 and almost-everywhere pullback through the actual two coordinate maps -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.LocalHaarC1Pullback
open AffineHaarWeakTransport

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

omit [FiniteDimensional ℝ F] in
/-- The actual linear Haar change preserves arbitrary a.e. predicates. -/
theorem ae_linear_iff (ν : Measure F) [ν.IsAddHaarMeasure]
    (ρ : Measure G) [ρ.IsAddHaarMeasure] (L : F ≃L[ℝ] G) (P : G → Prop) :
    (∀ᵐ y ∂ρ, P y) ↔ ∀ᵐ x ∂ν, P (L x) := by
  have H := (affine L 0).measurableEmbedding.ae_map_iff (μ := ν) (p := P)
  rw [map_affine ν ρ L 0,
    Measure.ae_ennreal_smul_measure_iff (haarFactor_pos ν ρ L).ne'] at H
  simpa only [affine_apply, add_zero] using H

/-- Pull back the original scalar a.e. identity and C1 representative
through the genuine linear and nonlinear coordinate changes. -/
theorem pullback (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] (ρ : Measure G) [ρ.IsAddHaarMeasure]
    (K : E ≃L[ℝ] F) (L : F ≃L[ℝ] G) (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ 1 e e.source)
    (hj : ∀ x ∈ e.source, LocalHaarJacobian.jacobian K e x ≠ 0)
    {s : E → ℝ} {r : G → ℝ} {V : Set G} (hV : IsOpen V) (hr : ContDiff ℝ 1 r)
    (hae : ((s ∘ e.symm) ∘ L.symm) =ᵐ[ρ.restrict V] r) :
    let U := e.source ∩ e ⁻¹' (L ⁻¹' V)
    IsOpen U ∧ ContDiffOn ℝ 1 ((r ∘ L) ∘ e) U ∧
      s =ᵐ[μ.restrict U] ((r ∘ L) ∘ e) := by
  intro U
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source
    (hV.preimage L.continuous)
  refine ⟨hU, ?_, ?_⟩
  · exact (hr.comp L.contDiff).comp_contDiffOn (he.mono inter_subset_left)
  · have h0 := (ae_restrict_iff' hV.measurableSet).mp hae
    have h1 := (ae_linear_iff ν ρ L
      (fun y ↦ y ∈ V → ((s ∘ e.symm) ∘ L.symm) y = r y)).mp h0
    have h2 : ∀ᵐ y ∂ν.restrict e.target, L y ∈ V → s (e.symm y) = r (L y) := by
      filter_upwards [ae_restrict_of_ae h1] with y hy
      simpa only [comp_apply, L.symm_apply_apply] using hy
    have h3 := (LocalHaarJacobian.ae_target_iff μ ν K e
      (he.differentiableOn (by simp)) hj
      (fun y ↦ L y ∈ V → s (e.symm y) = r (L y))).mp h2
    have h4 := (ae_restrict_iff' e.open_source.measurableSet).mp h3
    apply (ae_restrict_iff' hU.measurableSet).mpr
    filter_upwards [h4] with x hx hxU
    simpa only [comp_apply, e.left_inv hxU.1] using hx hxU.1 hxU.2

end SteklovLean.LocalHaarC1Pullback

/-- info: 'SteklovLean.LocalHaarC1Pullback.ae_linear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarC1Pullback.ae_linear_iff

/-- info: 'SteklovLean.LocalHaarC1Pullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarC1Pullback.pullback
