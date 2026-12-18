module

public import SteklovLean.LocalHaarC1Pullback

@[expose] public section

/-! # Pullback from an open C1 reading domain -/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.LocalHaarC1OnPullback
open AffineHaarWeakTransport

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- Pull back the original scalar a.e. identity and a representative C1 only
on its open domain through the genuine linear and nonlinear coordinate changes. -/
theorem pullback (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] (ρ : Measure G) [ρ.IsAddHaarMeasure]
    (K : E ≃L[ℝ] F) (L : F ≃L[ℝ] G) (e : OpenPartialHomeomorph E F)
    (he : ContDiffOn ℝ 1 e e.source)
    (hj : ∀ x ∈ e.source, LocalHaarJacobian.jacobian K e x ≠ 0)
    {s : E → ℝ} {r : G → ℝ} {V : Set G} (hV : IsOpen V) (hr : ContDiffOn ℝ 1 r V)
    (hae : ((s ∘ e.symm) ∘ L.symm) =ᵐ[ρ.restrict V] r) :
    let U := e.source ∩ e ⁻¹' (L ⁻¹' V)
    IsOpen U ∧ ContDiffOn ℝ 1 ((r ∘ L) ∘ e) U ∧
      s =ᵐ[μ.restrict U] ((r ∘ L) ∘ e) := by
  intro U
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source
    (hV.preimage L.continuous)
  refine ⟨hU, ?_, ?_⟩
  · exact hr.comp (L.contDiff.contDiffOn.comp (he.mono inter_subset_left)
      (fun _ _ ↦ Set.mem_univ _)) (fun _ hx ↦ hx.2)
  · have h0 := (ae_restrict_iff' hV.measurableSet).mp hae
    have h1 := (LocalHaarC1Pullback.ae_linear_iff ν ρ L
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

end SteklovLean.LocalHaarC1OnPullback

/-- info: 'SteklovLean.LocalHaarC1OnPullback.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarC1OnPullback.pullback
