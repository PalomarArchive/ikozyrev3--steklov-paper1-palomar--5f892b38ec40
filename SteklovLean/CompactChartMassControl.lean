module

public import SteklovLean.CompactChartL2Transport
public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.CompactChartMassControl
open CompactChartL2Transport AffineHaarWeakTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
local notation "ν" => Pointwise.riemannianMeasure I μ b

/-- A fixed compact chart reader bounds genuine coordinate mass by physical
mass for arbitrary L2 representatives. No scalar continuity is required. -/
theorem exists_bound (c : M) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : M → ℝ),
      MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' K)) →
      MemLp (fun y ↦ f ((extChartAt I c).symm y)) 2 (μ.restrict K) ∧
      (∫ y in K, (f ((extChartAt I c).symm y))^2 ∂μ) ≤
        B * ∫ p in (extChartAt I c).symm '' K, (f p)^2 ∂ν := by
  let L := chartLpToHaarL2 I μ b c (fun _ : M ↦ 1) continuous_const
    (fun _ ↦ zero_lt_one) 0 hK hKT
  have hw : (ν).withDensity (Pointwise.wt (fun _ : M ↦ 1) 0) = ν := by
    rw [Pointwise.wt_one]
    exact withDensity_one
  refine ⟨‖L‖^2, sq_nonneg _, ?_⟩
  intro f hf
  have hf' : MemLp f 2 (((ν).withDensity (Pointwise.wt (fun _ : M ↦ 1) 0)).restrict
      ((extChartAt I c).symm '' K)) := by rw [hw]; exact hf
  let z := L (hf'.toLp f)
  have hz : (z : E → ℝ) =ᵐ[μ.restrict K] fun y ↦ f ((extChartAt I c).symm y) :=
    chartLpToHaarL2_toLp_coe_ae I μ b c continuous_const (fun _ ↦ zero_lt_one) 0 hK hKT hf'
  refine ⟨(Lp.memLp z).ae_eq hz, ?_⟩
  have he : (∫ y in K, (f ((extChartAt I c).symm y))^2 ∂μ) = ‖z‖^2 := by
    rw [Lp.norm_def, MS.eLpNorm_toReal_sq (Lp.memLp z)]
    exact integral_congr_ae (hz.symm.mono fun y hy ↦ congrArg (fun r : ℝ ↦ r^2) hy)
  have hn : ‖hf'.toLp f‖^2 = ∫ p in (extChartAt I c).symm '' K, (f p)^2 ∂ν := by
    rw [Lp.norm_toLp, MS.eLpNorm_toReal_sq hf', hw]
  rw [he, ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (σ : Measure V) [σ.IsAddHaarMeasure] (L : E ≃L[ℝ] V) (a : V)

/-- Actual affine-centered mass control keeps the INVERSE Haar factor.
The geometric constant is fixed before every physical L2 scalar. -/
theorem exists_affine_bound (c : M) {K : Set V} (hK : IsCompact K)
    (hKT : K ⊆ (affine L a).symm ⁻¹' (extChartAt I c).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : M → ℝ),
      MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' ((affine L a).symm '' K))) →
      MemLp (fun y ↦ f ((extChartAt I c).symm ((affine L a).symm y))) 2 (σ.restrict K) ∧
      (∫ y in K, (f ((extChartAt I c).symm ((affine L a).symm y)))^2 ∂σ) ≤
        B * ∫ p in (extChartAt I c).symm '' ((affine L a).symm '' K), (f p)^2 ∂ν := by
  let T := affine L a
  have hB : IsCompact (T.symm '' K) := hK.image T.symm.continuous
  have hBT : T.symm '' K ⊆ (extChartAt I c).target := by
    rintro y ⟨x, hx, rfl⟩
    exact hKT hx
  obtain ⟨B, hB0, hbound⟩ := exists_bound I μ b c hB hBT
  have hh : 0 < (haarFactor μ σ L).toReal :=
    ENNReal.toReal_pos (haarFactor_pos μ σ L).ne' (haarFactor_ne_top μ σ L)
  refine ⟨(haarFactor μ σ L).toReal⁻¹ * B, mul_nonneg (inv_nonneg.mpr hh.le) hB0, ?_⟩
  intro f hf
  obtain ⟨hm, hb⟩ := hbound f hf
  have hmem := (AffineRestrictedIntegration.memLp μ σ L a (T.symm '' K)
    (fun y ↦ f ((extChartAt I c).symm y)) 2).mp hm
  have himage : T '' (T.symm '' K) = K := by
    rw [Set.image_image]
    simp only [Homeomorph.apply_symm_apply, Set.image_id']
  change MemLp (fun y ↦ f ((extChartAt I c).symm (T.symm y))) 2 (σ.restrict (T '' (T.symm '' K))) at hmem
  rw [himage] at hmem
  refine ⟨hmem, ?_⟩
  have hi := (AffineRestrictedIntegration.integrable_integral μ σ L a (T.symm '' K)
    (fun y ↦ (f ((extChartAt I c).symm y))^2)).2
  change (∫ y in T.symm '' K, (f ((extChartAt I c).symm y))^2 ∂μ) =
    (haarFactor μ σ L).toReal *
      ∫ y in T '' (T.symm '' K), (f ((extChartAt I c).symm (T.symm y)))^2 ∂σ at hi
  rw [himage] at hi
  calc
    _ = (haarFactor μ σ L).toReal⁻¹ *
        (∫ y in T.symm '' K, (f ((extChartAt I c).symm y))^2 ∂μ) := by
      rw [hi, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
    _ ≤ (haarFactor μ σ L).toReal⁻¹ *
        (B * ∫ p in (extChartAt I c).symm '' (T.symm '' K), (f p)^2 ∂ν) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hh.le)
    _ = _ := (mul_assoc _ _ _).symm

end SteklovLean.CompactChartMassControl

/-- info: 'SteklovLean.CompactChartMassControl.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartMassControl.exists_bound

/-- info: 'SteklovLean.CompactChartMassControl.exists_affine_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartMassControl.exists_affine_bound
