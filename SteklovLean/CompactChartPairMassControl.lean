module

public import SteklovLean.CompactChartMassControl
public import SteklovLean.ClassicalDifferentialChartLimit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.CompactChartPairMassControl
open AffineHaarWeakTransport InvariantFieldChartLimits

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (σ : Measure V) [σ.IsAddHaarMeasure] (L : E ≃L[ℝ] V) (a : V)
local notation "ν" => Pointwise.riemannianMeasure I μ b

/-- A geometric constant controls the actual affine scalar and covector
readings by physical scalar mass and global intrinsic covector energy.
Only L2 membership of the actual coordinate components is needed; no
continuity or separate representative of the covector is introduced. -/
theorem exists_bound (c : M) {K : Set V} (hK : IsCompact K)
    (hKT : K ⊆ (affine L a).symm ⁻¹' (extChartAt I c).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
      MemLp f 2 ((ν).restrict ((extChartAt I c).symm '' ((affine L a).symm '' K))) →
      MemLp (fun p ↦ ‖G p‖) 2 ν →
      (∀ i, MemLp (fun x ↦ gradientFieldChartReading I b c G i ((affine L a).symm x))
        2 (σ.restrict K)) →
      (∫ x in K, (f ((extChartAt I c).symm ((affine L a).symm x)))^2 ∂σ) +
        (∑ i, ∫ x in K, (gradientFieldChartReading I b c G i ((affine L a).symm x))^2 ∂σ) ≤
        B * ((∫ p in (extChartAt I c).symm '' ((affine L a).symm '' K), (f p)^2 ∂ν) +
          ∫ p, ‖G p‖^2 ∂ν) := by
  classical
  let T := affine L a
  let S := (extChartAt I c).symm '' (T.symm '' K)
  have hKT' : T.symm '' K ⊆ (extChartAt I c).target := by
    rintro y ⟨x, hx, rfl⟩
    exact hKT hx
  have hS : IsCompact S := (hK.image T.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hKT')
  have hSc : S ⊆ (chartAt H c).source := by
    rintro p ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (hKT' hy)
  choose D hD hframe using fun i : Fin 2 ↦
    ClosableManifold.exists_bound_norm_frame I c b i hS hSc
  obtain ⟨B, hB, hbound⟩ := CompactChartMassControl.exists_affine_bound I μ b σ L a c hK hKT
  have hDs : 0 ≤ ∑ i, (D i)^2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨B * (1 + ∑ i, (D i)^2), mul_nonneg hB (by linarith), ?_⟩
  intro f G hf hG hJ
  have hfBound := (hbound f hf).2
  obtain ⟨hgMem, hgBound⟩ := hbound (fun p ↦ ‖G p‖) (hG.restrict S)
  have hgGlobal : (∫ p in S, ‖G p‖^2 ∂ν) ≤ ∫ p, ‖G p‖^2 ∂ν :=
    setIntegral_le_integral hG.integrable_sq (Eventually.of_forall fun p ↦ sq_nonneg _)
  have hg : (∫ x in K, ‖G ((extChartAt I c).symm (T.symm x))‖^2 ∂σ) ≤
      B * ∫ p, ‖G p‖^2 ∂ν := hgBound.trans (mul_le_mul_of_nonneg_left hgGlobal hB)
  have hpoint (i : Fin 2) (x : V) (hx : x ∈ K) :
      (gradientFieldChartReading I b c G i (T.symm x))^2 ≤
        (D i)^2 * ‖G ((extChartAt I c).symm (T.symm x))‖^2 := by
    let p := (extChartAt I c).symm (T.symm x)
    have hp : p ∈ S := ⟨T.symm x, ⟨x, hx, rfl⟩, rfl⟩
    have hnorm : ‖gradientFieldChartReading I b c G i (T.symm x)‖ ≤ D i * ‖G p‖ := by
      dsimp only [gradientFieldChartReading]
      rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame I b c p
        (by simpa only [extChartAt_source] using hSc hp) i]
      exact ((G p).le_opNorm _).trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hframe i p hp) (norm_nonneg (G p)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  have hslot (i : Fin 2) :
      (∫ x in K, (gradientFieldChartReading I b c G i (T.symm x))^2 ∂σ) ≤
        (D i)^2 * (B * ∫ p, ‖G p‖^2 ∂ν) := by
    calc
      _ ≤ ∫ x in K, (D i)^2 * ‖G ((extChartAt I c).symm (T.symm x))‖^2 ∂σ :=
        integral_mono_ae (hJ i).integrable_sq (hgMem.integrable_sq.const_mul _)
          ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hpoint i x hx)
      _ = (D i)^2 * ∫ x in K, ‖G ((extChartAt I c).symm (T.symm x))‖^2 ∂σ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hslot i)
  rw [← Finset.sum_mul] at hs
  have hfn : 0 ≤ ∫ p in S, (f p)^2 ∂ν := integral_nonneg fun p ↦ sq_nonneg _
  have hgn : 0 ≤ ∫ p, ‖G p‖^2 ∂ν := integral_nonneg fun p ↦ sq_nonneg _
  have htotal := add_le_add hfBound hs
  nlinarith only [htotal, mul_nonneg hB hgn, mul_nonneg (mul_nonneg hB hDs) hfn]

/-- One compact chart buffer fixes the scalar-density and frame constants
for every measurable subset of that buffer.  The actual coordinate fields
only need `L²` membership on the smaller set on which they are integrated.
This quantifier order is useful when the smaller set is the support of a
cutoff chosen later. -/
theorem exists_bound_on_subsets (c : M) {K₀ : Set V} (hK₀ : IsCompact K₀)
    (hK₀T : K₀ ⊆ (affine L a).symm ⁻¹' (extChartAt I c).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {K : Set V}, MeasurableSet K → K ⊆ K₀ →
      ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ),
      MemLp f 2 ((ν).restrict
        ((extChartAt I c).symm '' ((affine L a).symm '' K₀))) →
      MemLp (fun p ↦ ‖G p‖) 2 ν →
      (∀ i, MemLp
        (fun x ↦ gradientFieldChartReading I b c G i ((affine L a).symm x))
        2 (σ.restrict K)) →
      (∫ x in K,
          (f ((extChartAt I c).symm ((affine L a).symm x))) ^ 2 ∂σ) +
        (∑ i, ∫ x in K,
          (gradientFieldChartReading I b c G i ((affine L a).symm x)) ^ 2 ∂σ) ≤
        B * ((∫ p in
            (extChartAt I c).symm '' ((affine L a).symm '' K₀),
              (f p) ^ 2 ∂ν) + ∫ p, ‖G p‖ ^ 2 ∂ν) := by
  classical
  let T := affine L a
  let S₀ := (extChartAt I c).symm '' (T.symm '' K₀)
  have hK₀T' : T.symm '' K₀ ⊆ (extChartAt I c).target := by
    rintro y ⟨x, hx, rfl⟩
    exact hK₀T hx
  have hS₀ : IsCompact S₀ :=
    (hK₀.image T.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hK₀T')
  have hS₀c : S₀ ⊆ (chartAt H c).source := by
    rintro p ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (hK₀T' hy)
  choose D hD hframe using fun i : Fin 2 ↦
    ClosableManifold.exists_bound_norm_frame I c b i hS₀ hS₀c
  obtain ⟨B, hB, hbound⟩ :=
    CompactChartMassControl.exists_affine_bound
      I μ b σ L a c hK₀ hK₀T
  have hDs : 0 ≤ ∑ i, (D i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine ⟨B * (1 + ∑ i, (D i) ^ 2),
    mul_nonneg hB (by linarith), ?_⟩
  intro K hKm hKK₀ f G hf hG hJ
  obtain ⟨hfMem₀, hfBound₀⟩ := hbound f hf
  have hfMono :
      (∫ x in K,
          (f ((extChartAt I c).symm (T.symm x))) ^ 2 ∂σ) ≤
        ∫ x in K₀,
          (f ((extChartAt I c).symm (T.symm x))) ^ 2 ∂σ :=
    setIntegral_mono_set hfMem₀.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun x hx ↦ hKK₀ hx)
  have hfBound := hfMono.trans hfBound₀
  obtain ⟨hgMem₀, hgBound₀⟩ := hbound (fun p ↦ ‖G p‖) (hG.restrict S₀)
  have hgMono :
      (∫ x in K, ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 ∂σ) ≤
        ∫ x in K₀, ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 ∂σ :=
    setIntegral_mono_set hgMem₀.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
      (.of_forall fun x hx ↦ hKK₀ hx)
  have hgGlobal : (∫ p in S₀, ‖G p‖ ^ 2 ∂ν) ≤
      ∫ p, ‖G p‖ ^ 2 ∂ν :=
    setIntegral_le_integral hG.integrable_sq
      (Eventually.of_forall fun p ↦ sq_nonneg _)
  have hg :
      (∫ x in K, ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 ∂σ) ≤
        B * ∫ p, ‖G p‖ ^ 2 ∂ν :=
    hgMono.trans (hgBound₀.trans
      (mul_le_mul_of_nonneg_left hgGlobal hB))
  have hpoint (i : Fin 2) (x : V) (hx : x ∈ K) :
      (gradientFieldChartReading I b c G i (T.symm x)) ^ 2 ≤
        (D i) ^ 2 * ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 := by
    let p := (extChartAt I c).symm (T.symm x)
    have hp : p ∈ S₀ := ⟨T.symm x, ⟨x, hKK₀ hx, rfl⟩, rfl⟩
    have hnorm : ‖gradientFieldChartReading I b c G i (T.symm x)‖ ≤
        D i * ‖G p‖ := by
      dsimp only [gradientFieldChartReading]
      rw [InvariantWeakCoefficientBounds.chartFrameFib_basis_eq_frame
        I b c p (by simpa only [extChartAt_source] using hS₀c hp) i]
      exact ((G p).le_opNorm _).trans (by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left (hframe i p hp) (norm_nonneg (G p)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  have hnormMem : MemLp
      (fun x ↦ ‖G ((extChartAt I c).symm (T.symm x))‖)
      2 (σ.restrict K) :=
    hgMem₀.mono_measure (Measure.restrict_mono hKK₀ le_rfl)
  have hslot (i : Fin 2) :
      (∫ x in K,
          (gradientFieldChartReading I b c G i (T.symm x)) ^ 2 ∂σ) ≤
        (D i) ^ 2 * (B * ∫ p, ‖G p‖ ^ 2 ∂ν) := by
    calc
      _ ≤ ∫ x in K,
          (D i) ^ 2 * ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 ∂σ :=
        integral_mono_ae (hJ i).integrable_sq
          (hnormMem.integrable_sq.const_mul _)
          ((ae_restrict_mem hKm).mono fun x hx ↦ hpoint i x hx)
      _ = (D i) ^ 2 *
          ∫ x in K, ‖G ((extChartAt I c).symm (T.symm x))‖ ^ 2 ∂σ :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have hs := Finset.sum_le_sum
    (fun i (_ : i ∈ Finset.univ) ↦ hslot i)
  rw [← Finset.sum_mul] at hs
  have hfn : 0 ≤ ∫ p in S₀, (f p) ^ 2 ∂ν :=
    integral_nonneg fun p ↦ sq_nonneg _
  have hgn : 0 ≤ ∫ p, ‖G p‖ ^ 2 ∂ν :=
    integral_nonneg fun p ↦ sq_nonneg _
  have htotal := add_le_add hfBound hs
  nlinarith only [htotal, mul_nonneg hB hgn,
    mul_nonneg (mul_nonneg hB hDs) hfn]

end SteklovLean.CompactChartPairMassControl

/-- info: 'SteklovLean.CompactChartPairMassControl.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartPairMassControl.exists_bound

/-- info: 'SteklovLean.CompactChartPairMassControl.exists_bound_on_subsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactChartPairMassControl.exists_bound_on_subsets
