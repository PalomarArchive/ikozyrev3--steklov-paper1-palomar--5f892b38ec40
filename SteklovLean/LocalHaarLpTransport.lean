module

public import SteklovLean.LocalHaarJacobian

@[expose] public section

/-! # Compact Lp transport through the actual local Haar change

The source-restricted measurable embedding transports measurability as well as
the Lp norm. A compact target set has a genuine compact inverse image; C1 of
the map bounds its actual Jacobian there. The Haar comparison factor is kept.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal
namespace SteklovLean.LocalHaarLpTransport
open LocalHaarJacobian AffineHaarWeakTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (e : OpenPartialHomeomorph E F)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem preimage_inter_source {K : Set F} (hK : K ⊆ e.target) :
    (e ⁻¹' K) ∩ e.source = e.symm '' K := by
  ext x
  constructor
  · rintro ⟨hxK, hx⟩
    exact ⟨e x, hxK, e.left_inv hx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa only [mem_preimage, e.right_inv (hK hy)] using hy, e.map_target (hK hy)⟩

variable {V : Type*} [NormedAddCommGroup V]

/-- Exact compact Lp comparison through the source embedding. This also
transports strong measurability; no measurability of the inverse reading is assumed. -/
theorem weighted_memLp_iff (he : DifferentiableOn ℝ e e.source)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ e.target) (f : E → V) (p : ℝ≥0∞) :
    MemLp (f ∘ e.symm) p (haarFactor μ ν L • ν.restrict K) ↔
      MemLp f p ((μ.restrict (e.symm '' K)).withDensity
        (fun x ↦ ENNReal.ofReal |jacobian L e x|)) := by
  let D := fun x ↦ ENNReal.ofReal |jacobian L e x|
  let W := (μ.withDensity D).comap (Subtype.val : e.source → E)
  let m := e.source.domRestrict e
  have hm : MeasurableEmbedding m := e.isOpenEmbedding_restrict.measurableEmbedding
  have hv : MeasurableEmbedding (Subtype.val : e.source → E) :=
    MeasurableEmbedding.subtype_coe e.open_source.measurableSet
  have hmap := hm.restrict_map W K
  rw [map_restrict_jacobian μ ν L e he, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hKU] at hmap
  have ht := hm.memLp_map_measure_iff (g := f ∘ e.symm) (p := p)
    (μ := W.restrict (m ⁻¹' K))
  rw [← hmap] at ht
  have hcomp : (f ∘ e.symm) ∘ m = f ∘ (Subtype.val : e.source → E) := by
    funext x
    simp only [Function.comp_apply, m, domRestrict_apply, e.left_inv x.property]
  rw [hcomp] at ht
  have hs := hv.memLp_map_measure_iff (g := f) (p := p) (μ := W.restrict (m ⁻¹' K))
  have hS : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)
  have hcoe : Measure.map (Subtype.val : e.source → E) (W.restrict (m ⁻¹' K)) =
      (μ.restrict (e.symm '' K)).withDensity D := by
    change Measure.map (Subtype.val : e.source → E)
      (W.restrict ((Subtype.val : e.source → E) ⁻¹' (e ⁻¹' K))) = _
    rw [← hv.restrict_map, map_comap_subtype_coe e.open_source.measurableSet,
      Measure.restrict_restrict' e.open_source.measurableSet, preimage_inter_source e hKU,
      restrict_withDensity hS.measurableSet]
  rw [hcoe] at hs
  exact ht.trans hs.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [μ.IsAddHaarMeasure] in
/-- A compact target set yields a finite bound for the true source Jacobian
and domination of its weighted source measure, chosen before any Lp field. -/
theorem exists_density_bound (he : ContDiffOn ℝ 1 e e.source)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ e.target) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ e.symm '' K, |jacobian L e x| ≤ B) ∧
      (μ.restrict (e.symm '' K)).withDensity (fun x ↦ ENNReal.ofReal |jacobian L e x|) ≤
        ENNReal.ofReal B • μ.restrict (e.symm '' K) := by
  have hS : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)
  have hSU : e.symm '' K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKU hy)
  have hd := he.continuousOn_fderiv_of_isOpen e.open_source (by norm_num)
  have hj : ContinuousOn (jacobian L e) e.source :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.clm_comp hd)
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hj.mono hSU)
  have hb (x : E) (hx : x ∈ e.symm '' K) : |jacobian L e x| ≤ max B 0 := by
    have h := hB x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left B 0)
  refine ⟨max B 0, le_max_right B 0, hb, ?_⟩
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact ENNReal.ofReal_le_ofReal (hb x hx)

include L in
/-- Every Lp field on the actual compact inverse image remains Lp on the
target compact after inverse composition, with no target measurability input. -/
theorem memLp_comp_symm (he : ContDiffOn ℝ 1 e e.source)
    {K : Set F} (hK : IsCompact K) (hKU : K ⊆ e.target) {f : E → V} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.restrict (e.symm '' K))) :
    MemLp (f ∘ e.symm) p (ν.restrict K) := by
  obtain ⟨B, _, _, hB⟩ := exists_density_bound μ L e he hK hKU
  have hw := hf.of_measure_le_smul ENNReal.ofReal_ne_top hB
  have ht := (weighted_memLp_iff μ ν L e (he.differentiableOn (by norm_num)) hK hKU f p).mpr hw
  have ht' := ht.smul_measure (c := (haarFactor μ ν L)⁻¹)
    (by simpa only [ENNReal.inv_ne_top] using (haarFactor_pos μ ν L).ne')
  rwa [smul_smul, ENNReal.inv_mul_cancel (haarFactor_pos μ ν L).ne'
    (haarFactor_ne_top μ ν L), one_smul] at ht'

end SteklovLean.LocalHaarLpTransport

/-- info: 'SteklovLean.LocalHaarLpTransport.weighted_memLp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarLpTransport.weighted_memLp_iff

/-- info: 'SteklovLean.LocalHaarLpTransport.exists_density_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarLpTransport.exists_density_bound

/-- info: 'SteklovLean.LocalHaarLpTransport.memLp_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHaarLpTransport.memLp_comp_symm
