module

public import SteklovLean.HalfSpaceFluxCutoffSource

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators

namespace SteklovLean.HalfSpaceFluxCutoffSourcedBound

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
open HalfSpaceFluxCutoffSource

local notation "ν" => volume.restrict upperHalfPlane

/-- The reusable capability carried by a fixed coefficient field and cutoff:
one prescribed nonnegative constant controls every later sourced Green jet.
Naming this quantifier block prevents geometry-first constructions from
silently replacing the selected constant when the analytic packet arrives. -/
def UniformBound (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a : CoordinatePlane → ℝ) (C : ℝ) : Prop :=
  ∀ (f : CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (R : CoordinatePlane → ℝ),
    MemLp f 2 ν → (∀ i, MemLp (J i) 2 ν) → MemLp R 2 ν →
    ∀ U : Set CoordinatePlane, tsupport a ⊆ U →
    (∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x) →
    MemLp (divergence A (mulFirst a f J) (mulSecond a f J H)) 2 ν ∧
    (∫ x, (divergence A (mulFirst a f J) (mulSecond a f J H) x)^2 ∂ν) ≤
      2 * ((∫ x, (R x)^2 ∂ν) +
        C * ((∫ x in tsupport a, (f x)^2 ∂ν) +
          ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν))

/-- Localizing a sourced flux gives the same lower-order commutator as in
the harmonic case, together with the localized source.  The support
hypothesis globalizes the identity without extending the sourced equation
outside its valid neighborhood. -/
theorem sourced (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a f R : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) {U : Set CoordinatePlane}
    (hs : tsupport a ⊆ U)
    (hdiv : ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x) :
    divergence A (mulFirst a f J) (mulSecond a f J H) =ᵐ[ν]
      fun x ↦ remainder A a f J x - a x * R x := by
  filter_upwards [hdiv] with x hx
  rw [HalfSpaceFluxCutoffSource.identity]
  by_cases hxU : x ∈ U
  · rw [hx hxU]
    ring
  · rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hxU (hs ht))]
    ring

/-- A fixed metric and a compact cutoff bounded by one give a uniform
whole-half-plane estimate for a sourced localized Green jet.  The source
contributes its global `L²` mass, while the commutator uses only compact
scalar and first-jet masses. -/
theorem exists_uniform_bound (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (haSq : ∀ x, (a x)^2 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : CoordinatePlane → ℝ)
      (J : Fin 2 → CoordinatePlane → ℝ)
      (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
      (R : CoordinatePlane → ℝ),
      MemLp f 2 ν → (∀ i, MemLp (J i) 2 ν) → MemLp R 2 ν →
      ∀ U : Set CoordinatePlane, tsupport a ⊆ U →
      (∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x) →
      MemLp (divergence A (mulFirst a f J) (mulSecond a f J H)) 2 ν ∧
      (∫ x, (divergence A (mulFirst a f J) (mulSecond a f J H) x)^2 ∂ν) ≤
        2 * ((∫ x, (R x)^2 ∂ν) +
          C * ((∫ x in tsupport a, (f x)^2 ∂ν) +
            ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν)) := by
  let K := tsupport a ∩ upperHalfPlane
  have hK : IsCompact K := hc.inter_right isClosed_upper
  have hKU : K ⊆ upperHalfPlane := inter_subset_right
  obtain ⟨C, hC, hbound⟩ :=
    HalfSpaceFluxCutoffSource.exists_compact_bound A hA a ha hK hKU
  refine ⟨C, hC, ?_⟩
  intro f J H R hf hJ hR U hs hdiv
  obtain ⟨hremLocal, hremBound⟩ := hbound f J
    (hf.mono_measure (Measure.restrict_mono hKU le_rfl))
    (fun i ↦ (hJ i).mono_measure (Measure.restrict_mono hKU le_rfl))
  have hremZero : ∀ᵐ x ∂ν, x ∉ K → remainder A a f J x = 0 := by
    filter_upwards [ae_restrict_mem isClosed_upper.measurableSet] with x hx hn
    exact HalfSpaceFluxCutoffSource.off_support A a f J
      (fun ht ↦ hn ⟨ht, hx⟩)
  have hremRestrict : MemLp (remainder A a f J) 2 ((ν).restrict K) := by
    rw [Measure.restrict_restrict_of_subset hKU]
    exact hremLocal
  have hrem : MemLp (remainder A a f J) 2 ν := by
    have hind := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hremRestrict
    apply hind.ae_eq
    filter_upwards [hremZero] with x hx
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · rw [indicator_of_notMem hxK, hx hxK]
  have haTop : MemLp a (⊤ : ℝ≥0∞) ν :=
    memLp_top_of_bound ha.continuous.aestronglyMeasurable.restrict 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using
          ((sq_le_one_iff_abs_le_one (a x)).mp (haSq x)))
  have hsource : MemLp (fun x ↦ a x * R x) 2 ν := by
    exact haTop.fun_mul hR
  have hid := sourced A a f R J H hs hdiv
  have hdiff : MemLp (fun x ↦ remainder A a f J x - a x * R x) 2 ν := by
    exact (hrem.sub hsource).ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨hdiff.ae_eq hid.symm, ?_⟩
  have hsourceBound :
      (∫ x, (a x * R x)^2 ∂ν) ≤ ∫ x, (R x)^2 ∂ν := by
    apply integral_mono hsource.integrable_sq hR.integrable_sq
    intro x
    simp only [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg (R x)) (haSq x)
  have hremIntegral :
      (∫ x, (remainder A a f J x)^2 ∂ν) =
        ∫ x in K, (remainder A a f J x)^2 := by
    calc
      _ = ∫ x in K, (remainder A a f J x)^2 ∂ν :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero
          (hremZero.mono (fun x hx hn ↦ by rw [hx hn]; norm_num))).symm
      _ = _ := by rw [Measure.restrict_restrict_of_subset hKU]
  have hrestrict : (ν).restrict (tsupport a) = volume.restrict K := by
    rw [Measure.restrict_restrict (isClosed_tsupport a).measurableSet]
  have hremGlobalBound :
      (∫ x, (remainder A a f J x)^2 ∂ν) ≤
        C * ((∫ x in tsupport a, (f x)^2 ∂ν) +
          ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν) := by
    rw [hremIntegral, hrestrict]
    exact hremBound
  have hpoint (x : CoordinatePlane) :
      (remainder A a f J x - a x * R x)^2 ≤
        2 * (remainder A a f J x)^2 + 2 * (a x * R x)^2 := by
    nlinarith [sq_nonneg (remainder A a f J x + a x * R x)]
  have hi := integral_mono hdiff.integrable_sq
    ((hrem.integrable_sq.const_mul 2).add (hsource.integrable_sq.const_mul 2)) hpoint
  have hsum := integral_add (hrem.integrable_sq.const_mul 2)
    (hsource.integrable_sq.const_mul 2)
  simp only [Pi.add_apply] at hi hsum
  rw [hsum, integral_const_mul, integral_const_mul] at hi
  have heq :
      (∫ x, (divergence A (mulFirst a f J) (mulSecond a f J H) x)^2 ∂ν) =
        ∫ x, (remainder A a f J x - a x * R x)^2 ∂ν :=
    integral_congr_ae (hid.mono fun _ hx ↦ congrArg (fun r : ℝ ↦ r^2) hx)
  rw [heq]
  nlinarith

/-- Geometry-first form of `exists_uniform_bound`: retain the chosen
constant together with its full universal sourced estimate. -/
theorem exists_uniformBound (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (haSq : ∀ x, (a x)^2 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformBound A a C := by
  simpa only [UniformBound] using exists_uniform_bound A hA a ha hc haSq

end SteklovLean.HalfSpaceFluxCutoffSourcedBound

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSourcedBound.sourced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSourcedBound.sourced

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSourcedBound.exists_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSourcedBound.exists_uniform_bound

/-- info: 'SteklovLean.HalfSpaceFluxCutoffSourcedBound.exists_uniformBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFluxCutoffSourcedBound.exists_uniformBound
