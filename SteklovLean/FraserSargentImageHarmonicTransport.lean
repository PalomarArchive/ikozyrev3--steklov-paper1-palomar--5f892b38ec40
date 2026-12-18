module

public import SteklovLean.FraserSargentImageDifferentialTransport
public import SteklovLean.FraserSargentImageBoundaryMeasure
public import SteklovLean.ConformalHarmonicSelection

@[expose] public section

/-! # Literal admissible harmonic spaces on the embedded image

The real surface diffeomorphism transports actual harmonic functions, all
principal-part orders, the zero-boundary kernel and canonical coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open Set Manifold Bundle Function
open scoped Manifold ContDiff Topology
namespace SteklovLean.FraserSargentImageHarmonicTransport
open FraserSargentImageManifold FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentImageDifferentialTransport
open ConformalSmoothHarmonicSpace ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity (metricAtOne)
open RiemannianCoordinateLaplacian

variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T
local notation "g" => metric k l s T
local notation "g₀" => FraserSargentIntrinsicEnd.metric k l s T
  (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out

/-- The actual scalar transport, with its true inverse. -/
def functionEquiv : (HalfCylinder T → ℝ) ≃ₗ[ℝ] (Surface k l s T → ℝ) where
  toFun f := f ∘ (h).symm
  invFun f := f ∘ h
  left_inv f := by funext q; exact congrArg f ((h).symm_apply_apply q)
  right_inv f := by funext y; exact congrArg f ((h).apply_symm_apply y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem harmonic_push_iff {f : HalfCylinder T → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 f) :
    (∀ y, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) (f ∘ (h).symm) y = 0) ↔
      ∀ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g₀) f q = 0 := by
  constructor
  · intro hi q
    have he := hi (h q)
    rwa [intrinsicLaplacian_push_eq k l s T hf, (h).symm_apply_apply] at he
  · intro ho y
    rw [intrinsicLaplacian_push_eq k l s T hf, ho]

theorem smoothHarmonic_mem_push_iff (f : HalfCylinder T → ℝ) :
    f ∘ (h).symm ∈ smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g) ↔
      f ∈ smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g₀) := by
  rw [mem_smoothHarmonicSubmodule_iff, mem_smoothHarmonicSubmodule_iff]
  constructor
  · rintro ⟨hs,hh⟩
    have hf := (contMDiff_push_iff k l s T).mp hs
    exact ⟨hf,(harmonic_push_iff k l s T (hf.of_le (by simp))).mp hh⟩
  · rintro ⟨hs,hh⟩
    exact ⟨contMDiff_push k l s T hs,
      (harmonic_push_iff k l s T (hs.of_le (by simp))).mpr hh⟩

variable (N : ℕ) (t₀ : ℝ) (hT : T ≤ t₀)
local notation "order" => (fun _ : Unit => N)
local notation "R" => (fun _ : Unit => Real.exp (-t₀))
local notation "p" => (fun _ : Unit => FraserSargentImageGeometry.chart k l s T t₀ hT)
local notation "p₀" => (fun _ : Unit => FraserSargentEndChart.chart T t₀ hT)
local notation "P" => paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)
local notation "P₀" => paperHarmonicSpace (𝓡∂ 2) order R p₀ (metricAtOne g₀)
local notation "K" => paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)
local notation "K₀" => paperZeroBoundaryKernel (𝓡∂ 2) order R p₀ (metricAtOne g₀)

/-- Actual puncture readings agree as total functions, at every retained order. -/
theorem readings_push_eq (f : HalfCylinder T → ℝ) :
    chartReadings p (f ∘ (h).symm) = chartReadings p₀ f := by
  funext j z
  simp only [chartReadings_apply, Function.comp_apply,
    FraserSargentImageGeometry.chart_symm_apply, (h).symm_apply_apply]

theorem paper_mem_push_iff (f : HalfCylinder T → ℝ) :
    f ∘ (h).symm ∈ P ↔ f ∈ P₀ := by
  rw [paperHarmonicSpace, paperHarmonicSpace, mem_admissibleHarmonicSpace_iff,
    mem_admissibleHarmonicSpace_iff, smoothHarmonic_mem_push_iff, readings_push_eq]

/-- An onto linear equivalence of the literal full article harmonic spaces. -/
def harmonicEquiv : P₀ ≃ₗ[ℝ] P where
  toFun u := ⟨u.1 ∘ (h).symm, (paper_mem_push_iff k l s T N t₀ hT u.1).mpr u.2⟩
  invFun u := ⟨u.1 ∘ h, by
    apply (paper_mem_push_iff k l s T N t₀ hT (u.1 ∘ h)).mp
    have he : (u.1 ∘ h) ∘ (h).symm = u.1 := by
      funext y; exact congrArg u.1 ((h).apply_symm_apply y)
    rw [he]
    exact u.2⟩
  left_inv u := by
    apply Subtype.ext
    funext q
    exact congrArg u.1 ((h).symm_apply_apply q)
  right_inv u := by
    apply Subtype.ext
    funext y
    exact congrArg u.1 ((h).apply_symm_apply y)
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

/-- Physical zero trace is preserved on the actual manifold boundaries. -/
theorem zeroBoundary_push_iff (f : HalfCylinder T → ℝ) :
    (∀ y ∈ (𝓡∂ 2).boundary (Surface k l s T), (f ∘ (h).symm) y = 0) ↔
      ∀ q ∈ (𝓡∂ 2).boundary (HalfCylinder T), f q = 0 := by
  constructor
  · intro hi q hq
    have hb : h q ∈ (𝓡∂ 2).boundary (Surface k l s T) := by
      rw [boundary_eq_image]
      exact mem_image_of_mem _ hq
    simpa only [Function.comp_apply, (h).symm_apply_apply] using hi (h q) hb
  · intro ho y hy
    rw [boundary_eq_image] at hy
    obtain ⟨q,hq,rfl⟩ := hy
    simpa only [Function.comp_apply, (h).symm_apply_apply] using ho q hq

theorem kernel_mem_push_iff (f : HalfCylinder T → ℝ) :
    f ∘ (h).symm ∈ K ↔ f ∈ K₀ := by
  have hi : f ∘ (h).symm ∈ K ↔ f ∘ (h).symm ∈ P ∧
      ∀ y ∈ (𝓡∂ 2).boundary (Surface k l s T), (f ∘ (h).symm) y = 0 := by
    rw [mem_paperZeroBoundaryKernel_iff, mem_paperHarmonicSpace_iff]
    tauto
  have ho : f ∈ K₀ ↔ f ∈ P₀ ∧
      ∀ q ∈ (𝓡∂ 2).boundary (HalfCylinder T), f q = 0 := by
    rw [mem_paperZeroBoundaryKernel_iff, mem_paperHarmonicSpace_iff]
    tauto
  rw [hi,ho,paper_mem_push_iff,zeroBoundary_push_iff]

/-- The literal zero-boundary kernels are linearly equivalent at every order. -/
def kernelEquiv : K₀ ≃ₗ[ℝ] K where
  toFun u := ⟨u.1 ∘ (h).symm, (kernel_mem_push_iff k l s T N t₀ hT u.1).mpr u.2⟩
  invFun u := ⟨u.1 ∘ h, by
    apply (kernel_mem_push_iff k l s T N t₀ hT (u.1 ∘ h)).mp
    have he : (u.1 ∘ h) ∘ (h).symm = u.1 := by
      funext y; exact congrArg u.1 ((h).apply_symm_apply y)
    rw [he]
    exact u.2⟩
  left_inv u := by
    apply Subtype.ext
    funext q
    exact congrArg u.1 ((h).symm_apply_apply q)
  right_inv u := by
    apply Subtype.ext
    funext y
    exact congrArg u.1 ((h).apply_symm_apply y)
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

theorem kernel_finrank_eq : Module.finrank ℝ K = Module.finrank ℝ K₀ :=
  (kernelEquiv k l s T N t₀ hT).symm.finrank_eq

local notation "G" => FraserSargentImageGeometry.geometry k l s T t₀ hT
local notation "G₀" => FraserSargentStandingGeometry.geometry k l s T t₀
  (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out hT

/-- Canonical principal extraction agrees, including logarithmic and every
retained growing angular coefficient. This is not a supplied normalization. -/
theorem principalCoefficients_eq (u : P₀) :
    ConformalArticleAsymptoticExtraction.principalCoefficientMap order G
      (harmonicEquiv k l s T N t₀ hT u) =
      ConformalArticleAsymptoticExtraction.principalCoefficientMap order G₀ u := by
  unfold ConformalArticleAsymptoticExtraction.principalCoefficientMap harmonicCoefficientMap
  let v : globalAdmissibleSubmodule order R p₀ := ⟨u.1,u.property.1⟩
  change globalCoefficientMap order R (G).standing.radius_pos p _ =
    globalCoefficientMap order R (G₀).standing.radius_pos p₀ v
  apply globalCoefficientMap_eq_of_hasCoefficients
  change ConformalVariableOrderPunctureAdmissibility.HasCoefficients order R
    (chartReadings p (u.1 ∘ (h).symm))
    (globalCoefficientMap order R (G₀).standing.radius_pos p₀ v)
  rw [readings_push_eq]
  exact globalCoefficientMap_hasCoefficients order R (G₀).standing.radius_pos p₀ v

/-- The same actual harmonic removable functions are regular parts on the image. -/
def regularPartFamily_push (u : P₀)
    (V : ConformalArticleAsymptoticExtraction.RegularPartFamily order G₀ u) :
    ConformalArticleAsymptoticExtraction.RegularPartFamily order G
      (harmonicEquiv k l s T N t₀ hT u) where
  toFun := V.toFun
  harmonic := V.harmonic
  agrees j z hz := by
    rw [principalCoefficients_eq]
    change V.toFun j z = (u.1 ∘ (h).symm) ((p j).symm z) - _
    rw [show (u.1 ∘ (h).symm) ((p j).symm z) = u.1 ((p₀ j).symm z) by
      exact congrFun (congrFun (readings_push_eq k l s T t₀ hT u.1) j) z]
    exact V.agrees j hz

/-- All canonical regular Taylor coefficients agree independently of choices. -/
theorem regularCoefficients_eq (u : P₀) :
    ConformalArticleAsymptoticExtraction.regularCoefficientMap order G
      (harmonicEquiv k l s T N t₀ hT u) =
      ConformalArticleAsymptoticExtraction.regularCoefficientMap order G₀ u := by
  let V := ConformalArticleAsymptoticExtraction.chosenRegularPartFamily order G₀ u
  rw [ConformalArticleAsymptoticExtraction.regularCoefficientMap_eq_of_family order G _
    (regularPartFamily_push k l s T N t₀ hT u V),
    ConformalArticleAsymptoticExtraction.regularCoefficientMap_eq_of_family order G₀ u V]
  rfl

/-- The whole literal article datum (c,d), not just its principal block, transports. -/
theorem fullData_eq (u : P₀) :
    ConformalArticleAsymptoticExtraction.asymptoticDataMap order G
      (harmonicEquiv k l s T N t₀ hT u) =
      ConformalArticleAsymptoticExtraction.asymptoticDataMap order G₀ u := by
  apply Prod.ext
  · exact principalCoefficients_eq k l s T N t₀ hT u
  · exact regularCoefficients_eq k l s T N t₀ hT u

end SteklovLean.FraserSargentImageHarmonicTransport

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.functionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.functionEquiv

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.harmonic_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.harmonic_push_iff

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.smoothHarmonic_mem_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.smoothHarmonic_mem_push_iff

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.readings_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.readings_push_eq

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.paper_mem_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.paper_mem_push_iff

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.harmonicEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.harmonicEquiv

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.zeroBoundary_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.zeroBoundary_push_iff

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.kernel_mem_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.kernel_mem_push_iff

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.kernelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.kernelEquiv

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.kernel_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.kernel_finrank_eq

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.principalCoefficients_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.principalCoefficients_eq

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.regularPartFamily_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.regularPartFamily_push

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.regularCoefficients_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.regularCoefficients_eq

/-- info: 'SteklovLean.FraserSargentImageHarmonicTransport.fullData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageHarmonicTransport.fullData_eq
