module

public import SteklovLean.FraserSargentImageManifold
public import SteklovLean.FraserSargentStandingGeometry

@[expose] public section

/-! # Genuine end geometry and conformal compactification on the ambient image -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Metric Filter Manifold Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace SteklovLean.FraserSargentImageGeometry
open FraserSargentImageManifold FraserSargentProperEmbedding
open FraserSargentHalfCylinderCharts FraserSargentPunctureParametrization
open FinitePunctureStandingGeometry FinitePunctureCompactness

variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T

def chart (t₀ : ℝ) (hT : T ≤ t₀) : OpenPartialHomeomorph (Surface k l s T) ℂ :=
  (h).symm.transOpenPartialHomeomorph (FraserSargentEndChart.chart T t₀ hT)

theorem chart_source (t₀ : ℝ) (hT : T ≤ t₀) : (chart k l s T t₀ hT).source =
    (h).symm ⁻¹' FraserSargentEndChart.tail T t₀ := by
  simp [chart,Homeomorph.transOpenPartialHomeomorph,FraserSargentEndChart.chart_source]

theorem chart_target (t₀ : ℝ) (hT : T ≤ t₀) : (chart k l s T t₀ hT).target =
    ball (0 : ℂ) (Real.exp (-t₀)) \ {0} := by
  simp [chart,Homeomorph.transOpenPartialHomeomorph,FraserSargentEndChart.chart_target]

theorem chart_apply (t₀ : ℝ) (hT : T ≤ t₀) (y : Surface k l s T) :
    chart k l s T t₀ hT y = FraserSargentEndChart.chart T t₀ hT ((h).symm y) := rfl

theorem chart_symm_apply (t₀ : ℝ) (hT : T ≤ t₀) (z : ℂ) :
    (chart k l s T t₀ hT).symm z = h ((FraserSargentEndChart.chart T t₀ hT).symm z) := rfl

theorem chart_smooth (t₀ : ℝ) (hT : T ≤ t₀) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (chart k l s T t₀ hT) (chart k l s T t₀ hT).source := by
  simpa [chart,Homeomorph.transOpenPartialHomeomorph] using
    (FraserSargentEndChart.chart_smooth T t₀ hT).comp
      (SmoothHomeomorphTransport.contMDiff_symm (h) (𝓡∂ 2) ∞).contMDiffOn (fun _ hy => hy)

theorem chart_inverse_smooth (t₀ : ℝ) (hT : T ≤ t₀) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (chart k l s T t₀ hT).symm (chart k l s T t₀ hT).target := by
  simpa [chart,Homeomorph.transOpenPartialHomeomorph] using
    (SmoothHomeomorphTransport.contMDiff (h) (𝓡∂ 2) ∞).comp_contMDiffOn
      (FraserSargentEndChartInverse.chart_symm_smooth T t₀ hT)

/-- The puncture differential uses the original source differential in the
retained coordinates, including the actual inclusion-induced metric. -/
theorem mfderiv_chart (t₀ : ℝ) (hT : T ≤ t₀) (y : Surface k l s T)
    (hy : y ∈ (chart k l s T t₀ hT).source) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (chart k l s T t₀ hT) y =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (FraserSargentEndChart.chart T t₀ hT) ((h).symm y) := by
  have hx : (h).symm y ∈ (FraserSargentEndChart.chart T t₀ hT).source := hy
  have hp := (FraserSargentEndChart.chart_smooth T t₀ hT).contMDiffAt
    ((FraserSargentEndChart.chart T t₀ hT).open_source.mem_nhds hx)
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (FraserSargentEndChart.chart T t₀ hT ∘ (h).symm) y = _
  rw [mfderiv_comp y (hp.mdifferentiableAt (by simp))
    ((SmoothHomeomorphTransport.contMDiff_symm (h) (𝓡∂ 2) ∞).mdifferentiableAt (by simp)),
    SmoothHomeomorphTransport.mfderiv_symm_eq_id]
  exact ContinuousLinearMap.comp_id _

theorem metric_conformal (t₀ : ℝ) (hT : T ≤ t₀) (y : Surface k l s T)
    (hy : y ∈ (chart k l s T t₀ hT).source) (v w : EuclideanSpace ℝ (Fin 2)) :
    (metric k l s T).inner y v w = punctureFactor k l s (chart k l s T t₀ hT y) *
      inner ℝ (mvfderiv (𝓡∂ 2) (chart k l s T t₀ hT) y v)
        (mvfderiv (𝓡∂ 2) (chart k l s T t₀ hT) y w) := by
  rw [metric_inner_eq,chart_apply]
  have hx : (h).symm y ∈ FraserSargentEndChart.tail T t₀ := by
    simpa only [chart_source,mem_preimage] using hy
  have hd := mfderiv_chart k l s T t₀ hT y hy
  change (FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
    (Nat.ne_of_gt Fact.out) Fact.out).inner ((h).symm y) v w = _
  rw [FraserSargentIntrinsicEnd.metric_conformal k l s T t₀
    (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out hT ((h).symm y) hx]
  change _ = _ * inner ℝ
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (chart k l s T t₀ hT) y v)
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (chart k l s T t₀ hT) y w)
  rw [hd]
  rfl

def core (t₀ : ℝ) : Set (Surface k l s T) := (h) '' FraserSargentStandingGeometry.core T t₀

theorem core_compact (t₀ : ℝ) : IsCompact (core k l s T t₀) :=
  (FraserSargentStandingGeometry.core_compact T t₀).image (h).continuous

theorem mem_core (t₀ : ℝ) (y : Surface k l s T) : y ∈ core k l s T t₀ ↔
    ((h).symm y).1.1 ≤ t₀ := by
  simp only [core,(h).image_eq_preimage_symm,mem_preimage,FraserSargentStandingGeometry.core,mem_ofPred_eq]

theorem boundary_subset_core (t₀ : ℝ) (hT : T ≤ t₀) :
    (𝓡∂ 2).boundary (Surface k l s T) ⊆ core k l s T t₀ := by
  intro y hy
  rw [mem_core,(isBoundaryPoint_iff k l s T y).mp hy]
  exact hT

theorem outside_core_eq (t₀ : ℝ) (hT : T ≤ t₀) : (core k l s T t₀)ᶜ =
    ⋃ _ : Unit, (chart k l s T t₀ hT).source := by
  ext y
  simp [mem_core,chart_source,FraserSargentEndChart.tail]

/-- Every positive-radius truncation of the image is the image of the
actual compact source truncation. -/
theorem truncatedCore_eq (t₀ : ℝ) (hT : T ≤ t₀) (ρ : ℝ) :
    truncatedCore (fun _ : Unit => chart k l s T t₀ hT) (fun _ => ρ) =
      h '' truncatedCore (fun _ : Unit => FraserSargentEndChart.chart T t₀ hT) (fun _ => ρ) := by
  ext y
  simp only [(h).image_eq_preimage_symm,mem_preimage,truncatedCore,mem_ofPred_eq,chart_source,
    FraserSargentEndChart.chart_source,mem_preimage,chart_apply]

theorem truncatedCore_compact (t₀ : ℝ) (hT : T ≤ t₀) (ρ : ℝ) (hρ : 0 < ρ) :
    IsCompact (truncatedCore (fun _ : Unit => chart k l s T t₀ hT) (fun _ => ρ)) := by
  rw [truncatedCore_eq]
  exact (FraserSargentStandingGeometry.truncatedCore_compact T t₀ hT ρ hρ).image (h).continuous

/-- Local separation from the actual puncture is derived on the full image. -/
theorem chart_atInfinity (t₀ : ℝ) (hT : T ≤ t₀) :
    FinitePunctureHausdorff.PuncturesLieAtInfinity
      (fun _ : Unit => chart k l s T t₀ hT) (fun _ => Real.exp (-t₀)) := by
  intro y _
  obtain ⟨δ,hδ,hδR,U,hU,hy,hsep⟩ := FraserSargentEndChart.chart_atInfinity T t₀ hT ((h).symm y)
  refine ⟨δ,hδ,hδR,(h).symm ⁻¹' U,hU.preimage (h).symm.continuous,hy,?_⟩
  intro z hz hs
  exact hsep ((h).symm z) hz hs

/-- The actual topological end package, with a proved compact core and truncation. -/
def standing (t₀ : ℝ) (hT : T ≤ t₀) :
    StandingEndGeometry (fun _ : Unit => chart k l s T t₀ hT) (fun _ => Real.exp (-t₀)) where
  radius_pos := fun _ => Real.exp_pos _
  target_eq := fun _ => chart_target k l s T t₀ hT
  source_disjoint := by intro i j hij; exact False.elim (hij (Subsingleton.elim _ _))
  core := core k l s T t₀
  core_compact := core_compact k l s T t₀
  boundary_subset_core := boundary_subset_core k l s T t₀ hT
  outside_core_eq := outside_core_eq k l s T t₀ hT
  truncationRadius := fun _ => Real.exp (-(t₀+1))
  truncationRadius_pos := fun _ => Real.exp_pos _
  truncationRadius_lt := fun _ => Real.exp_lt_exp.mpr (by linarith)
  truncatedCore_compact := truncatedCore_compact k l s T t₀ hT _ (Real.exp_pos _)
  atInfinity := chart_atInfinity k l s T t₀ hT

/-- Full native extraction geometry on the literal image, not a formal
spectral carrier and not an assumed compactification. -/
def geometry (t₀ : ℝ) (hT : T ≤ t₀) :
    ConformalArticleAsymptoticExtraction.Geometry
      (fun _ : Unit => chart k l s T t₀ hT) (fun _ => Real.exp (-t₀)) where
  standing := standing k l s T t₀ hT
  chart_smooth := fun _ => chart_smooth k l s T t₀ hT
  chart_inverse_smooth := fun _ => chart_inverse_smooth k l s T t₀ hT
  metric := metric k l s T
  factor := fun _ => punctureFactor k l s
  conformal := by
    intro _ y hy v w
    exact metric_conformal k l s T t₀ hT y hy v w
  factor_smooth := by intro _ z hz; exact (punctureFactor_contDiffAt k l s z hz.2).contDiffWithinAt
  factor_pos := by intro _ z hz; exact punctureFactor_pos k l s Fact.out Fact.out Fact.out z hz.2

/-- Every connected component of the actual image meets its manifold boundary. -/
theorem boundary_on_component (y : Surface k l s T) :
    ∃ z ∈ connectedComponent y, z ∈ (𝓡∂ 2).boundary (Surface k l s T) := by
  obtain ⟨r,hr,hrb⟩ := FraserSargentImmersionBoundaryGeometry.boundary_on_component T ((h).symm y)
  refine ⟨h r,?_,?_⟩
  · simpa only [(h).apply_symm_apply] using
      (h).continuous.mapsTo_connectedComponent ((h).symm y) hr
  · rw [FraserSargentImageManifold.boundary_eq_image]
    exact ⟨r,hrb,rfl⟩

/-- The native one-puncture filling of the literal image is compact. -/
theorem compactSpace_filling (t₀ : ℝ) (hT : T ≤ t₀) :
    letI : TopologicalSpace (FinitePunctureValueGluing.Filling (M := Surface k l s T) (J := Unit)) :=
      FinitePunctureTopology.fillingTopology (fun _ : Unit => chart k l s T t₀ hT) (fun _ => Real.exp (-t₀))
    CompactSpace (FinitePunctureValueGluing.Filling (M := Surface k l s T) (J := Unit)) :=
  (standing k l s T t₀ hT).compactSpace_filling

/-- Its native filling is Hausdorff, not an abstract compact surrogate. -/
theorem t2Space_filling (t₀ : ℝ) (hT : T ≤ t₀) :
    letI : TopologicalSpace (FinitePunctureValueGluing.Filling (M := Surface k l s T) (J := Unit)) :=
      FinitePunctureTopology.fillingTopology (fun _ : Unit => chart k l s T t₀ hT) (fun _ => Real.exp (-t₀))
    T2Space (FinitePunctureValueGluing.Filling (M := Surface k l s T) (J := Unit)) :=
  (standing k l s T t₀ hT).t2Space_filling

/-- The literal canonical full data map on the actual image harmonic space. -/
def fullDataMap (N : ℕ) (t₀ : ℝ) (hT : T ≤ t₀) :=
  ConformalArticleAsymptoticExtraction.asymptoticDataMap (fun _ : Unit => N)
    (geometry k l s T t₀ hT)

theorem regularPartFamily_nonempty (N : ℕ) (t₀ : ℝ) (hT : T ≤ t₀)
    (u : ConformalArticleAsymptoticExtraction.HarmonicSpace (fun _ : Unit => N)
      (geometry k l s T t₀ hT)) :
    Nonempty (ConformalArticleAsymptoticExtraction.RegularPartFamily (fun _ : Unit => N)
      (geometry k l s T t₀ hT) u) :=
  ConformalArticleAsymptoticExtraction.regularPartFamily_nonempty _ _ _

end SteklovLean.FraserSargentImageGeometry

/-- info: 'SteklovLean.FraserSargentImageGeometry.chart_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.chart_source

/-- info: 'SteklovLean.FraserSargentImageGeometry.chart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.chart_target

/-- info: 'SteklovLean.FraserSargentImageGeometry.chart_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.chart_smooth

/-- info: 'SteklovLean.FraserSargentImageGeometry.chart_inverse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.chart_inverse_smooth

/-- info: 'SteklovLean.FraserSargentImageGeometry.mfderiv_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.mfderiv_chart

/-- info: 'SteklovLean.FraserSargentImageGeometry.metric_conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.metric_conformal

/-- info: 'SteklovLean.FraserSargentImageGeometry.core_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.core_compact

/-- info: 'SteklovLean.FraserSargentImageGeometry.boundary_subset_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.boundary_subset_core

/-- info: 'SteklovLean.FraserSargentImageGeometry.outside_core_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.outside_core_eq

/-- info: 'SteklovLean.FraserSargentImageGeometry.truncatedCore_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.truncatedCore_eq

/-- info: 'SteklovLean.FraserSargentImageGeometry.truncatedCore_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.truncatedCore_compact

/-- info: 'SteklovLean.FraserSargentImageGeometry.chart_atInfinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.chart_atInfinity

/-- info: 'SteklovLean.FraserSargentImageGeometry.standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.standing

/-- info: 'SteklovLean.FraserSargentImageGeometry.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.geometry

/-- info: 'SteklovLean.FraserSargentImageGeometry.boundary_on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.boundary_on_component

/-- info: 'SteklovLean.FraserSargentImageGeometry.compactSpace_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.compactSpace_filling

/-- info: 'SteklovLean.FraserSargentImageGeometry.t2Space_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.t2Space_filling

/-- info: 'SteklovLean.FraserSargentImageGeometry.fullDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.fullDataMap

/-- info: 'SteklovLean.FraserSargentImageGeometry.regularPartFamily_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageGeometry.regularPartFamily_nonempty
