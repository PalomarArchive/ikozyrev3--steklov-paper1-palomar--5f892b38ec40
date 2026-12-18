module

public import SteklovLean.FraserSargentManifoldDifferential
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Immersion
public import SteklovLean.HigherCodimensionImmersionCoordinates

@[expose] public section

/-! # Actual local thickening of the Fraser–Sargent chart reading

The orthogonal complement of the derived differential supplies normal
directions. The thickened map has an invertible derivative, allowing the
inverse function theorem without a supplied ambient coordinate chart.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace SteklovLean.FraserSargentLocalThickening
open FraserSargentHalfCylinderCharts FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentManifoldDifferential

/-- The smooth reading of the actual position in inverse boundary charts. -/
def reading (k l : ℕ) (s T : ℝ) (x : Model2) : Ambient :=
  position (k : ℝ) (l : ℝ) s (T+x 0) (x 1)

/-- Its actual ordinary differential at the chosen model point. -/
def readingDifferential (k l : ℕ) (s T : ℝ) (x : Model2) : Model2 →L[ℝ] Ambient :=
  fderiv ℝ (reading k l s T) x

theorem readingDifferential_injective (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Function.Injective (readingDifferential k l s T x) := by
  intro v w hvw
  change fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1)) x v =
    fderiv ℝ (fun y : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+y 0) (y 1)) x w at hvw
  rw [fderiv_positionReading_apply, fderiv_positionReading_apply] at hvw
  have h : (v 0, v 1) = (w 0, w 1) :=
    tangentCombination_injective (k : ℝ) (l : ℝ) s (T+x 0) (x 1)
      (by exact_mod_cast hk) (by exact_mod_cast hl) hs hvw
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The actual tangent image, with no assumed tangent plane. -/
def tangentImage (k l : ℕ) (s T : ℝ) (x : Model2) : Submodule ℝ Ambient :=
  (readingDifferential k l s T x).range

/-- Normal directions are the orthogonal complement of the actual tangent image. -/
abbrev Normal (k l : ℕ) (s T : ℝ) (x : Model2) :=
  ↥(tangentImage k l s T x)ᗮ

/-- A derived linear isomorphism combining tangent and normal directions. -/
def splitting (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    (Model2 × Normal k l s T x) ≃L[ℝ] Ambient :=
  ((LinearEquiv.ofInjective (readingDifferential k l s T x).toLinearMap
    (readingDifferential_injective k l s T x hk hl hs)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (Normal k l s T x))).trans
        ((tangentImage k l s T x).prodEquivOfIsTopCompl _
          (tangentImage k l s T x).isTopCompl_orthogonal)

theorem splitting_apply (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (v : Model2) (n : Normal k l s T x) :
    splitting k l s T x hk hl hs (v,n) = readingDifferential k l s T x v + (n : Ambient) := by
  rfl

/-- The literal surface reading plus constant ambient normal directions. -/
def thickening (k l : ℕ) (s T : ℝ) (x : Model2)
    (p : Model2 × Normal k l s T x) : Ambient :=
  reading k l s T p.1 + (p.2 : Ambient)

theorem thickening_zero (k l : ℕ) (s T : ℝ) (x y : Model2) :
    thickening k l s T x (y,0) = reading k l s T y := by
  simp [thickening]

theorem thickening_contDiff (k l : ℕ) (s T : ℝ) (x : Model2) :
    ContDiff ℝ ∞ (thickening k l s T x) := by
  exact ((positionReading_contDiff k l s T).comp contDiff_fst).add
    (((tangentImage k l s T x)ᗮ).subtypeL.contDiff.comp contDiff_snd)

theorem thickening_hasFDerivAt (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    HasFDerivAt (thickening k l s T x)
      (splitting k l s T x hk hl hs).toContinuousLinearMap (x,0) := by
  have hread : HasFDerivAt (reading k l s T) (readingDifferential k l s T x) x :=
    ((positionReading_contDiff k l s T).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h := (hread.comp (x,(0 : Normal k l s T x)) (hasFDerivAt_fst (p := (x, (0 : Normal k l s T x))))).add
    (((tangentImage k l s T x)ᗮ).subtypeL.hasFDerivAt.comp (x,(0 : Normal k l s T x))
      (hasFDerivAt_snd (p := (x, (0 : Normal k l s T x)))))
  have heq :
      (readingDifferential k l s T x).comp (ContinuousLinearMap.fst ℝ Model2 (Normal k l s T x)) +
        ((tangentImage k l s T x)ᗮ).subtypeL.comp
          (ContinuousLinearMap.snd ℝ Model2 (Normal k l s T x)) =
      (splitting k l s T x hk hl hs).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    exact (splitting_apply k l s T x hk hl hs p.1 p.2).symm
  exact heq ▸ h

/-- A derived local ambient thickening homeomorphism around the chosen
surface point, constructed by the inverse function theorem. -/
def localThickening (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    OpenPartialHomeomorph (Model2 × Normal k l s T x) Ambient :=
  (thickening_contDiff k l s T x).contDiffAt.toOpenPartialHomeomorph
    (thickening k l s T x) (thickening_hasFDerivAt k l s T x hk hl hs) (by simp)

/-- The entire forward reading is the actual surface plus normal displacement. -/
theorem localThickening_apply (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (p : Model2 × Normal k l s T x) :
    localThickening k l s T x hk hl hs p = reading k l s T p.1 + (p.2 : Ambient) := rfl

theorem mem_localThickening_source (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    (x, (0 : Normal k l s T x)) ∈ (localThickening k l s T x hk hl hs).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

theorem mem_localThickening_target (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    reading k l s T x ∈ (localThickening k l s T x hk hl hs).target := by
  have h := (localThickening k l s T x hk hl hs).map_source
    (mem_localThickening_source k l s T x hk hl hs)
  simpa only [localThickening_apply, Submodule.coe_zero, add_zero] using h

/-- On the actual local surface slice the derived inverse has zero normal
coordinate and recovers the original surface coordinates exactly. -/
theorem localThickening_symm_reading (k l : ℕ) (s T : ℝ) (x y : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (hy : (y, (0 : Normal k l s T x)) ∈ (localThickening k l s T x hk hl hs).source) :
    (localThickening k l s T x hk hl hs).symm (reading k l s T y) = (y,0) := by
  have h := (localThickening k l s T x hk hl hs).left_inv hy
  simpa only [localThickening_apply, Submodule.coe_zero, add_zero] using h

/-- The constructed inverse ambient reading is actually smooth at the
surface point, not merely a topological inverse. -/
theorem localThickening_symm_contDiffAt (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (localThickening k l s T x hk hl hs).symm (reading k l s T x) := by
  have h := (thickening_contDiff k l s T x).contDiffAt.to_localInverse
    (thickening_hasFDerivAt k l s T x hk hl hs) (by simp)
  change ContDiffAt ℝ ∞ (localThickening k l s T x hk hl hs).symm
    (thickening k l s T x (x,0)) at h
  simpa only [thickening_zero] using h

/-- An actual ambient local coordinate map valued in the original ambient
model. Its inverse is supplied by the derived smooth thickening. -/
def ambientChart (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    OpenPartialHomeomorph Ambient Ambient :=
  (localThickening k l s T x hk hl hs).symm.trans
    (splitting k l s T x hk hl hs).toHomeomorph.toOpenPartialHomeomorph

/-- The literal surface takes the required linear inclusion form in the
constructed ambient coordinates, wherever the local slice is defined. -/
theorem ambientChart_surface_normalForm (k l : ℕ) (s T a : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : EuclideanHalfSpace 2)
    (hp : (p.1, (0 : Normal k l s T x)) ∈ (localThickening k l s T x hk hl hs).source) :
    ambientChart k l s T x hk hl hs
      (exteriorPosition k l s T ((boundaryChart T a).symm p)) =
        splitting k l s T x hk hl hs (p.1,0) := by
  rw [exteriorPosition_boundaryChart_symm]
  change splitting k l s T x hk hl hs
    ((localThickening k l s T x hk hl hs).symm (reading k l s T p.1)) = _
  rw [localThickening_symm_reading k l s T x p.1 hk hl hs hp]

theorem ambientChart_contDiffAt (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (ambientChart k l s T x hk hl hs) (reading k l s T x) :=
  (splitting k l s T x hk hl hs).contDiff.contDiffAt.comp _
    (localThickening_symm_contDiffAt k l s T x hk hl hs)

/-- The inverse of the constructed ambient chart has a global smooth
extension given by the literal thickening after a linear inverse. -/
theorem ambientChart_symm_contDiff (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    ContDiff ℝ ∞ (ambientChart k l s T x hk hl hs).symm :=
  (thickening_contDiff k l s T x).comp (splitting k l s T x hk hl hs).symm.contDiff

/-- A genuine compatible ambient C² chart around the actual surface point.
Its forward reading is the derived normal-form coordinate map. -/
theorem exists_compatible_ambientChart (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    ∃ c : OpenPartialHomeomorph Ambient Ambient,
      reading k l s T x ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient) 2 Ambient ∧
      (c : Ambient → Ambient) = ambientChart k l s T x hk hl hs := by
  let e := ambientChart k l s T x hk hl hs
  obtain ⟨U, hU, hdiff⟩ := (ambientChart_contDiffAt k l s T x hk hl hs).contDiffOn
    (m := 2) (by simp) (by simp)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hxE : reading k l s T x ∈ e.source := by
    change reading k l s T x ∈ (ambientChart k l s T x hk hl hs).source
    simp only [ambientChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.preimage_univ, Set.inter_univ]
    exact mem_localThickening_target k l s T x hk hl hs
  refine ⟨e.restr V, ?_, ?_, rfl⟩
  · rw [e.restr_source' V hVopen]
    exact ⟨hxE, hxV⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · apply ContDiffOn.contMDiffOn
      change ContDiffOn ℝ 2 e ((e.restr V).source)
      exact hdiff.mono (fun y hy ↦ hVU (interior_subset hy.2))
    · apply ContDiffOn.contMDiffOn
      exact (ambientChart_symm_contDiff k l s T x hk hl hs).of_le
        (by simp) |>.contDiffOn

/-- Model coordinates of the chosen source chart at the given point. -/
def pointCoordinates (T : ℝ) (q : HalfCylinder T) : Model2 :=
  (chartAt (EuclideanHalfSpace 2) q q).1

/-- The actual position is locally a C² immersion at every point of its
standard half-cylinder, including its initial boundary circle. -/
theorem exteriorPosition_isImmersionAtOfComplement (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    Manifold.IsImmersionAtOfComplement (Normal k l s T (pointCoordinates T q))
      (𝓡∂ 2) 𝓘(ℝ, Ambient) 2 (exteriorPosition k l s T) q := by
  let a := (exists_boundaryChart T q).choose
  let d := boundaryChart T a
  have hqd : q ∈ d.source := (exists_boundaryChart T q).choose_spec
  let x : Model2 := (d q).1
  obtain ⟨c, hxc, hc, hceq⟩ := exists_compatible_ambientChart k l s T x hk hl hs
  have hreadq : reading k l s T x = exteriorPosition k l s T q := by
    have h := exteriorPosition_boundaryChart_symm k l s T a (d q)
    change exteriorPosition k l s T (d.symm (d q)) = reading k l s T x at h
    rw [d.left_inv hqd] at h
    exact h.symm
  let V : Set (EuclideanHalfSpace 2) :=
    (fun p : EuclideanHalfSpace 2 ↦ (p.1, (0 : Normal k l s T x))) ⁻¹'
      (localThickening k l s T x hk hl hs).source
  have hV : IsOpen V :=
    (localThickening k l s T x hk hl hs).open_source.preimage
      (continuous_subtype_val.prodMk continuous_const)
  let U : Set (HalfCylinder T) := d.source ∩ d ⁻¹' V
  have hU : IsOpen U := d.isOpen_inter_preimage hV
  have hqU : q ∈ U := ⟨hqd, mem_localThickening_source k l s T x hk hl hs⟩
  let D := d.restr U
  have hqD : q ∈ D.source := by
    rw [d.restr_source' U hU]
    exact ⟨hqd, hqU⟩
  have hD : D ∈ IsManifold.maximalAtlas (𝓡∂ 2) 2 (HalfCylinder T) := by
    have hd : d ∈ atlas (EuclideanHalfSpace 2) (HalfCylinder T) := ⟨a,rfl⟩
    have hdmax := IsManifold.subset_maximalAtlas (I := 𝓡∂ 2) (n := 2) hd
    exact restr_mem_maximalAtlas (contDiffGroupoid 2 (𝓡∂ 2)) hdmax hU
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (exteriorPosition_continuous k l s T).continuousAt
    (splitting k l s T x hk hl hs) D c hqD (hreadq ▸ hxc) hD hc
  intro y hy
  have hyrange : y ∈ Set.range (𝓡∂ 2) := D.extend_target_subset_range hy
  have hinv : ((𝓡∂ 2).symm y).1 = y := (𝓡∂ 2).right_inv hyrange
  have hsource := (D.extend (𝓡∂ 2)).map_target hy
  have hdsource : d.symm ((𝓡∂ 2).symm y) ∈ d.source ∩ U := by
    rw [OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_coe_symm] at hsource
    change D.symm ((𝓡∂ 2).symm y) ∈ D.source at hsource
    rw [d.restr_source' U hU] at hsource
    exact hsource
  have hpV : (𝓡∂ 2).symm y ∈ V := by
    have hp := hdsource.2.2
    have hptarget : (𝓡∂ 2).symm y ∈ d.target := by
      have hyt := hy
      rw [OpenPartialHomeomorph.extend_target] at hyt
      have h := hyt.1
      change (𝓡∂ 2).symm y ∈ (d.restr U).target at h
      rw [d.restr_target U] at h
      exact h.1
    change d (d.symm ((𝓡∂ 2).symm y)) ∈ V at hp
    rw [d.right_inv hptarget] at hp
    exact hp
  have hp : (((𝓡∂ 2).symm y).1, (0 : Normal k l s T x)) ∈
      (localThickening k l s T x hk hl hs).source := hpV
  change c (exteriorPosition k l s T (d.symm ((𝓡∂ 2).symm y))) = _
  rw [hceq, ambientChart_surface_normalForm k l s T a x hk hl hs _ hp, hinv]
  rfl

/-- The normal space has the derived dimension two. -/
theorem normal_finrank (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Module.finrank ℝ (Normal k l s T x) = 2 := by
  have h := (splitting k l s T x hk hl hs).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h
  simp only [Model2, finrank_euclideanSpace_fin] at h
  omega

/-- A derived identification of each actual normal space with the fixed
Euclidean two-dimensional complement, needed for the global immersion. -/
def normalEquiv (k l : ℕ) (s T : ℝ) (x : Model2)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Normal k l s T x ≃L[ℝ] Model2 :=
  (LinearEquiv.ofFinrankEq (Normal k l s T x) Model2
    (by rw [normal_finrank k l s T x hk hl hs]; simp [Model2])).toContinuousLinearEquiv

/-- The literal surface is globally a C² immersion in the standard boundary
model, with a single fixed complement across all source points. -/
theorem exteriorPosition_isImmersion (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Manifold.IsImmersion (𝓡∂ 2) 𝓘(ℝ, Ambient) 2 (exteriorPosition k l s T) := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := Model2)
  intro q
  exact (exteriorPosition_isImmersionAtOfComplement k l s T hk hl hs q).trans_F
    (normalEquiv k l s T (pointCoordinates T q) hk hl hs)

/-- A genuine C² immersion of the actual half-cylinder by its literal
Fraser–Sargent position, assembled from proved local normal-form charts. -/
def exteriorC2Immersion (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    HigherCodimensionImmersionCoordinates.C2Immersion 4 (M := HalfCylinder T) (𝓡∂ 2) where
  toFun := exteriorPosition k l s T
  isImmersion := exteriorPosition_isImmersion k l s T hk hl hs

theorem exteriorC2Immersion_toFun (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    (exteriorC2Immersion k l s T hk hl hs).toFun q = exteriorPosition k l s T q := rfl

end SteklovLean.FraserSargentLocalThickening

/-- info: 'SteklovLean.FraserSargentLocalThickening.readingDifferential_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.readingDifferential_injective

/-- info: 'SteklovLean.FraserSargentLocalThickening.splitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.splitting

/-- info: 'SteklovLean.FraserSargentLocalThickening.splitting_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.splitting_apply

/-- info: 'SteklovLean.FraserSargentLocalThickening.thickening_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.thickening_zero

/-- info: 'SteklovLean.FraserSargentLocalThickening.thickening_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.thickening_contDiff

/-- info: 'SteklovLean.FraserSargentLocalThickening.thickening_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.thickening_hasFDerivAt

/-- info: 'SteklovLean.FraserSargentLocalThickening.localThickening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.localThickening

/-- info: 'SteklovLean.FraserSargentLocalThickening.localThickening_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.localThickening_apply

/-- info: 'SteklovLean.FraserSargentLocalThickening.mem_localThickening_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.mem_localThickening_source

/-- info: 'SteklovLean.FraserSargentLocalThickening.mem_localThickening_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.mem_localThickening_target

/-- info: 'SteklovLean.FraserSargentLocalThickening.localThickening_symm_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.localThickening_symm_reading

/-- info: 'SteklovLean.FraserSargentLocalThickening.localThickening_symm_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.localThickening_symm_contDiffAt

/-- info: 'SteklovLean.FraserSargentLocalThickening.ambientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.ambientChart

/-- info: 'SteklovLean.FraserSargentLocalThickening.ambientChart_surface_normalForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.ambientChart_surface_normalForm

/-- info: 'SteklovLean.FraserSargentLocalThickening.ambientChart_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.ambientChart_contDiffAt

/-- info: 'SteklovLean.FraserSargentLocalThickening.ambientChart_symm_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.ambientChart_symm_contDiff

/-- info: 'SteklovLean.FraserSargentLocalThickening.exists_compatible_ambientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.exists_compatible_ambientChart

/-- info: 'SteklovLean.FraserSargentLocalThickening.exteriorPosition_isImmersionAtOfComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.exteriorPosition_isImmersionAtOfComplement

/-- info: 'SteklovLean.FraserSargentLocalThickening.normal_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.normal_finrank

/-- info: 'SteklovLean.FraserSargentLocalThickening.normalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.normalEquiv

/-- info: 'SteklovLean.FraserSargentLocalThickening.exteriorPosition_isImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.exteriorPosition_isImmersion

/-- info: 'SteklovLean.FraserSargentLocalThickening.exteriorC2Immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.exteriorC2Immersion

/-- info: 'SteklovLean.FraserSargentLocalThickening.exteriorC2Immersion_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentLocalThickening.exteriorC2Immersion_toFun
