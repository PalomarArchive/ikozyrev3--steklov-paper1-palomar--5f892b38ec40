module

public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! General local thickening of a C² Euclidean surface reading with injective
differential. This reuses the tangent/normal construction of the existing
FraserSargentLocalThickening argument without any example-specific input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2.AmbientThickening
variable {ambientDim : ℕ}

variable (f : Plane → (EuclideanSpace ℝ (Fin ambientDim))) (x : Plane)

abbrev Normal := ↥(fderiv ℝ f x).rangeᗮ

def splitting (hinj : Function.Injective (fderiv ℝ f x)) :
    (Plane × Normal f x) ≃L[ℝ] (EuclideanSpace ℝ (Fin ambientDim)) :=
  ((LinearEquiv.ofInjective (fderiv ℝ f x).toLinearMap hinj).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ (Normal f x))).trans
      ((fderiv ℝ f x).range.prodEquivOfIsTopCompl _
        (fderiv ℝ f x).range.isTopCompl_orthogonal)

@[simp] theorem splitting_apply (hinj : Function.Injective (fderiv ℝ f x))
    (v : Plane) (n : Normal f x) :
    splitting f x hinj (v, n) = fderiv ℝ f x v + (n : (EuclideanSpace ℝ (Fin ambientDim))) := rfl

def thickening (p : Plane × Normal f x) : (EuclideanSpace ℝ (Fin ambientDim)) := f p.1 + (p.2 : (EuclideanSpace ℝ (Fin ambientDim)))

@[simp] theorem thickening_zero (y : Plane) : thickening f x (y, 0) = f y := by
  simp [thickening]

theorem thickening_contDiff (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (thickening f x) :=
  (hf.comp contDiff_fst).add
    (((fderiv ℝ f x).rangeᗮ).subtypeL.contDiff.comp contDiff_snd)

theorem thickening_hasFDerivAt (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    HasFDerivAt (thickening f x) (splitting f x hinj).toContinuousLinearMap (x, 0) := by
  have hread : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable (by norm_num) x).hasFDerivAt
  have h := (hread.comp (x, (0 : Normal f x)) hasFDerivAt_fst).add
    (((fderiv ℝ f x).rangeᗮ).subtypeL.hasFDerivAt.comp (x, (0 : Normal f x))
      hasFDerivAt_snd)
  have heq : (fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ Plane (Normal f x)) +
      ((fderiv ℝ f x).rangeᗮ).subtypeL.comp
        (ContinuousLinearMap.snd ℝ Plane (Normal f x)) =
      (splitting f x hinj).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    exact (splitting_apply f x hinj p.1 p.2).symm
  exact heq ▸ h

/-- The ambient inverse function theorem supplies a real local thickening. -/
def localThickening (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x)) :
    OpenPartialHomeomorph (Plane × Normal f x) (EuclideanSpace ℝ (Fin ambientDim)) :=
  (thickening_contDiff f x hf).contDiffAt.toOpenPartialHomeomorph
    (thickening f x) (thickening_hasFDerivAt f x hf hinj) (by norm_num)

@[simp] theorem localThickening_apply (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) (p : Plane × Normal f x) :
    localThickening f x hf hinj p = thickening f x p := by
  exact congrFun (ContDiffAt.toOpenPartialHomeomorph_coe
    (thickening_contDiff f x hf).contDiffAt
    (thickening_hasFDerivAt f x hf hinj) (by norm_num)) p

theorem center_mem_source (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x)) :
    (x, (0 : Normal f x)) ∈ (localThickening f x hf hinj).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

theorem center_mem_target (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x)) :
    f x ∈ (localThickening f x hf hinj).target := by
  have h := (localThickening f x hf hinj).map_source (center_mem_source f x hf hinj)
  simpa only [localThickening_apply, thickening_zero] using h

theorem symm_reading (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x))
    (y : Plane) (hy : (y, (0 : Normal f x)) ∈ (localThickening f x hf hinj).source) :
    (localThickening f x hf hinj).symm (f y) = (y, 0) := by
  have h := (localThickening f x hf hinj).left_inv hy
  simpa only [localThickening_apply, thickening_zero] using h

theorem symm_contDiffAt (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x)) :
    ContDiffAt ℝ 2 (localThickening f x hf hinj).symm (f x) := by
  have h := (thickening_contDiff f x hf).contDiffAt.to_localInverse
    (thickening_hasFDerivAt f x hf hinj) (by norm_num)
  change ContDiffAt ℝ 2 (localThickening f x hf hinj).symm
    (thickening f x (x, 0)) at h
  simpa only [thickening_zero] using h

/-- The ambient chart carries the surface slice to the linear tangent inclusion. -/
def ambientChart (hf : ContDiff ℝ 2 f) (hinj : Function.Injective (fderiv ℝ f x)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin ambientDim)) (EuclideanSpace ℝ (Fin ambientDim)) :=
  (localThickening f x hf hinj).symm.trans
    (splitting f x hinj).toHomeomorph.toOpenPartialHomeomorph

theorem ambientChart_normalForm (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) (y : Plane)
    (hy : (y, (0 : Normal f x)) ∈ (localThickening f x hf hinj).source) :
    ambientChart f x hf hinj (f y) = splitting f x hinj (y, 0) := by
  change splitting f x hinj ((localThickening f x hf hinj).symm (f y)) = _
  rw [symm_reading f x hf hinj y hy]

theorem ambientChart_contDiffAt (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ContDiffAt ℝ 2 (ambientChart f x hf hinj) (f x) :=
  (splitting f x hinj).contDiff.contDiffAt.comp _ (symm_contDiffAt f x hf hinj)

theorem ambientChart_symm_contDiff (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ContDiff ℝ 2 (ambientChart f x hf hinj).symm := by
  have h := (thickening_contDiff f x hf).comp (splitting f x hinj).symm.contDiff
  convert h using 1
  funext y
  exact localThickening_apply f x hf hinj _

/-- Restriction supplies an actual compatible ambient chart; the forward map
is the derived normal form, with no chart assumed in the geometric input. -/
theorem exists_compatible_ambientChart (hf : ContDiff ℝ 2 f)
    (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin ambientDim)) (EuclideanSpace ℝ (Fin ambientDim)),
      f x ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, (EuclideanSpace ℝ (Fin ambientDim))) 2 (EuclideanSpace ℝ (Fin ambientDim)) ∧
      (c : (EuclideanSpace ℝ (Fin ambientDim)) → (EuclideanSpace ℝ (Fin ambientDim))) = ambientChart f x hf hinj := by
  let e := ambientChart f x hf hinj
  obtain ⟨U, hU, hdiff⟩ := (ambientChart_contDiffAt f x hf hinj).contDiffOn
    (m := 2) (by norm_num) (by norm_num)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hxE : f x ∈ e.source := by
    change f x ∈ (ambientChart f x hf hinj).source
    simp only [ambientChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.preimage_univ, Set.inter_univ]
    exact center_mem_target f x hf hinj
  refine ⟨e.restr V, ?_, ?_, rfl⟩
  · rw [e.restr_source' V hVopen]
    exact ⟨hxE, hxV⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · apply ContDiffOn.contMDiffOn
      change ContDiffOn ℝ 2 e ((e.restr V).source)
      exact hdiff.mono (fun y hy ↦ hVU (interior_subset hy.2))
    · apply ContDiffOn.contMDiffOn
      exact (ambientChart_symm_contDiff f x hf hinj).contDiffOn

theorem normal_finrank (hinj : Function.Injective (fderiv ℝ f x)) :
    Module.finrank ℝ (Normal f x) = ambientDim - 2 := by
  have h := (splitting f x hinj).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h
  simp only [Plane, finrank_euclideanSpace_fin] at h
  omega

/-- A fixed one-dimensional complement, independent of the source point. -/
def normalEquivFixed (hinj : Function.Injective (fderiv ℝ f x)) :
    Normal f x ≃L[ℝ] EuclideanSpace ℝ (Fin (ambientDim-2)) :=
  (LinearEquiv.ofFinrankEq (Normal f x) (EuclideanSpace ℝ (Fin (ambientDim-2)))
    (by rw [normal_finrank f x hinj]; simp)).toContinuousLinearEquiv

end Palomar.Paper1.BridgeV2.AmbientThickening
