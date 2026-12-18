module

public import SteklovLean.RegularEndCartesianConstruction

@[expose] public section

/-!
# Restricting a Cartesian regular-end chart to a larger radius

The smaller end, its open image and its Cartesian chart are constructed.
The source map is a smooth local diffeomorphism, so restricting the actual
surface parametrization preserves its differential properties.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndCartesianRestriction

open RegularEndSmoothParametrization RegularEndGraphTransportConstructor
open RegularEndCartesianConstruction ImmersionCoordinates

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

/-- Inclusion of a farther Cartesian end into the original end. -/
def baseInclusion {R S : ℝ} (hRS : R ≤ S) (x : positiveExteriorBase S) :
    positiveExteriorBase R :=
  ⟨x.1, lt_of_le_of_lt hRS x.2.1, x.2.2⟩

def baseRestrictionHomeomorph {R S : ℝ} (hRS : R ≤ S) :
    positiveExteriorBase S ≃ₜ {x : positiveExteriorBase R // S < ‖(x : GraphBase)‖} where
  toFun x := ⟨baseInclusion hRS x, x.2.1⟩
  invFun x := ⟨x.1.1, x.2, x.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold baseInclusion; fun_prop
  continuous_invFun := by fun_prop

theorem isEmbedding_baseInclusion {R S : ℝ} (hRS : R ≤ S) :
    Topology.IsEmbedding (baseInclusion hRS) :=
  Topology.IsEmbedding.subtypeVal.comp (baseRestrictionHomeomorph hRS).isEmbedding

theorem isOpenMap_baseInclusion {R S : ℝ} (hRS : R ≤ S) :
    IsOpenMap (baseInclusion hRS) :=
  (isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)).isOpenMap_subtype_val.comp
    (baseRestrictionHomeomorph hRS).isOpenMap

/-- In ordinary Cartesian coordinates the inclusion is the inverse original
open-subset chart composed with the new open-subset chart. -/
theorem baseInclusion_eq_chart_comp {R S : ℝ} (hRS : R ≤ S) :
    letI := positiveExteriorBaseChartedSpace R
    letI := positiveExteriorBaseChartedSpace S
    baseInclusion hRS =
      (positiveExteriorBaseSubtypePartialDiffeomorph R).symm ∘
        (positiveExteriorBaseSubtypePartialDiffeomorph S) := by
  let : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  let : ChartedSpace GraphBase (positiveExteriorBase S) := positiveExteriorBaseChartedSpace S
  funext x
  change baseInclusion hRS x =
    (positiveExteriorBaseSubtypePartialDiffeomorph R).symm
      ((positiveExteriorBaseSubtypePartialDiffeomorph R) (baseInclusion hRS x))
  exact ((positiveExteriorBaseSubtypePartialDiffeomorph R).left_inv (by
    change baseInclusion hRS x ∈ Set.univ
    trivial)).symm

theorem contMDiff_baseInclusion {R S : ℝ} (hRS : R ≤ S) (n : WithTop ℕ∞) :
    letI := positiveExteriorBaseChartedSpace R
    letI := positiveExteriorBaseChartedSpace S
    ContMDiff positiveExteriorGraphModel positiveExteriorGraphModel n (baseInclusion hRS) := by
  let : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  let : ChartedSpace GraphBase (positiveExteriorBase S) := positiveExteriorBaseChartedSpace S
  let hR := (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  let hS := (isOpen_positiveExteriorBase_set S).isOpenEmbedding_subtypeVal
  rw [baseInclusion_eq_chart_comp hRS]
  intro x
  have hinv : ContMDiffAt positiveExteriorGraphModel positiveExteriorGraphModel n
      (positiveExteriorBaseSubtypePartialDiffeomorph R).symm (x : GraphBase) := by
    apply (contMDiffOn_isOpenEmbedding_symm (I := positiveExteriorGraphModel) (n := n) hR).contMDiffAt
    exact hR.isOpen_range.mem_nhds ⟨baseInclusion hRS x, rfl⟩
  exact (hinv.comp x
    (contMDiff_isOpenEmbedding (I := positiveExteriorGraphModel) (n := n) hS x)).contMDiffWithinAt

theorem isLocalDiffeomorph_baseInclusion {R S : ℝ} (hRS : R ≤ S) :
    letI := positiveExteriorBaseChartedSpace R
    letI := positiveExteriorBaseChartedSpace S
    IsLocalDiffeomorph positiveExteriorGraphModel positiveExteriorGraphModel 1 (baseInclusion hRS) := by
  let : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  let : ChartedSpace GraphBase (positiveExteriorBase S) := positiveExteriorBaseChartedSpace S
  rw [baseInclusion_eq_chart_comp hRS]
  intro x
  have hs : x ∈ (positiveExteriorBaseSubtypePartialDiffeomorph S).source := by
    change x ∈ Set.univ
    trivial
  have hr : (positiveExteriorBaseSubtypePartialDiffeomorph S) x ∈
      (positiveExteriorBaseSubtypePartialDiffeomorph R).target := by
    exact (positiveExteriorBaseSubtypePartialDiffeomorph R).map_source
      (show baseInclusion hRS x ∈ (positiveExteriorBaseSubtypePartialDiffeomorph R).source by
        change baseInclusion hRS x ∈ Set.univ
        trivial)
  exact IsLocalDiffeomorphAt.comp positiveExteriorGraphModel (positiveExteriorBase R)
    ((positiveExteriorBaseSubtypePartialDiffeomorph S).isLocalDiffeomorphAt _ _ _ hs)
    ((positiveExteriorBaseSubtypePartialDiffeomorph R).symm.isLocalDiffeomorphAt _ _ _ hr)

section Surface

variable {M : Type*} [TopologicalSpace M] {U : Set M}

/-- The actual image of the restricted source chart in the surface. -/
def restrictedEnd {R S : ℝ} (hRS : R ≤ S) (φ : positiveExteriorBase R ≃ₜ U) : Set M :=
  Set.range (fun x : positiveExteriorBase S ↦ (φ (baseInclusion hRS x) : M))

theorem isOpen_restrictedEnd {R S : ℝ} (hRS : R ≤ S)
    (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U) :
    IsOpen (restrictedEnd hRS φ) := by
  exact (hU.isOpenMap_subtype_val.comp
    (φ.isOpenMap.comp (isOpenMap_baseInclusion hRS))).isOpen_range

/-- The restricted end chart is constructed from the original homeomorphism. -/
def restrictedCartesianHomeomorph {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U) :
    positiveExteriorBase S ≃ₜ restrictedEnd hRS φ :=
  (Topology.IsEmbedding.subtypeVal.comp
    (φ.isEmbedding.comp (isEmbedding_baseInclusion hRS))).toHomeomorph

theorem restrictedCartesianHomeomorph_apply {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U) (x : positiveExteriorBase S) :
    (restrictedCartesianHomeomorph hRS φ x : M) = (φ (baseInclusion hRS x) : M) := rfl

theorem restrictedEnd_subset {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U) : restrictedEnd hRS φ ⊆ U := by
  rintro _ ⟨x, rfl⟩
  exact (φ (baseInclusion hRS x)).2

/-- The removed part is exactly the finite radial annulus in the original
chart. This identifies the geometric set needed when enlarging the core. -/
theorem mem_restrictedEnd_iff {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U) (x : positiveExteriorBase R) :
    (φ x : M) ∈ restrictedEnd hRS φ ↔ S < ‖(x : GraphBase)‖ := by
  constructor
  · rintro ⟨y, hy⟩
    have hxy : baseInclusion hRS y = x := φ.injective (Subtype.ext hy)
    have hval := congrArg Subtype.val hxy
    exact hval ▸ y.2.1
  · intro hx
    let y : positiveExteriorBase S := ⟨x.1, hx, x.2.2⟩
    exact ⟨y, rfl⟩

end Surface

section Geometry

open RegularEndGraph RegularEndCoordinateAutomaticAssembly

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {U : Set M}

theorem contMDiff_restrictedCartesianHomeomorph {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U) (n : WithTop ℕ∞)
    (hreg : letI := positiveExteriorBaseChartedSpace R
      ContMDiff positiveExteriorGraphModel I n (fun x ↦ (φ x : M))) :
    letI := positiveExteriorBaseChartedSpace S
    ContMDiff positiveExteriorGraphModel I n
      (fun x ↦ (restrictedCartesianHomeomorph hRS φ x : M)) := by
  let : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  let : ChartedSpace GraphBase (positiveExteriorBase S) := positiveExteriorBaseChartedSpace S
  exact hreg.comp (contMDiff_baseInclusion hRS n)

theorem isLocalDiffeomorph_restrictedCartesianHomeomorph {R S : ℝ} (hRS : R ≤ S)
    (φ : positiveExteriorBase R ≃ₜ U)
    (hdiff : letI := positiveExteriorBaseChartedSpace R
      IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M))) :
    letI := positiveExteriorBaseChartedSpace S
    IsLocalDiffeomorph positiveExteriorGraphModel I 1
      (fun x ↦ (restrictedCartesianHomeomorph hRS φ x : M)) := by
  let : ChartedSpace GraphBase (positiveExteriorBase R) := positiveExteriorBaseChartedSpace R
  let : ChartedSpace GraphBase (positiveExteriorBase S) := positiveExteriorBaseChartedSpace S
  intro x
  exact IsLocalDiffeomorphAt.comp I M (isLocalDiffeomorph_baseInclusion hRS x)
    (hdiff (baseInclusion hRS x))

/-- Starting with the original exterior chart, both the smaller geometric
end and the globally C² height are constructed at any larger radius. This is
the actual C2RegularGraphEndDatum consumed by the coordinate assembly. -/
theorem exists_C2RegularGraphEndDatum_of_original_chart
    (F : C2Immersion (M := M) I)
    {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    {f : GraphBase → ℝ} (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖})
    (A B : ℝ) (C : ℝ × ℝ) (A₀ A₂ Cslope : ℝ)
    (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂) (hCslope : 0 ≤ Cslope)
    (hvalue : ∀ x : exteriorBase R,
      |cartesianRegularResidual f A B C x.1| ≤ A₀ / ‖(x : GraphBase)‖ ^ 2)
    (hsecond : ∀ x : exteriorBase R, ∀ m : Fin 2 → GraphBase,
      |iteratedFDeriv ℝ 2 (cartesianRegularResidual f A B C) x.1 m| ≤
        A₂ * ‖m 0‖ * ‖m 1‖ / ‖(x : GraphBase)‖ ^ 4)
    (hslope : ∀ x : exteriorBase R, ‖fderiv ℝ f x.1‖ ≤ Cslope)
    (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x)
    (hreg : letI := positiveExteriorBaseChartedSpace R
      ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (φ x : M)))
    (hdiff : letI := positiveExteriorBaseChartedSpace R
      IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M))) :
    ∃ D : C2RegularGraphEndDatum I F, D.R = S ∧
      (∀ x, S ≤ ‖x‖ → D.f x = f x) ∧
      D.identification.toSmooth.toImmersed.endSet = restrictedEnd hRS.le φ := by
  apply exists_C2RegularGraphEndDatum_of_exterior_height F hR hRS hf A B C A₀ A₂ Cslope
    hA₀ hA₂ hCslope hvalue hsecond hslope
    (isOpen_restrictedEnd hRS.le hU φ) (restrictedCartesianHomeomorph hRS.le φ)
  · intro x
    exact himm (baseInclusion hRS.le x)
  · exact contMDiff_restrictedCartesianHomeomorph hRS.le φ 2 hreg
  · exact isLocalDiffeomorph_restrictedCartesianHomeomorph hRS.le φ hdiff

end Geometry

end SteklovLean.RegularEndCartesianRestriction

/-- info: 'SteklovLean.RegularEndCartesianRestriction.baseInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.baseInclusion

/-- info: 'SteklovLean.RegularEndCartesianRestriction.baseRestrictionHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.baseRestrictionHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianRestriction.isEmbedding_baseInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.isEmbedding_baseInclusion

/-- info: 'SteklovLean.RegularEndCartesianRestriction.isOpenMap_baseInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.isOpenMap_baseInclusion

/-- info: 'SteklovLean.RegularEndCartesianRestriction.baseInclusion_eq_chart_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.baseInclusion_eq_chart_comp

/-- info: 'SteklovLean.RegularEndCartesianRestriction.contMDiff_baseInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.contMDiff_baseInclusion

/-- info: 'SteklovLean.RegularEndCartesianRestriction.isLocalDiffeomorph_baseInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.isLocalDiffeomorph_baseInclusion

/-- info: 'SteklovLean.RegularEndCartesianRestriction.restrictedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.restrictedEnd

/-- info: 'SteklovLean.RegularEndCartesianRestriction.isOpen_restrictedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.isOpen_restrictedEnd

/-- info: 'SteklovLean.RegularEndCartesianRestriction.restrictedCartesianHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.restrictedCartesianHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianRestriction.restrictedCartesianHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.restrictedCartesianHomeomorph_apply

/-- info: 'SteklovLean.RegularEndCartesianRestriction.restrictedEnd_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.restrictedEnd_subset

/-- info: 'SteklovLean.RegularEndCartesianRestriction.mem_restrictedEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.mem_restrictedEnd_iff

/-- info: 'SteklovLean.RegularEndCartesianRestriction.contMDiff_restrictedCartesianHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.contMDiff_restrictedCartesianHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianRestriction.isLocalDiffeomorph_restrictedCartesianHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.isLocalDiffeomorph_restrictedCartesianHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianRestriction.exists_C2RegularGraphEndDatum_of_original_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianRestriction.exists_C2RegularGraphEndDatum_of_original_chart
