module

public import SteklovLean.RegularEndHeightExtension

@[expose] public section

/-!
# Constructing a C² regular end from its exterior Cartesian parametrization

A genuine Cartesian end homeomorphism, its local differential properties and
the ambient graph identity construct the geometric identification used by the
automatic transport chain. Only exterior regularity of the original height is
needed: RegularEndHeightExtension supplies the global height representative.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndCartesianConstruction

open ImmersionCoordinates HuberOssermanGraphCarrier RegularEndGraph
open RegularEndCoordinateGrowth RegularEndGraphTransportConstructor
open RegularEndSmoothParametrization RegularEndCoordinateHessianCompatibility
open RegularEndCoordinateAutomaticAssembly RegularEndHeightExtension

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  (F : C2Immersion (M := M) I)

/-- A Cartesian homeomorphism onto an actual open end constructs the exact
graph-range identification. No metric or volume equality is an input. -/
def immersedEndOfCartesianHomeomorph
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : Continuous f)
    {U : Set M} (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x) :
    ImmersedRegularGraphEndIdentification I hR f F where
  endSet := U
  endSet_open := hU
  endToGraph := φ.symm.trans ((positiveExteriorBaseHomeomorph hR).symm.trans
    (positiveExteriorGraphAmbient3Homeomorph hR hf))
  immersion_preserving := by
    intro q
    have h := himm (φ.symm q)
    rw [φ.apply_symm_apply] at h
    change F.toFun (q : M) = exteriorGraphCylinderAmbient3 hR f
      ((positiveExteriorBaseHomeomorph hR).symm (φ.symm q)).1
    rw [h]
    unfold positiveExteriorGraphAmbient3 exteriorGraphCylinderAmbient3
    unfold exteriorGraphCylinderMap exteriorGraphMapToAmbient exteriorGraphMap
    have hx := positiveExteriorBaseMap_mapInv hR (φ.symm q)
    change graphAmbientToAmbient3 (graphMap f (φ.symm q).1) =
      graphAmbientToAmbient3 (graphMap f
        (exteriorBaseCylinderMap hR ((positiveExteriorBaseHomeomorph hR).symm (φ.symm q)).1 : GraphBase))
    congr 2
    exact (congrArg Subtype.val hx).symm

/-- The derived cylinder chart is precisely the given Cartesian chart
composed with the polar-to-Cartesian homeomorphism. -/
theorem immersedEndOfCartesianHomeomorph_chart
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : Continuous f)
    {U : Set M} (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x)
    (p : positiveExteriorCylinderDomain R) :
    (immersedEndOfCartesianHomeomorph F hR f hf hU φ himm).chart I hf p =
      φ (positiveExteriorBaseHomeomorph hR p) := by
  change φ (positiveExteriorBaseHomeomorph hR
    ((positiveExteriorGraphAmbient3Homeomorph hR hf).symm
      (positiveExteriorGraphAmbient3Homeomorph hR hf p))) = _
  rw [(positiveExteriorGraphAmbient3Homeomorph hR hf).symm_apply_apply]

/-- The original C² Cartesian parametrization supplies both differential
conditions of the automatic end identification. -/
def c2EndOfCartesianHomeomorph
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    {U : Set M} (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x)
    (hreg : letI := positiveExteriorBaseChartedSpace R
      ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (φ x : M)))
    (hdiff : letI := positiveExteriorBaseChartedSpace R
      IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M))) :
    C2SmoothImmersedRegularGraphEndIdentification hR f hf F := by
  letI := positiveExteriorBaseChartedSpace R
  let G := immersedEndOfCartesianHomeomorph F hR f hf.continuous hU φ himm
  have heq : (fun x : positiveExteriorBase R ↦
      (G.chart I hf.continuous ((positiveExteriorBaseHomeomorph hR).symm x) : M)) =
        (fun x ↦ (φ x : M)) := by
    funext x
    rw [immersedEndOfCartesianHomeomorph_chart]
    simp
  let S : SmoothImmersedRegularGraphEndIdentification I hR f hf F :=
    { toImmersed := G
      cartesianParam_isLocalDiffeomorph := by
        rw [heq]
        exact hdiff }
  refine { toSmooth := S, cartesianParam_contMDiff_two := ?_ }
  change ContMDiff positiveExteriorGraphModel I 2
    (fun x ↦ (G.chart I hf.continuous ((positiveExteriorBaseHomeomorph hR).symm x) : M))
  rw [heq]
  exact hreg

/-- The constructed C² end retains exactly the source Cartesian parameter. -/
theorem c2EndOfCartesianHomeomorph_cartesianParam
    {R : ℝ} (hR : 0 < R) (f : GraphBase → ℝ) (hf : ContDiff ℝ 2 f)
    {U : Set M} (hU : IsOpen U) (φ : positiveExteriorBase R ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x)
    (hreg : letI := positiveExteriorBaseChartedSpace R
      ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (φ x : M)))
    (hdiff : letI := positiveExteriorBaseChartedSpace R
      IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M))) :
    (c2EndOfCartesianHomeomorph F hR f hf hU φ himm hreg hdiff).toSmooth.cartesianParam I =
      (fun x ↦ (φ x : M)) := by
  funext x
  change ((immersedEndOfCartesianHomeomorph F hR f hf.continuous hU φ himm).chart I hf.continuous
    ((positiveExteriorBaseHomeomorph hR).symm x) : M) = (φ x : M)
  rw [immersedEndOfCartesianHomeomorph_chart]
  simp

/-- The actual datum consumed by the geometric coordinate constructor is
obtained from an exterior-only regular height and a genuine Cartesian chart
of a smaller end. Global height regularity and all transported analytic data
are consequences. Restricting the source chart to that smaller end and the
compact-core cover remain separate geometric steps. -/
theorem exists_C2RegularGraphEndDatum_of_exterior_height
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
    {U : Set M} (hU : IsOpen U) (φ : positiveExteriorBase S ≃ₜ U)
    (himm : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 f x)
    (hreg : letI := positiveExteriorBaseChartedSpace S
      ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (φ x : M)))
    (hdiff : letI := positiveExteriorBaseChartedSpace S
      IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M))) :
    ∃ D : C2RegularGraphEndDatum I F, D.R = S ∧
      (∀ x, S ≤ ‖x‖ → D.f x = f x) ∧
      D.identification.toSmooth.toImmersed.endSet = U := by
  rcases exists_global_regular_height hR hRS hf A B C A₀ A₂ Cslope hvalue hsecond hslope with
    ⟨g, hg, heq, hv, hh, hs⟩
  have himmG : ∀ x, F.toFun (φ x : M) = positiveExteriorGraphAmbient3 g x := by
    intro x
    rw [himm]
    unfold positiveExteriorGraphAmbient3 graphMap
    rw [heq x.1 x.2.1.le]
  let D : C2RegularGraphEndDatum I F :=
    { R := S
      hR := lt_trans hR hRS
      f := g
      hf := hg
      identification := c2EndOfCartesianHomeomorph F (lt_trans hR hRS) g hg hU φ himmG hreg hdiff
      a := A
      b0 := B
      C := C
      A0 := A₀
      A2 := A₂
      Cslope := Cslope
      hA0 := hA₀
      hA2 := hA₂
      hCslope := hCslope
      residual_value := hv
      residual_hessian := hh
      slope := hs }
  exact ⟨D, rfl, heq, rfl⟩

end SteklovLean.RegularEndCartesianConstruction

/-- info: 'SteklovLean.RegularEndCartesianConstruction.immersedEndOfCartesianHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianConstruction.immersedEndOfCartesianHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianConstruction.immersedEndOfCartesianHomeomorph_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianConstruction.immersedEndOfCartesianHomeomorph_chart

/-- info: 'SteklovLean.RegularEndCartesianConstruction.c2EndOfCartesianHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianConstruction.c2EndOfCartesianHomeomorph

/-- info: 'SteklovLean.RegularEndCartesianConstruction.c2EndOfCartesianHomeomorph_cartesianParam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianConstruction.c2EndOfCartesianHomeomorph_cartesianParam

/-- info: 'SteklovLean.RegularEndCartesianConstruction.exists_C2RegularGraphEndDatum_of_exterior_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCartesianConstruction.exists_C2RegularGraphEndDatum_of_exterior_height
