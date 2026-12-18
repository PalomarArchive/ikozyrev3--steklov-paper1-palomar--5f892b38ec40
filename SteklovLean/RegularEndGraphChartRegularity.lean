module

public import SteklovLean.RegularEndCompactCore
public import SteklovLean.ImmersionEuclideanFrame
public import SteklovLean.ExteriorGraphImmersionWitness

@[expose] public section

/-! # Differential properties derived from the original graph identification

A homeomorphism onto an open part of the original immersed surface and its
literal graph identity suffice. Smoothness of the parametrization follows by
reflection through the actual immersion; its inverse is the horizontal
projection in the given affine Euclidean frame. Neither differential property
of the end chart is an additional premise.
-/
noncomputable section
open Manifold Set
open scoped ContDiff Manifold Topology
namespace SteklovLean.RegularEndGraphChartRegularity
open ImmersionCoordinates ImmersionEuclideanFrame RegularEndSmoothParametrization
open RegularEndGraph ExteriorGraphImmersionWitness

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- Exterior C2 regularity of the height gives C2 regularity of its actual graph. -/
theorem graph_contMDiff {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖}) :
    letI := positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel 𝓘(ℝ, Ambient3) 2
      (positiveExteriorGraphAmbient3 (R := R) f) := by
  let := positiveExteriorBaseChartedSpace R
  have hv : ContMDiff positiveExteriorGraphModel 𝓘(ℝ, GraphBase) 2
      (Subtype.val : positiveExteriorBase R → GraphBase) :=
    contMDiff_isOpenEmbedding (I := positiveExteriorGraphModel)
      (isOpen_positiveExteriorBase_set R).isOpenEmbedding_subtypeVal
  intro x
  have hfAt := hf.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds x.2.1)
  have h := Lce.toContinuousLinearMap.contMDiff.contMDiffAt.comp x ((hv x).prodMk_space
    (hfAt.contMDiffAt.comp x (hv x)))
  convert! h using 1

/-- The actual C2 immersion reflects smoothness of the given graph parametrization. -/
theorem chart_contMDiff {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖}) {U : Set M}
    (φ : positiveExteriorBase R ≃ₜ U) (frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3)
    (hgraph : ∀ x, frame (F.toFun (φ x : M)) = positiveExteriorGraphAmbient3 f x) :
    letI := positiveExteriorBaseChartedSpace R
    ContMDiff positiveExteriorGraphModel I 2 (fun x ↦ (φ x : M)) := by
  let := positiveExteriorBaseChartedSpace R
  apply (ContMDiff.iff_comp_isImmersion (isImmersion_postcompose F frame)).mpr
  refine ⟨continuous_subtype_val.comp φ.continuous, ?_⟩
  have heq : (frame ∘ F.toFun) ∘ (fun x ↦ (φ x : M)) =
      positiveExteriorGraphAmbient3 f := funext hgraph
  rw [heq]
  exact graph_contMDiff hf

/-- Local C1 invertibility is derived from the literal horizontal inverse projection. -/
theorem chart_isLocalDiffeomorph {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖}) {U : Set M} (hU : IsOpen U)
    (φ : positiveExteriorBase R ≃ₜ U) (frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3)
    (hgraph : ∀ x, frame (F.toFun (φ x : M)) = positiveExteriorGraphAmbient3 f x) :
    letI := positiveExteriorBaseChartedSpace R
    IsLocalDiffeomorph positiveExteriorGraphModel I 1 (fun x ↦ (φ x : M)) := by
  let := positiveExteriorBaseChartedSpace R
  let B : M → GraphBase := fun p ↦ WithLp.toLp 2
    ((frame (F.toFun p)) 0, (frame (F.toFun p)) 1)
  have hB : ContMDiff I 𝓘(ℝ, GraphBase) 2 B := by
    have h := ((postcompose F frame).immersionCoordinate_contMDiff_two 0).prodMk_space
      ((postcompose F frame).immersionCoordinate_contMDiff_two 1)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.contMDiff.comp h
  have hBφ (x : positiveExteriorBase R) : B (φ x : M) = x.1 := by
    dsimp only [B]
    rw [hgraph]
    rfl
  let b := positiveExteriorBaseSubtypePartialDiffeomorph R
  have hb (x : positiveExteriorBase R) : b.symm x.1 = x := b.left_inv (Set.mem_univ x)
  have hmem (p : M) (hp : p ∈ U) : R < ‖B p‖ ∧ 1 < ‖B p‖ := by
    let x := φ.symm ⟨p, hp⟩
    have hx : (φ x : M) = p := by simp [x]
    rw [← hx, hBφ]
    exact x.2
  let P : PartialDiffeomorph positiveExteriorGraphModel I (positiveExteriorBase R) M 1 :=
    { toFun := fun x ↦ (φ x : M)
      invFun := b.symm ∘ B
      source := Set.univ
      target := U
      map_source' := fun x _ ↦ (φ x).2
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun x _ ↦ by dsimp only [Function.comp_apply]; rw [hBφ, hb]
      right_inv' := by
        intro p hp
        let x := φ.symm ⟨p, hp⟩
        have hx : (φ x : M) = p := by simp [x]
        dsimp only [Function.comp_apply]
        rw [← hx, hBφ, hb]
      open_source := isOpen_univ
      open_target := hU
      contMDiffOn_toFun := ((chart_contMDiff hf φ frame hgraph).of_le (by norm_num)).contMDiffOn
      contMDiffOn_invFun := by
        apply b.symm.contMDiffOn.comp (hB.of_le (by norm_num)).contMDiffOn
        intro p hp
        exact ⟨⟨B p, hmem p hp⟩, Set.mem_univ _, rfl⟩ }
  intro x
  exact P.isLocalDiffeomorphAt _ _ _ (Set.mem_univ x)

/-- The actual article graph chart is a local `C²` diffeomorphism. Its
inverse is the horizontal projection of the framed immersion, restricted
back to the open Cartesian exterior. -/
theorem chart_isLocalDiffeomorph_two {R : ℝ} {f : GraphBase → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | R < ‖x‖}) {U : Set M} (hU : IsOpen U)
    (φ : positiveExteriorBase R ≃ₜ U) (frame : Ambient3 ≃ᵃⁱ[ℝ] Ambient3)
    (hgraph : ∀ x, frame (F.toFun (φ x : M)) = positiveExteriorGraphAmbient3 f x) :
    letI := positiveExteriorBaseChartedSpace R
    IsLocalDiffeomorph positiveExteriorGraphModel I 2
      (fun x ↦ (φ x : M)) := by
  letI := positiveExteriorBaseChartedSpace R
  let B : M → GraphBase := fun p ↦ WithLp.toLp 2
    ((frame (F.toFun p)) 0, (frame (F.toFun p)) 1)
  have hB : ContMDiff I 𝓘(ℝ, GraphBase) 2 B := by
    have h := ((postcompose F frame).immersionCoordinate_contMDiff_two 0).prodMk_space
      ((postcompose F frame).immersionCoordinate_contMDiff_two 1)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.contMDiff.comp h
  have hBφ (x : positiveExteriorBase R) : B (φ x : M) = x.1 := by
    dsimp only [B]
    rw [hgraph]
    rfl
  let b := positiveExteriorBaseSubtypePartialDiffeomorph_two R
  have hb (x : positiveExteriorBase R) : b.symm x.1 = x := b.left_inv (Set.mem_univ x)
  have hmem (p : M) (hp : p ∈ U) : R < ‖B p‖ ∧ 1 < ‖B p‖ := by
    let x := φ.symm ⟨p, hp⟩
    have hx : (φ x : M) = p := by simp [x]
    rw [← hx, hBφ]
    exact x.2
  let P : PartialDiffeomorph positiveExteriorGraphModel I (positiveExteriorBase R) M 2 :=
    { toFun := fun x ↦ (φ x : M)
      invFun := b.symm ∘ B
      source := Set.univ
      target := U
      map_source' := fun x _ ↦ (φ x).2
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun x _ ↦ by dsimp only [Function.comp_apply]; rw [hBφ, hb]
      right_inv' := by
        intro p hp
        let x := φ.symm ⟨p, hp⟩
        have hx : (φ x : M) = p := by simp [x]
        dsimp only [Function.comp_apply]
        rw [← hx, hBφ, hb]
      open_source := isOpen_univ
      open_target := hU
      contMDiffOn_toFun := (chart_contMDiff hf φ frame hgraph).contMDiffOn
      contMDiffOn_invFun := by
        apply b.symm.contMDiffOn.comp hB.contMDiffOn
        intro p hp
        exact ⟨⟨B p, hmem p hp⟩, Set.mem_univ _, rfl⟩ }
  intro x
  exact P.isLocalDiffeomorphAt _ _ _ (Set.mem_univ x)

end SteklovLean.RegularEndGraphChartRegularity

/-- info: 'SteklovLean.RegularEndGraphChartRegularity.graph_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphChartRegularity.graph_contMDiff

/-- info: 'SteklovLean.RegularEndGraphChartRegularity.chart_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphChartRegularity.chart_contMDiff

/-- info: 'SteklovLean.RegularEndGraphChartRegularity.chart_isLocalDiffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphChartRegularity.chart_isLocalDiffeomorph

/-- info: 'SteklovLean.RegularEndGraphChartRegularity.chart_isLocalDiffeomorph_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndGraphChartRegularity.chart_isLocalDiffeomorph_two
