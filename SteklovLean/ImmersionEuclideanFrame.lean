module

public import SteklovLean.ImmersionPullbackMetric
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Affine

@[expose] public section

/-!
# Changing the ambient Euclidean frame of a genuine immersion

An affine Euclidean isometry preserves the actual immersion property and the
induced metric. Translations are retained in position and disappear only after
differentiation. No common frame for different regular ends is assumed.
-/

noncomputable section

open Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.ImmersionEuclideanFrame

open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

private theorem frame_contMDiff (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, Ambient3) 𝓘(ℝ, Ambient3) n e :=
  e.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff

private theorem postcompose_at {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → Ambient3} {p : M}
    (h : IsImmersionAtOfComplement V I 𝓘(ℝ, Ambient3) 2 f p)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    IsImmersionAtOfComplement V I 𝓘(ℝ, Ambient3) 2 (e ∘ f) p := by
  let ψ := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans h.codChart
  have hsource : ψ.source = e.symm ⁻¹' h.codChart.source := by
    simp [ψ]
  have htarget : ψ.target = h.codChart.target := by
    simp [ψ]
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient3) 2 Ambient3 := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn _ _ 2 (h.codChart ∘ e.symm) ψ.source
      apply (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (frame_contMDiff e.symm 2).contMDiffOn
      intro z hz
      exact (show z ∈ e.symm ⁻¹' h.codChart.source from hsource ▸ hz)
    · change ContMDiffOn _ _ 2 (e ∘ h.codChart.symm) ψ.target
      rw [htarget]
      exact (frame_contMDiff e 2).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart ψ
    h.mem_domChart_source ?_ h.domChart_mem_maximalAtlas hψ ?_ ?_
  · rw [hsource]
    simpa using h.mem_codChart_source
  · intro q hq
    change e (f q) ∈ ψ.source
    rw [hsource]
    simpa using h.source_subset_preimage_source hq
  · intro y hy
    simpa [ψ, Function.comp_def, OpenPartialHomeomorph.extend] using h.writtenInCharts hy

/-- Postcomposition by an affine Euclidean isometry preserves the genuine
Mathlib immersion property, using transformed codomain charts. -/
theorem isImmersion_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    IsImmersion I 𝓘(ℝ, Ambient3) 2 (e ∘ F.toFun) := by
  have h : IsImmersionOfComplement F.isImmersion.complement I 𝓘(ℝ, Ambient3) 2
      (e ∘ F.toFun) := fun p ↦
    postcompose_at (F.isImmersion.isImmersionOfComplement_complement p) e
  exact h.isImmersion

/-- The same surface immersion in an independently chosen ambient frame. -/
def postcompose (F : C2Immersion (M := M) I) (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    C2Immersion (M := M) I where
  toFun := e ∘ F.toFun
  isImmersion := isImmersion_postcompose F e

@[simp]
theorem postcompose_toFun (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (p : M) :
    (postcompose F e).toFun p = e (F.toFun p) := rfl

/-- The differential changes by the linear isometry underlying the affine frame. -/
theorem ambientDifferential_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (p : M) :
    ambientDifferential (postcompose F e) p =
      e.linearIsometryEquiv.toContinuousLinearMap.comp (ambientDifferential F p) := by
  unfold ambientDifferential mvfderiv
  change mfderiv I 𝓘(ℝ, Ambient3) (e ∘ F.toFun) p = _
  rw [mfderiv_comp p ((frame_contMDiff e 2).mdifferentiableAt (by norm_num))
    (F.contMDiff_two.mdifferentiableAt (by norm_num)), mfderiv_eq_fderiv]
  change (fderiv ℝ e.toAffineIsometry.toContinuousAffineMap (F.toFun p)).comp _ = _
  rw [ContinuousAffineMap.fderiv]
  rfl

/-- The full pulled-back bilinear form is unchanged by a Euclidean frame change. -/
theorem pullbackInner_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (p : M) :
    pullbackInner (postcompose F e) p = pullbackInner F p := by
  ext v w
  simp only [pullbackInner_apply, ambientDifferential_postcompose, ContinuousLinearMap.comp_apply]
  exact e.linearIsometryEquiv.inner_map_map _ _

/-- Equality of the actual bundled C¹ metrics, including their topology-compatible data. -/
theorem pullbackMetric_postcompose [IsManifold I 2 M] [IsManifold I 1 M]
    (F : C2Immersion (M := M) I) (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) :
    pullbackContMDiffRiemannianMetric (postcompose F e) =
      pullbackContMDiffRiemannianMetric F := by
  have h : pullbackInner (postcompose F e) = pullbackInner F :=
    funext (pullbackInner_postcompose F e)
  unfold pullbackContMDiffRiemannianMetric
  congr 1

/-- The affine translation remains part of the position formula. -/
theorem postcompose_position (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (p : M) :
    (postcompose F e).toFun p = e.linearIsometryEquiv (F.toFun p) + e (0 : Ambient3) := by
  simpa using e.map_vadd (0 : Ambient3) (F.toFun p)

/-- Recover the original position from the independently framed immersion. -/
theorem position_from_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (p : M) :
    F.toFun p = e.symm.linearIsometryEquiv ((postcompose F e).toFun p) +
      e.symm (0 : Ambient3) := by
  simpa using postcompose_position (postcompose F e) e.symm p

/-- Matrix coefficient of the linear part of an affine Euclidean frame. -/
def frameCoefficient (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (i j : Fin 3) : ℝ :=
  ambientCoordinate i (e.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)))

theorem linear_frame_coordinate (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3)
    (z : Ambient3) (i : Fin 3) :
    ambientCoordinate i (e.linearIsometryEquiv z) =
      ∑ j : Fin 3, frameCoefficient e i j * ambientCoordinate j z := by
  have hz : (∑ j : Fin 3, z j • EuclideanSpace.single j (1 : ℝ)) = z := by
    ext i
    simp [Pi.single_apply]
  have h := congrArg (fun y ↦ ambientCoordinate i (e.linearIsometryEquiv y)) hz
  simpa [frameCoefficient, map_sum, map_smul, mul_comm] using h.symm

/-- Every original coordinate is an explicit affine combination of the
three coordinates in the independently chosen frame. -/
theorem immersionCoordinate_from_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (i : Fin 3) (p : M) :
    F.immersionCoordinate i p =
      (∑ j : Fin 3, frameCoefficient e.symm i j * (postcompose F e).immersionCoordinate j p) +
        ambientCoordinate i (e.symm (0 : Ambient3)) := by
  change ambientCoordinate i (F.toFun p) = _
  calc
    _ = ambientCoordinate i
        (e.symm.linearIsometryEquiv ((postcompose F e).toFun p) + e.symm (0 : Ambient3)) :=
      congrArg (ambientCoordinate i) (position_from_postcompose F e p)
    _ = _ := by rw [map_add, linear_frame_coordinate]; rfl

/-- The first coordinate derivatives obey the linear part of the same
affine reconstruction, in the original intrinsic tangent space. -/
theorem coordinateDifferential_from_postcompose (F : C2Immersion (M := M) I)
    (e : Ambient3 ≃ᵃⁱ[ℝ] Ambient3) (i : Fin 3) (p : M) (v : TangentSpace I p) :
    coordinateDifferential F i p v =
      ∑ j : Fin 3, frameCoefficient e.symm i j * coordinateDifferential (postcompose F e) j p v := by
  have hd : ambientDifferential F p v =
      e.symm.linearIsometryEquiv (ambientDifferential (postcompose F e) p v) := by
    rw [ambientDifferential_postcompose]
    change ambientDifferential F p v =
      e.linearIsometryEquiv.symm (e.linearIsometryEquiv (ambientDifferential F p v))
    exact (e.linearIsometryEquiv.symm_apply_apply _).symm
  simp only [coordinateDifferential_eq, ContinuousLinearMap.comp_apply]
  calc
    _ = ambientCoordinate i
        (e.symm.linearIsometryEquiv (ambientDifferential (postcompose F e) p v)) :=
      congrArg (ambientCoordinate i) hd
    _ = _ := linear_frame_coordinate e.symm _ i

end SteklovLean.ImmersionEuclideanFrame

/-- info: 'SteklovLean.ImmersionEuclideanFrame.isImmersion_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.isImmersion_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.postcompose_toFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.postcompose_toFun

/-- info: 'SteklovLean.ImmersionEuclideanFrame.ambientDifferential_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.ambientDifferential_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.pullbackInner_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.pullbackInner_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.pullbackMetric_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.pullbackMetric_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.postcompose_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.postcompose_position

/-- info: 'SteklovLean.ImmersionEuclideanFrame.position_from_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.position_from_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.frameCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.frameCoefficient

/-- info: 'SteklovLean.ImmersionEuclideanFrame.linear_frame_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.linear_frame_coordinate

/-- info: 'SteklovLean.ImmersionEuclideanFrame.immersionCoordinate_from_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.immersionCoordinate_from_postcompose

/-- info: 'SteklovLean.ImmersionEuclideanFrame.coordinateDifferential_from_postcompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionEuclideanFrame.coordinateDifferential_from_postcompose
