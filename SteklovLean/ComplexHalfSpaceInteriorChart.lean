module

public import SteklovLean.EuclideanHalfSpaceComplex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

@[expose] public section

/-!
# A complex chart for the interior of the two-dimensional half-space model

The map `(x,y) ↦ (x, exp y)` identifies `ℂ` with the strict interior of
`EuclideanHalfSpace 2`.  This supplies the ambient-model chart needed to add
interior punctures while retaining the same manifold-with-boundary model.
-/

noncomputable section

set_option linter.style.haveILetI false

open Complex InnerProductSpace Metric Set WithLp Topology
open scoped Manifold

namespace SteklovLean.ComplexHalfSpaceInteriorChart

open EuclideanHalfSpaceComplex

/-- The strict interior of the intrinsic Euclidean half-space model. -/
abbrev HalfSpaceInterior :=
  {x : EuclideanHalfSpace 2 // x.1 ∈ interior (range (𝓡∂ 2))}

/-- Cartesian coordinates with positive normal coordinate are homeomorphic to
the strict interior of `EuclideanHalfSpace 2`. -/
def prodPosEquivHalfSpaceInterior :
    (ℝ × Ioi (0 : ℝ)) ≃ₜ HalfSpaceInterior where
  toFun x := ⟨⟨ambientToComplex.symm ((x.1 : ℂ) + (x.2.1 : ℂ) * I), by
      rw [← ambientToComplex_im]
      simp only [LinearIsometryEquiv.apply_symm_apply, add_im, ofReal_im,
        zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]
      simpa using (Set.mem_Ioi.mp x.2.2).le⟩, by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < (ambientToComplex.symm ((x.1 : ℂ) + (x.2.1 : ℂ) * I)) 0
    rw [← ambientToComplex_im]
    simpa only [LinearIsometryEquiv.apply_symm_apply, add_im, ofReal_im,
      zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, sub_zero,
      add_zero] using (Set.mem_Ioi.mp x.2.2)⟩
  invFun x := ((ambientToComplex x.1.1).re,
    ⟨(ambientToComplex x.1.1).im,
      (mem_modelInterior_iff_im_pos x.1.1).1 x.2⟩)
  left_inv x := by
    ext <;> simp
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply ambientToComplex.injective
    apply Complex.ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The explicit homeomorphism `ℂ ≃ interior(EuclideanHalfSpace 2)`. -/
def complexEquivHalfSpaceInterior : ℂ ≃ₜ HalfSpaceInterior :=
  Complex.equivRealProdCLM.toHomeomorph |>.trans
    ((Homeomorph.refl ℝ).prodCongr Real.expOrderIso.toHomeomorph) |>.trans
      prodPosEquivHalfSpaceInterior

/-- The underlying embedding into the intrinsic half-space. -/
def complexToHalfSpace (z : ℂ) : EuclideanHalfSpace 2 :=
  (complexEquivHalfSpaceInterior z).1

/-- Ambient-coordinate formula for the interior embedding. -/
theorem complexToHalfSpace_apply (z : ℂ) :
    complexToHalfSpace z =
      (𝓡∂ 2).symm
        (ambientToComplex.symm ((z.re : ℂ) + (Real.exp z.im : ℂ) * I)) := by
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le]
  apply Subtype.ext
  rfl

/-- The explicit embedding is smooth as a map from the boundaryless complex
model to the two-dimensional half-space model. -/
theorem contMDiff_complexToHalfSpace :
    ContMDiff (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ⊤ complexToHalfSpace := by
  let F : ℂ → EuclideanSpace ℝ (Fin 2) := fun z ↦
    ambientToComplex.symm
      (Complex.ofRealCLM (Complex.reCLM z) +
        Complex.ofRealCLM (Real.exp (Complex.imCLM z)) * I)
  have hFdiff : ContDiff ℝ ⊤ F := by
    exact ambientToComplex.symm.toContinuousLinearEquiv.contDiff.comp
      ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add
        ((Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp Complex.imCLM.contDiff)).mul contDiff_const))
  have hFrange : ∀ z, F z ∈ range (𝓡∂ 2) := by
    intro z
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ F z 0
    rw [← ambientToComplex_im]
    simp only [F, LinearIsometryEquiv.apply_symm_apply,
      Complex.add_im, Complex.ofRealCLM_apply, Complex.ofReal_im, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero]
    exact (Real.exp_pos _).le
  have hcomp := (𝓡∂ 2).contMDiffOn_symm.comp_contMDiff
    hFdiff.contMDiff hFrange
  rw [show complexToHalfSpace = (𝓡∂ 2).symm ∘ F by
    funext z
    simpa [F] using complexToHalfSpace_apply z]
  exact hcomp

theorem isOpen_halfSpaceInterior :
    IsOpen {x : EuclideanHalfSpace 2 | x.1 ∈ interior (range (𝓡∂ 2))} :=
  isOpen_interior.preimage continuous_subtype_val

theorem isOpenEmbedding_complexToHalfSpace :
    IsOpenEmbedding complexToHalfSpace := by
  exact isOpen_halfSpaceInterior.isOpenEmbedding_subtypeVal.comp
    complexEquivHalfSpaceInterior.isOpenEmbedding

theorem range_complexToHalfSpace :
    Set.range complexToHalfSpace =
      {x : EuclideanHalfSpace 2 | x.1 ∈ interior (range (𝓡∂ 2))} := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, rfl⟩
    exact (complexEquivHalfSpaceInterior z).2
  · intro x hx
    obtain ⟨z, hz⟩ := complexEquivHalfSpaceInterior.surjective ⟨x, hx⟩
    exact ⟨z, by simpa [complexToHalfSpace] using congrArg Subtype.val hz⟩

/-- An open partial homeomorphism whose source is all of `ℂ` and whose target
is exactly the strict interior of the half-space model. -/
def complexInteriorChart :
    OpenPartialHomeomorph ℂ (EuclideanHalfSpace 2) :=
  isOpenEmbedding_complexToHalfSpace.toOpenPartialHomeomorph complexToHalfSpace

@[simp] theorem complexInteriorChart_source :
    complexInteriorChart.source = Set.univ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

@[simp] theorem complexInteriorChart_target :
    complexInteriorChart.target =
      {x : EuclideanHalfSpace 2 | x.1 ∈ interior (range (𝓡∂ 2))} := by
  rw [complexInteriorChart,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    range_complexToHalfSpace]

/-- Ambient formula for the inverse of `complexToHalfSpace` on the strict
interior. Away from that interior this is merely a convenient total extension
of the coordinate expression. -/
def ambientHalfSpaceToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.ofRealCLM (Complex.reCLM (ambientToComplex x)) +
    Complex.ofRealCLM (Real.log (Complex.imCLM (ambientToComplex x))) * I

/-- The inverse-coordinate formula on the intrinsic half-space. -/
def halfSpaceToComplex (x : EuclideanHalfSpace 2) : ℂ :=
  ambientHalfSpaceToComplex x.1

theorem complexInteriorChart_symm_apply {x : EuclideanHalfSpace 2}
    (hx : x ∈ complexInteriorChart.target) :
    complexInteriorChart.symm x = halfSpaceToComplex x := by
  have hpos : 0 < (ambientToComplex x.1).im := by
    rw [complexInteriorChart_target,
      interior_range_modelWithCornersEuclideanHalfSpace] at hx
    change 0 < x.1 0 at hx
    simpa only [ambientToComplex_im] using hx
  have hreal : (halfSpaceToComplex x).re = (ambientToComplex x.1).re := by
    simp [halfSpaceToComplex, ambientHalfSpaceToComplex]
  have himag : (halfSpaceToComplex x).im =
      Real.log (ambientToComplex x.1).im := by
    simp [halfSpaceToComplex, ambientHalfSpaceToComplex]
  have hz : complexToHalfSpace (halfSpaceToComplex x) = x := by
    rw [complexToHalfSpace_apply]
    have hnonneg : 0 ≤
        (ambientToComplex.symm
          (((halfSpaceToComplex x).re : ℂ) +
            (Real.exp (halfSpaceToComplex x).im : ℂ) * I)) 0 := by
      rw [← ambientToComplex_im]
      simp only [LinearIsometryEquiv.apply_symm_apply, Complex.add_im,
        Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      exact (Real.exp_pos _).le
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonneg]
    apply Subtype.ext
    apply ambientToComplex.injective
    rw [LinearIsometryEquiv.apply_symm_apply, Complex.ext_iff]
    constructor
    · simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        zero_mul, sub_zero, add_zero] using hreal
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, add_zero]
      rw [himag, Real.exp_log hpos]
  apply isOpenEmbedding_complexToHalfSpace.injective
  calc
    complexToHalfSpace (complexInteriorChart.symm x) = x := by
      simpa [complexInteriorChart] using complexInteriorChart.right_inv hx
    _ = complexToHalfSpace (halfSpaceToComplex x) := hz.symm

/-- The inverse of the explicit interior chart is smooth on its target. -/
theorem contMDiffOn_complexInteriorChart_symm :
    ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ⊤
      complexInteriorChart.symm complexInteriorChart.target := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 < (ambientToComplex x).im}
  have hamb : ContDiff ℝ ⊤ (ambientToComplex :
      EuclideanSpace ℝ (Fin 2) → ℂ) :=
    ambientToComplex.toContinuousLinearEquiv.contDiff
  have hre : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.reCLM (ambientToComplex x)) :=
    Complex.reCLM.contDiff.comp hamb
  have him : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.imCLM (ambientToComplex x)) :=
    Complex.imCLM.contDiff.comp hamb
  have hlog : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (Complex.imCLM (ambientToComplex x))) U :=
    him.contDiffOn.log (by
      intro x hx
      exact ne_of_gt hx)
  have hambInv : ContDiffOn ℝ ⊤ ambientHalfSpaceToComplex U := by
    exact (Complex.ofRealCLM.contDiff.comp hre).contDiffOn.add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).mul contDiffOn_const)
  have hcomp : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ⊤
      (ambientHalfSpaceToComplex ∘ (𝓡∂ 2)) complexInteriorChart.target :=
    hambInv.contMDiffOn.comp
      (𝓡∂ 2).contMDiff.contMDiffOn (by
        intro x hx
        rw [complexInteriorChart_target,
          interior_range_modelWithCornersEuclideanHalfSpace] at hx
        change 0 < x.1 0 at hx
        change 0 < (ambientToComplex x.1).im
        simpa only [ambientToComplex_im] using hx)
  apply hcomp.congr
  intro x hx
  simpa [halfSpaceToComplex] using complexInteriorChart_symm_apply hx

end SteklovLean.ComplexHalfSpaceInteriorChart

section AxiomCheck

open SteklovLean.ComplexHalfSpaceInteriorChart

/-- info: 'SteklovLean.ComplexHalfSpaceInteriorChart.contMDiff_complexToHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_complexToHalfSpace

/-- info: 'SteklovLean.ComplexHalfSpaceInteriorChart.contMDiffOn_complexInteriorChart_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_complexInteriorChart_symm

/-- info: 'SteklovLean.ComplexHalfSpaceInteriorChart.complexInteriorChart_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms complexInteriorChart_target

end AxiomCheck
