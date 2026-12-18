module

public import SteklovLean.PlanarFluxPrimitive
public import SteklovLean.PlanarLocalInverse
public import SteklovLean.ConjugateMetricMatrix

@[expose] public section

/-! Construct a genuine local C2 normalized conformal chart from a
noncritical divergence-harmonic scalar for an arbitrary positive determinant-one
coefficient field. Existence of such a scalar is NOT assumed proved. -/
noncomputable section
set_option autoImplicit false
open Set Module
open scoped ContDiff Topology BigOperators Matrix
namespace SteklovLean.DivergenceHarmonicConformalChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (b : Basis (Fin 2) ℝ E)

/-- Literal coefficient times actual scalar differential. -/
def flux (A : E → Matrix (Fin 2) (Fin 2) ℝ) (u : E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  ∑ j, A x i j * fderiv ℝ u x (b j)

/-- The actual derivative of the pair (u,v), in the original source basis. -/
def pairMatrix (u v : E → ℝ) (x : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fderiv ℝ u x (b 0),fderiv ℝ u x (b 1);
    fderiv ℝ v x (b 0),fderiv ℝ v x (b 1)]

/-- The constructed conjugate jet gives exactly the original rotated flux row. -/
theorem pairMatrix_eq (A : E → Matrix (Fin 2) (Fin 2) ℝ) (u v : E → ℝ) {x : E}
    (hv : HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (flux b A u) x) x) :
    pairMatrix b u v x = ConjugateMetricMatrix.conjugateRows (A x)
      (fun j ↦ fderiv ℝ u x (b j)) := by
  unfold pairMatrix
  rw [show fderiv ℝ v x = PlanarFluxPrimitive.rotatedForm b (flux b A u) x from hv.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairMatrix,ConjugateMetricMatrix.conjugateRows,PlanarFluxPrimitive.rotatedForm_apply,
      flux,Fin.sum_univ_two]

/-- This is the determinant of the actual coordinate derivative pair. -/
theorem det_pairMatrix (u v : E → ℝ) (x : E) :
    (pairMatrix b u v x).det = PlanarLocalInverse.jacobian b u v x := by
  simp [pairMatrix,PlanarLocalInverse.jacobian,Matrix.det_fin_two]

/-- The displayed matrix is the derivative of the ACTUAL selected chart,
not a separately prescribed jet. -/
theorem pairMatrix_fderiv {u v : E → ℝ} {e : E → ℝ × ℝ} {x : E}
    (he : ∀ y, e y = (u y,v y)) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (j : Fin 2) :
    fderiv ℝ e x (b j) = (pairMatrix b u v x 0 j,pairMatrix b u v x 1 j) := by
  rw [show e = (fun y ↦ (u y,v y)) from funext he,hu.fderiv_prodMk hv]
  fin_cases j <;> rfl

/-- General local construction. No immersion, minimality, cap model,
conformal chart or inverse is an input. The harmonic scalar and elliptic
coefficient hypotheses remain explicit. -/
theorem exists_chart {A : E → Matrix (Fin 2) (Fin 2) ℝ} {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hu : ContDiffOn ℝ 2 u U)
    (hs : ∀ x ∈ U, A x 1 0 = A x 0 1)
    (hd : ∀ x ∈ U, (A x).det = 1)
    (hpos : ∀ x ∈ U, ∀ d : Fin 2 → ℝ, d ≠ 0 →
      0 < ∑ i, ∑ j, d i * A x i j * d j)
    (hdiv : ∀ x ∈ U, (∑ i, fderiv ℝ (flux b A u i) x (b i)) = 0)
    {z : E} (hz : z ∈ U) (hdu : (fun j ↦ fderiv ℝ u z (b j)) ≠ 0) :
    ∃ (v : E → ℝ) (e : OpenPartialHomeomorph E (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = (u x,v x)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ∀ x ∈ e.source,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (flux b A u) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (pairMatrix b u v x 0 j,pairMatrix b u v x 1 j)) ∧
        0 < (pairMatrix b u v x).det ∧
        (pairMatrix b u v x).det⁻¹ •
          (pairMatrix b u v x * A x * (pairMatrix b u v x).transpose) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hflux (i : Fin 2) : ContDiffOn ℝ 1 (flux b A u i) U := by
    have hD := hu.fderiv_of_isOpen hU (m := 1) (by norm_num)
    apply ContDiffOn.sum
    intro j _
    exact (hA i j).mul (hD.clm_apply contDiffOn_const)
  obtain ⟨v,hv,hdv⟩ := PlanarFluxPrimitive.exists_contDiffOn_primitive b hU hconv hflux hdiv
  have hj : 0 < PlanarLocalInverse.jacobian b u v z := by
    rw [← det_pairMatrix b u v z,pairMatrix_eq b A u v (hdv z hz),
      ConjugateMetricMatrix.det_conjugateRows]
    exact hpos z hz _ hdu
  obtain ⟨e,hze,hsub,he,hce,hci,hje⟩ :=
    PlanarLocalInverse.exists_local_inverse b hU hu hv hz hj
  refine ⟨v,e,hze,hsub,he,hce,hci,?_⟩
  intro x hx
  have hjx : 0 < (pairMatrix b u v x).det := by
    rw [det_pairMatrix]
    exact hje x hx
  refine ⟨hdv x (hsub hx),?_,hjx,?_⟩
  · exact pairMatrix_fderiv b he ((hu.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by norm_num))
      (hdv x (hsub hx)).differentiableAt
  · have ht := ConjugateMetricMatrix.transformed_matrix (A x)
      (fun j ↦ fderiv ℝ u x (b j)) (hs x (hsub hx)) (hd x (hsub hx))
    rw [← pairMatrix_eq b A u v (hdv x (hsub hx))] at ht
    rw [ht,smul_smul,inv_mul_cancel₀ hjx.ne',one_smul]

/-- The SAME constructed chart and inverse are smooth when the original scalar
and coefficient field are smooth; all original derivative identities are retained. -/
theorem exists_smooth_chart {A : E → Matrix (Fin 2) (Fin 2) ℝ} {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ A x i j) U)
    (hu : ContDiffOn ℝ ∞ u U)
    (hs : ∀ x ∈ U, A x 1 0 = A x 0 1)
    (hd : ∀ x ∈ U, (A x).det = 1)
    (hpos : ∀ x ∈ U, ∀ d : Fin 2 → ℝ, d ≠ 0 →
      0 < ∑ i, ∑ j, d i * A x i j * d j)
    (hdiv : ∀ x ∈ U, (∑ i, fderiv ℝ (flux b A u i) x (b i)) = 0)
    {z : E} (hz : z ∈ U) (hdu : (fun j ↦ fderiv ℝ u z (b j)) ≠ 0) :
    ∃ (v : E → ℝ) (e : OpenPartialHomeomorph E (ℝ × ℝ)),
      z ∈ e.source ∧ e.source ⊆ U ∧ (∀ x, e x = (u x,v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source,
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (flux b A u) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (pairMatrix b u v x 0 j,pairMatrix b u v x 1 j)) ∧
        0 < (pairMatrix b u v x).det ∧
        (pairMatrix b u v x).det⁻¹ •
          (pairMatrix b u v x * A x * (pairMatrix b u v x).transpose) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨v,e,hze,hsub,he,hce,hci,hread⟩ := exists_chart b hU hconv
    (fun i j ↦ (hA i j).of_le (by simp)) (hu.of_le (by simp)) hs hd hpos hdiv hz hdu
  have hflux (i : Fin 2) : ContDiffOn ℝ ∞ (flux b A u i) U := by
    have hD := hu.fderiv_of_isOpen hU (m := ∞) (by simp)
    apply ContDiffOn.sum
    intro j _
    exact (hA i j).mul (hD.clm_apply contDiffOn_const)
  have hvtop : ContDiffOn ℝ ∞ v e.source := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen e.open_source]
    refine ⟨fun x hx ↦ (hread x hx).1.differentiableAt.differentiableWithinAt,?_⟩
    have hω : ContDiffOn ℝ ∞ (PlanarFluxPrimitive.rotatedForm b (flux b A u)) e.source :=
      (((hflux 1).mono hsub).neg.smul contDiffOn_const).add
        (((hflux 0).mono hsub).smul contDiffOn_const)
    exact hω.congr (fun x hx ↦ (hread x hx).1.fderiv)
  have hutop := hu.mono hsub
  have hefun : (e : E → ℝ × ℝ) = fun x ↦ (u x,v x) := funext he
  have hetop : ContDiffOn ℝ ∞ e e.source := by
    rw [hefun]
    exact hutop.prodMk hvtop
  refine ⟨v,e,hze,hsub,he,hetop,?_,hread⟩
  intro y hy
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hux := (hutop.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hvx := (hvtop.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hj : 0 < PlanarLocalInverse.jacobian b u v x := by
    rw [← det_pairMatrix]
    exact (hread x hx).2.2.1
  have hder : HasFDerivAt e (PlanarLocalInverse.pairEquiv b
      (fderiv ℝ u x) (fderiv ℝ v x) hj.ne' : E →L[ℝ] ℝ × ℝ) x := by
    rw [hefun]
    exact hux.hasFDerivAt.prodMk hvx.hasFDerivAt
  exact (e.contDiffAt_symm hy hder (hetop.contDiffAt (e.open_source.mem_nhds hx))).contDiffWithinAt

end SteklovLean.DivergenceHarmonicConformalChart
/-- info: 'SteklovLean.DivergenceHarmonicConformalChart.pairMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DivergenceHarmonicConformalChart.pairMatrix_eq
/-- info: 'SteklovLean.DivergenceHarmonicConformalChart.det_pairMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DivergenceHarmonicConformalChart.det_pairMatrix
/-- info: 'SteklovLean.DivergenceHarmonicConformalChart.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DivergenceHarmonicConformalChart.exists_chart

/-- info: 'SteklovLean.DivergenceHarmonicConformalChart.pairMatrix_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DivergenceHarmonicConformalChart.pairMatrix_fderiv

/-- info: 'SteklovLean.DivergenceHarmonicConformalChart.exists_smooth_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DivergenceHarmonicConformalChart.exists_smooth_chart
