module

public import SteklovLean.FraserSargentImmersionBoundaryGeometry
public import SteklovLean.HigherCodimensionImmersionSecondFundamentalFormSymmetry

@[expose] public section

/-! # Actual second derivatives entering the Fraser–Sargent second fundamental form -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.FraserSargentSecondFundamentalForm
open FraserSargentHalfCylinderCharts FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentManifoldDifferential FraserSargentLocalThickening
open HigherCodimensionImmersionSecondFundamentalFormSymmetry
open HigherCodimensionImmersionGaussFormula HigherCodimensionImmersionGaussTensoriality
open HigherCodimensionImmersionPointwiseSecondFundamentalForm HigherCodimensionImmersionNormalProjection

/-- The actual immersion chart representative reads the literal position
on the complete model half-space. -/
theorem immersionInChart_eq_reading (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T)
    (y : Model2) (hy : y ∈ Set.range (𝓡∂ 2)) :
    immersionInChart (exteriorC2Immersion k l s T hk hl hs) p y = reading k l s T y :=
  writtenInExtChartAt_position k l s T p y hy

/-- All within derivatives of the actual chart representative are the
ordinary derivatives of its proved smooth extension. -/
theorem fderivWithin_immersionInChart_eq (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T)
    (y : Model2) (hy : y ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (immersionInChart (exteriorC2Immersion k l s T hk hl hs) p)
      (Set.range (𝓡∂ 2)) y = fderiv ℝ (reading k l s T) y := by
  rw [fderivWithin_congr' (fun z hz ↦ immersionInChart_eq_reading k l s T hk hl hs p z hz) hy]
  exact fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn y hy)
    ((positionReading_contDiff k l s T).contDiffAt.differentiableAt (by simp))

/-- The derivative of the ambient pushforward of the canonical tangent
extension is the Hessian slice of the literal smooth reading. -/
theorem ambientPushforwardDifferential_eq_readingHessian (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) (v : Model2) :
    ambientPushforwardDifferential (exteriorC2Immersion k l s T hk hl hs)
      (tangentExtension p v) p =
      fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y v)
        (Set.range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) := by
  have h := ambientPushforwardDifferential_tangentExtension_eq_sndFDeriv
    (exteriorC2Immersion k l s T hk hl hs) p (show TangentSpace (𝓡∂ 2) p from v)
  exact h.trans (fderivWithin_congr' (fun y hy ↦
    congrArg (fun L : Model2 →L[ℝ] Ambient ↦ L v)
      (fderivWithin_immersionInChart_eq k l s T hk hl hs p y hy))
        (mem_range_self _))

/-- The actual pointwise second fundamental form is the normal projection
of the Hessian slice of the literal smooth position reading. -/
theorem pointwiseSecondFundamentalFormRaw_eq_readingHessian (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) (v w : Model2) :
    pointwiseSecondFundamentalFormRaw (exteriorC2Immersion k l s T hk hl hs) p v w =
      normalComponent (exteriorC2Immersion k l s T hk hl hs) p
        (fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y v)
          (Set.range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) w) := by
  unfold pointwiseSecondFundamentalFormRaw secondFundamentalForm
  rw [ambientPushforwardDifferential_eq_readingHessian]
  rfl

/-- Smooth ambient first time derivative on the original real cover. -/
theorem timeVector_contDiff (k l s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ timeCoordinates k l s p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> norm_num [timeCoordinates] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp h

/-- Smooth ambient first angular derivative on the original real cover. -/
theorem angleVector_contDiff (k l s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angleCoordinates k l s p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> norm_num [angleCoordinates] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp h

/-- The actual second time derivative in ambient Euclidean space. -/
theorem hasDerivAt_timeVector_second (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ timeVector k l s u θ)
      (WithLp.toLp 2 (secondTimeCoordinates k l s t θ)) t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_timeCoordinates_second k l s t θ)

/-- The angular second derivative is the negative time second derivative. -/
theorem hasDerivAt_angleVector_second (k l s t θ : ℝ) :
    HasDerivAt (fun u ↦ angleVector k l s t u)
      (-WithLp.toLp 2 (secondTimeCoordinates k l s t θ)) θ := by
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt θ (hasDerivAt_angleCoordinates_second k l s t θ)
  exact h

/-- The time diagonal of the actual ordinary Hessian on the real cover. -/
theorem fderiv_timeVector_time (k l s : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ timeVector k l s q.1 q.2) p (1,0) =
      WithLp.toLp 2 (secondTimeCoordinates k l s p.1 p.2) := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ timeVector k l s q.1 q.2) p :=
    (timeVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact h.deriv.symm.trans (hasDerivAt_timeVector_second k l s p.1 p.2).deriv

/-- The angle diagonal is the negative time diagonal on the real cover. -/
theorem fderiv_angleVector_angle (k l s : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ angleVector k l s q.1 q.2) p (0,1) =
      -WithLp.toLp 2 (secondTimeCoordinates k l s p.1 p.2) := by
  have hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ angleVector k l s q.1 q.2) p :=
    (angleVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact h.deriv.symm.trans (hasDerivAt_angleVector_second k l s p.1 p.2).deriv

/-- The literal smooth affine change from standard model coordinates to
real cover coordinates has the expected actual derivative. -/
theorem hasFDerivAt_shiftCoordinates (T : ℝ) (x : Model2) :
    HasFDerivAt (fun y : Model2 ↦ (T+y 0, y 1))
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) x :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.const_add T).prodMk
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt

/-- Differentiability of the time first derivative in the standard model. -/
theorem differentiableAt_timeReading (k l s T : ℝ) (x : Model2) :
    DifferentiableAt ℝ (fun y : Model2 ↦ timeVector k l s (T+y 0) (y 1)) x := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2)
      (T+x 0,x 1) := (timeVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2) ∘
      (fun y : Model2 ↦ (T+y 0,y 1))) x :=
    hf.comp x (hasFDerivAt_shiftCoordinates T x).differentiableAt
  exact h

/-- Differentiability of the angle first derivative in the standard model. -/
theorem differentiableAt_angleReading (k l s T : ℝ) (x : Model2) :
    DifferentiableAt ℝ (fun y : Model2 ↦ angleVector k l s (T+y 0) (y 1)) x := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2)
      (T+x 0,x 1) := (angleVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h : DifferentiableAt ℝ ((fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2) ∘
      (fun y : Model2 ↦ (T+y 0,y 1))) x :=
    hf.comp x (hasFDerivAt_shiftCoordinates T x).differentiableAt
  exact h

/-- Time Hessian diagonal in standard model coordinates. -/
theorem fderiv_timeReading_time (k l s T : ℝ) (x : Model2) :
    fderiv ℝ (fun y : Model2 ↦ timeVector k l s (T+y 0) (y 1)) x
      (EuclideanSpace.single 0 1) = WithLp.toLp 2 (secondTimeCoordinates k l s (T+x 0) (x 1)) := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2) (T+x 0,x 1) :=
    (timeVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_shiftCoordinates T x)
  have heq : fderiv ℝ (fun y : Model2 ↦ timeVector k l s (T+y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2) (T+x 0,x 1)).comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) := h.fderiv
  rw [heq]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ timeVector k l s p.1 p.2) (T+x 0,x 1) (1,0) = _
  exact fderiv_timeVector_time k l s (T+x 0,x 1)

/-- Angular Hessian diagonal in standard model coordinates. -/
theorem fderiv_angleReading_angle (k l s T : ℝ) (x : Model2) :
    fderiv ℝ (fun y : Model2 ↦ angleVector k l s (T+y 0) (y 1)) x
      (EuclideanSpace.single 1 1) = -WithLp.toLp 2 (secondTimeCoordinates k l s (T+x 0) (x 1)) := by
  have hf : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2) (T+x 0,x 1) :=
    (angleVector_contDiff k l s).contDiffAt.differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_shiftCoordinates T x)
  have heq : fderiv ℝ (fun y : Model2 ↦ angleVector k l s (T+y 0) (y 1)) x =
      (fderiv ℝ (fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2) (T+x 0,x 1)).comp
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).prod
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) := h.fderiv
  rw [heq]
  change fderiv ℝ (fun p : ℝ × ℝ ↦ angleVector k l s p.1 p.2) (T+x 0,x 1) (0,1) = _
  exact fderiv_angleVector_angle k l s (T+x 0,x 1)

/-- The genuine time diagonal of the within Hessian on the model half-space. -/
theorem readingHessian_time (k l : ℕ) (s T : ℝ) (x : Model2)
    (hx : x ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y
      (EuclideanSpace.single 0 1)) (Set.range (𝓡∂ 2)) x (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 (secondTimeCoordinates (k : ℝ) (l : ℝ) s (T+x 0) (x 1)) := by
  have hfirst : Set.EqOn
      (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y (EuclideanSpace.single 0 1))
      (fun y : Model2 ↦ timeVector (k : ℝ) (l : ℝ) s (T+y 0) (y 1))
      (Set.range (𝓡∂ 2)) := by
    intro y _
    change fderiv ℝ (fun z : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+z 0) (z 1)) y
      (EuclideanSpace.single 0 1) = _
    simpa using fderiv_positionReading_apply k l s T y
      (EuclideanSpace.single 0 1)
  rw [fderivWithin_congr' hfirst hx,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x hx)
      (differentiableAt_timeReading (k : ℝ) (l : ℝ) s T x)]
  exact fderiv_timeReading_time (k : ℝ) (l : ℝ) s T x

/-- The genuine angular diagonal is the negative time diagonal. -/
theorem readingHessian_angle (k l : ℕ) (s T : ℝ) (x : Model2)
    (hx : x ∈ Set.range (𝓡∂ 2)) :
    fderivWithin ℝ (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y
      (EuclideanSpace.single 1 1)) (Set.range (𝓡∂ 2)) x (EuclideanSpace.single 1 1) =
      -WithLp.toLp 2 (secondTimeCoordinates (k : ℝ) (l : ℝ) s (T+x 0) (x 1)) := by
  have hfirst : Set.EqOn
      (fun y : Model2 ↦ fderiv ℝ (reading k l s T) y (EuclideanSpace.single 1 1))
      (fun y : Model2 ↦ angleVector (k : ℝ) (l : ℝ) s (T+y 0) (y 1))
      (Set.range (𝓡∂ 2)) := by
    intro y _
    change fderiv ℝ (fun z : Model2 ↦ position (k : ℝ) (l : ℝ) s (T+z 0) (z 1)) y
      (EuclideanSpace.single 1 1) = _
    simpa using fderiv_positionReading_apply k l s T y
      (EuclideanSpace.single 1 1)
  rw [fderivWithin_congr' hfirst hx,
    fderivWithin_eq_fderiv ((𝓡∂ 2).uniqueDiffOn x hx)
      (differentiableAt_angleReading (k : ℝ) (l : ℝ) s T x)]
  exact fderiv_angleReading_angle (k : ℝ) (l : ℝ) s T x

/-- The time diagonal of the actual pointwise second fundamental form. -/
theorem pointwiseSecondFundamentalFormRaw_time (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) :
    pointwiseSecondFundamentalFormRaw (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      normalComponent (exteriorC2Immersion k l s T hk hl hs) p
        (WithLp.toLp 2 (secondTimeCoordinates (k : ℝ) (l : ℝ) s
          (T+extChartAt (𝓡∂ 2) p p 0) (extChartAt (𝓡∂ 2) p p 1))) := by
  rw [pointwiseSecondFundamentalFormRaw_eq_readingHessian]
  have hx : extChartAt (𝓡∂ 2) p p ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
  exact congrArg (normalComponent (exteriorC2Immersion k l s T hk hl hs) p)
    (readingHessian_time k l s T (extChartAt (𝓡∂ 2) p p) hx)

/-- The angular diagonal of the actual pointwise second fundamental form. -/
theorem pointwiseSecondFundamentalFormRaw_angle (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) :
    pointwiseSecondFundamentalFormRaw (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      normalComponent (exteriorC2Immersion k l s T hk hl hs) p
        (-WithLp.toLp 2 (secondTimeCoordinates (k : ℝ) (l : ℝ) s
          (T+extChartAt (𝓡∂ 2) p p 0) (extChartAt (𝓡∂ 2) p p 1))) := by
  rw [pointwiseSecondFundamentalFormRaw_eq_readingHessian]
  have hx : extChartAt (𝓡∂ 2) p p ∈ Set.range (𝓡∂ 2) :=
    ⟨chartAt (EuclideanHalfSpace 2) p p,rfl⟩
  exact congrArg (normalComponent (exteriorC2Immersion k l s T hk hl hs) p)
    (readingHessian_angle k l s T (extChartAt (𝓡∂ 2) p p) hx)

/-- The two diagonal entries of the actual pointwise second fundamental
form cancel, including at boundary points. -/
theorem pointwiseSecondFundamentalFormRaw_diagonal_sum_eq_zero (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) :
    pointwiseSecondFundamentalFormRaw (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    pointwiseSecondFundamentalFormRaw (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 0 := by
  rw [pointwiseSecondFundamentalFormRaw_time, pointwiseSecondFundamentalFormRaw_angle,
    map_neg, add_neg_cancel]

/-- Diagonal cancellation in the actual bundled normal-valued second
fundamental form, rather than only its field-based computational reading. -/
theorem pointwiseSecondFundamentalForm_diagonal_sum_eq_zero (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (p : HalfCylinder T) :
    pointwiseSecondFundamentalForm (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    pointwiseSecondFundamentalForm (exteriorC2Immersion k l s T hk hl hs) p
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_zero]
  exact pointwiseSecondFundamentalFormRaw_diagonal_sum_eq_zero k l s T hk hl hs p

end SteklovLean.FraserSargentSecondFundamentalForm

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.immersionInChart_eq_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.immersionInChart_eq_reading

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.fderivWithin_immersionInChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.fderivWithin_immersionInChart_eq

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.ambientPushforwardDifferential_eq_readingHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.ambientPushforwardDifferential_eq_readingHessian

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_eq_readingHessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_eq_readingHessian

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.timeVector_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.timeVector_contDiff

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.angleVector_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.angleVector_contDiff

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.hasDerivAt_timeVector_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.hasDerivAt_timeVector_second

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.hasDerivAt_angleVector_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.hasDerivAt_angleVector_second

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.fderiv_timeVector_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.fderiv_timeVector_time

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.fderiv_angleVector_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.fderiv_angleVector_angle

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.hasFDerivAt_shiftCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.hasFDerivAt_shiftCoordinates

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.differentiableAt_timeReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.differentiableAt_timeReading

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.differentiableAt_angleReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.differentiableAt_angleReading

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.fderiv_timeReading_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.fderiv_timeReading_time

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.fderiv_angleReading_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.fderiv_angleReading_angle

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.readingHessian_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.readingHessian_time

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.readingHessian_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.readingHessian_angle

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_time

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_angle

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_diagonal_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalFormRaw_diagonal_sum_eq_zero

/-- info: 'SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalForm_diagonal_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalForm_diagonal_sum_eq_zero
