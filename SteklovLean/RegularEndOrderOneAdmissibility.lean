module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndPoleNormalForm
public import SteklovLean.ConformalVariableOrderPunctureAdmissibility
public import SteklovLean.RegularEndCoordinateGrowth
public import SteklovLean.RegularEndArticleCarrier
public import SteklovLean.AmbientAffineCoordinates

@[expose] public section

/-! # Order-one admissibility of the three coordinates of a regular end

The conformal-end theorem already constructs a genuine puncture coordinate on
the original minimal graph end.  This file packages the two horizontal frame
coordinates and the graph height in the article's literal order-one
bounded-remainder space.  In particular, the assertion that `N = 1` is enough
for a regular end is a conclusion of the original graph hypotheses and
minimality, rather than an extra asymptotic assumption.
-/

noncomputable section

open Set Metric Manifold
open scoped ContDiff Manifold Matrix

namespace SteklovLean.RegularEndOrderOneAdmissibility

open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndClosedTail RegularEndPhysicalChart RegularEndConformalEmbedding
open RegularEndConjugateAsymptotics PuncturedInverseRemainder
open ExteriorPunctureChart
open RegularEndGraph RegularEndCoordinateGrowth
open RegularEndArticleCarrier
open RegularEndCartesianRestriction
open AmbientAffineCoordinates
open RegularEndHorizontalPeriod HorizontalConjugateMetric
open HigherOrderPuncturePrincipalParts
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The first horizontal coordinate in the independently chosen Euclidean
frame, read in a puncture coordinate. -/
def horizontalReal (D : ExteriorRegularGraphEnd F)
    (p : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℝ :=
  (baseComplex (frameBase D (p.symm z))).re

/-- The second horizontal coordinate in the independently chosen Euclidean
frame, read in a puncture coordinate. -/
def horizontalImag (D : ExteriorRegularGraphEnd F)
    (p : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℝ :=
  (baseComplex (frameBase D (p.symm z))).im

/-- The graph-height coordinate in the same Euclidean frame. -/
def vertical (D : ExteriorRegularGraphEnd F)
    (p : OpenPartialHomeomorph M ℂ) (z : ℂ) : ℝ :=
  D.f (frameBase D (p.symm z))

/-- Principal coefficients of the first horizontal coordinate. -/
def realCoefficients : Fin 3 → ℝ := ![0, 1, 0]

/-- Principal coefficients of the second horizontal coordinate. -/
def imagCoefficients : Fin 3 → ℝ := ![0, 0, 1]

/-- Principal coefficients of the graph height. -/
def verticalCoefficients (a : ℝ) : Fin 3 → ℝ := ![a, 0, 0]

@[simp] theorem principalPart_realCoefficients :
    principalPart 1 realCoefficients = fun z : ℂ ↦ (z⁻¹).re := by
  rw [principalPart_one_eq]
  funext z
  simp [realCoefficients, PuncturePrincipalParts.principalPart,
    PuncturePrincipalParts.logarithmic, PuncturePrincipalParts.realPole,
    PuncturePrincipalParts.imaginaryPole]

@[simp] theorem principalPart_imagCoefficients :
    principalPart 1 imagCoefficients = fun z : ℂ ↦ (z⁻¹).im := by
  rw [principalPart_one_eq]
  funext z
  simp [imagCoefficients, PuncturePrincipalParts.principalPart,
    PuncturePrincipalParts.logarithmic, PuncturePrincipalParts.realPole,
    PuncturePrincipalParts.imaginaryPole]

@[simp] theorem principalPart_verticalCoefficients (a : ℝ) :
    principalPart 1 (verticalCoefficients a) =
      fun z : ℂ ↦ a * (-Real.log ‖z‖) := by
  rw [principalPart_one_eq]
  funext z
  simp [verticalCoefficients, PuncturePrincipalParts.principalPart,
    PuncturePrincipalParts.logarithmic, PuncturePrincipalParts.realPole,
    PuncturePrincipalParts.imaginaryPole]

/-- The three coordinate readings belong to the same literal one-end,
order-one admissible space. -/
def FrameCoordinatesAdmissible (D : ExteriorRegularGraphEnd F)
    (p : OpenPartialHomeomorph M ℂ) (R : ℝ) : Prop :=
  HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      (fun _ z ↦ horizontalReal D p z) (fun _ ↦ realCoefficients) ∧
    HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      (fun _ z ↦ horizontalImag D p z) (fun _ ↦ imagCoefficients) ∧
    HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      (fun _ z ↦ vertical D p z) (fun _ ↦ verticalCoefficients D.a)

/-- Reading of an arbitrary linear coordinate of the original, unrotated
ambient immersion in a puncture chart. -/
def ambientLinearReading (p : OpenPartialHomeomorph M ℂ)
    (L : Ambient3 →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  L (F.toFun (p.symm z))

/-- Every original ambient linear coordinate has an order-one principal
part in the same chart.  The coefficients may depend on the coordinate and
on the independently chosen affine frame of the end. -/
def AmbientLinearCoordinatesAdmissible
    (p : OpenPartialHomeomorph M ℂ) (R : ℝ) : Prop :=
  ∀ L : Ambient3 →L[ℝ] ℝ, ∃ c : Fin 3 → ℝ,
    HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      (fun _ z ↦ ambientLinearReading (F := F) p L z) (fun _ ↦ c)

/-- On the actual end, the chosen affine frame reads the original immersion
as the graph over `frameBase`. -/
theorem framed_position_on_end (D : ExteriorRegularGraphEnd F) {q : M}
    (hq : q ∈ D.endSet) :
    D.frame (F.toFun q) =
      graphAmbientToAmbient3 (graphMap D.f (frameBase D q)) := by
  let x := D.chart.symm ⟨q, hq⟩
  have hx : (D.chart x : M) = q := by simp [x]
  have himm := D.immersion_chart x
  rw [hx] at himm
  have hbase : frameBase D q = (x : WithLp 2 (ℝ × ℝ)) := by
    rw [← hx, frameBase_chart]
  simpa only [RegularEndSmoothParametrization.positiveExteriorGraphAmbient3, hbase] using himm

private theorem baseComplex_re_eq_fst (x : WithLp 2 (ℝ × ℝ)) :
    (baseComplex x).re = x.fst := by
  rw [baseComplex_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero]
  change polarCoordinateOrthonormalBasis.toBasis.repr x 0 = x.fst
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    polarCoordinateOrthonormalBasis_zero]
  simp [WithLp.prod_inner_apply]

private theorem baseComplex_im_eq_snd (x : WithLp 2 (ℝ × ℝ)) :
    (baseComplex x).im = x.snd := by
  rw [baseComplex_apply]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_add, add_zero]
  change polarCoordinateOrthonormalBasis.toBasis.repr x 1 = x.snd
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    polarCoordinateOrthonormalBasis_one]
  simp [WithLp.prod_inner_apply]

private theorem frame_coordinate_zero_on_end (D : ExteriorRegularGraphEnd F)
    {q : M} (hq : q ∈ D.endSet) :
    (D.frame (F.toFun q)) 0 = (baseComplex (frameBase D q)).re := by
  rw [framed_position_on_end D hq]
  rw [baseComplex_re_eq_fst]
  simp [graphMap, graphAmbientToAmbient3]

private theorem frame_coordinate_one_on_end (D : ExteriorRegularGraphEnd F)
    {q : M} (hq : q ∈ D.endSet) :
    (D.frame (F.toFun q)) 1 = (baseComplex (frameBase D q)).im := by
  rw [framed_position_on_end D hq]
  rw [baseComplex_im_eq_snd]
  simp [graphMap, graphAmbientToAmbient3]

private theorem frame_coordinate_two_on_end (D : ExteriorRegularGraphEnd F)
    {q : M} (hq : q ∈ D.endSet) :
    (D.frame (F.toFun q)) 2 = D.f (frameBase D q) := by
  rw [framed_position_on_end D hq]
  simp [graphMap, graphAmbientToAmbient3]

private theorem hasCoefficients_const (R w : ℝ) :
    HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      (fun _ _ ↦ w) (0 : Unit → Fin 3 → ℝ) := by
  intro l
  refine ⟨|w|, ?_⟩
  intro z hz
  simp [principalPart]

/-- Affine changes of the ambient Euclidean frame preserve order-one
admissibility.  Thus the framed graph calculation implies the corresponding
statement for every linear coordinate of the original immersion. -/
theorem ambientLinearCoordinatesAdmissible_of_frame
    (D : ExteriorRegularGraphEnd F) (p : OpenPartialHomeomorph M ℂ) (R : ℝ)
    (htarget : p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R})
    (hsource : p.source ⊆ D.endSet)
    (hframe : FrameCoordinatesAdmissible D p R) :
    AmbientLinearCoordinatesAdmissible (F := F) p R := by
  intro L
  obtain ⟨α, β, γ, w, hL⟩ := exists_frame_coordinates D.frame L
  let cr : Unit → Fin 3 → ℝ := fun _ ↦ realCoefficients
  let ci : Unit → Fin 3 → ℝ := fun _ ↦ imagCoefficients
  let cv : Unit → Fin 3 → ℝ := fun _ ↦ verticalCoefficients D.a
  let c : Unit → Fin 3 → ℝ := α • cr + β • ci + γ • cv
  have hr := HasCoefficients.smul (order := fun _ : Unit ↦ 1)
    (R := fun _ : Unit ↦ R) α hframe.1
  have hi := HasCoefficients.smul (order := fun _ : Unit ↦ 1)
    (R := fun _ : Unit ↦ R) β hframe.2.1
  have hv := HasCoefficients.smul (order := fun _ : Unit ↦ 1)
    (R := fun _ : Unit ↦ R) γ hframe.2.2
  have hc : HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ R)
      ((α • (fun _ z ↦ horizontalReal D p z)) +
        (β • (fun _ z ↦ horizontalImag D p z)) +
        (γ • (fun _ z ↦ vertical D p z))) c :=
    HasCoefficients.add (order := fun _ : Unit ↦ 1) (R := fun _ : Unit ↦ R)
      (HasCoefficients.add (order := fun _ : Unit ↦ 1) (R := fun _ : Unit ↦ R) hr hi) hv
  have hw := hasCoefficients_const R w
  have hcw := HasCoefficients.add (order := fun _ : Unit ↦ 1)
    (R := fun _ : Unit ↦ R) hc hw
  refine ⟨c (), ?_⟩
  intro l
  obtain ⟨B, hB⟩ := hcw l
  refine ⟨B, ?_⟩
  intro z hz
  have hzTarget : z ∈ p.target := by
    rw [htarget]
    exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
  have hqEnd : p.symm z ∈ D.endSet := hsource (p.map_target hzTarget)
  change |L (F.toFun (p.symm z)) - principalPart 1 (c ()) z| ≤ B
  rw [hL (F.toFun (p.symm z)), frame_coordinate_zero_on_end D hqEnd,
    frame_coordinate_one_on_end D hqEnd, frame_coordinate_two_on_end D hqEnd]
  simpa [c, cr, ci, cv, ambientLinearReading, horizontalReal,
    horizontalImag, vertical] using hB z hz

/-- Every regular minimal graph end admits one genuine physical puncture
chart in which all three independently framed ambient coordinates have an
order-one principal part with bounded remainder. -/
theorem exists_orderOne_admissible_frame_coordinates
    (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ p : OpenPartialHomeomorph M ℂ, ∃ R : ℝ,
      0 < R ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R} ∧
      p.source ⊆ D.endSet ∧
      FrameCoordinatesAdmissible D p R := by
  obtain ⟨u, e, c, p, ψ, h₁, h₂,
    heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu, hm, hH,
    hphysical, hR, hone, hp, hpi, hps, hpt, hphysicalTail, hpc, hpic,
    hψ0, hψa, h₁a, h₂a, hrema, hremh, hremder, hmetric, hnormal⟩ :=
      RegularEndPoleNormalForm.exists_original_pole_normal_form D hE hminimal
  refine ⟨p, (targetRadius D)⁻¹, hR, hpt, ?_⟩
  have hsource : p.source ⊆ D.endSet := by
    intro q hq
    rw [hps, hcs] at hq
    exact hq.1
  refine ⟨hsource, ?_⟩
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro l
    refine ⟨2 * valueConstant D * (targetRadius D)⁻¹, ?_⟩
    intro z hz
    have hzTarget : z ∈ p.target := by
      rw [hpt]
      exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
    have hform := hnormal z hzTarget
    have hbase : baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
      rw [hform.2.1, hform.2.2.2.2.1]
      ring
    rw [show principalPart 1 ((fun _ : Unit ↦ realCoefficients) l) z = (z⁻¹).re by simp]
    change |(baseComplex (frameBase D (p.symm z))).re - (z⁻¹).re| ≤ _
    rw [hbase]
    have hre : |(remainder e z).re| ≤ ‖remainder e z‖ := Complex.abs_re_le_norm _
    have hzle : ‖z‖ ≤ (targetRadius D)⁻¹ :=
      le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.1)
    simpa only [Complex.add_re, add_sub_cancel_left] using
      hre.trans (hform.2.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_left hzle
          (mul_nonneg (by norm_num) (valueConstant_nonneg D))))
  · intro l
    refine ⟨2 * valueConstant D * (targetRadius D)⁻¹, ?_⟩
    intro z hz
    have hzTarget : z ∈ p.target := by
      rw [hpt]
      exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
    have hform := hnormal z hzTarget
    have hbase : baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
      rw [hform.2.1, hform.2.2.2.2.1]
      ring
    rw [show principalPart 1 ((fun _ : Unit ↦ imagCoefficients) l) z = (z⁻¹).im by simp]
    change |(baseComplex (frameBase D (p.symm z))).im - (z⁻¹).im| ≤ _
    rw [hbase]
    have him : |(remainder e z).im| ≤ ‖remainder e z‖ := Complex.abs_im_le_norm _
    have hzle : ‖z‖ ≤ (targetRadius D)⁻¹ :=
      le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz.1)
    simpa only [Complex.add_im, add_sub_cancel_left] using
      him.trans (hform.2.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_left hzle
          (mul_nonneg (by norm_num) (valueConstant_nonneg D))))
  · intro l
    refine ⟨|D.a| * (2 * valueConstant D) + |D.b| + |D.C.1| + |D.C.2| + D.A₀, ?_⟩
    intro z hz
    have hzTarget : z ∈ p.target := by
      rw [hpt]
      exact ⟨hz.2, by simpa only [mem_ball, dist_zero_right] using hz.1⟩
    let q : M := p.symm z
    let x : WithLp 2 (ℝ × ℝ) := frameBase D q
    have hqSource : q ∈ c.source := by
      rw [← hps]
      exact p.map_target hzTarget
    have hxSource : x ∈ e.source := by
      rw [hcs] at hqSource
      exact hqSource.2
    have hxFar : D.R < ‖x‖ ∧ 1 < ‖x‖ := hs hxSource
    have hxPos : 0 < ‖x‖ := zero_lt_one.trans hxFar.2
    have hyTarget : baseComplex.symm z⁻¹ ∈ c.target := by
      rw [hct, het]
      change targetRadius D < ‖baseComplex.symm z⁻¹‖
      rw [baseComplex.symm.norm_map, norm_inv]
      exact (lt_inv_comm₀ (norm_pos_iff.mpr hz.2) (inv_pos.mp hR)).mp
        (by simpa only [mem_ball, dist_zero_right] using hz.1)
    have heqPoint : e x = baseComplex.symm z⁻¹ := by
      have hcpoint : c q = e x := by
        rw [hceq]
        rfl
      rw [← hcpoint]
      dsimp only [q]
      rw [hpi]
      exact c.right_inv hyTarget
    have hsourceRadius : sourceRadius D < ‖x‖ := by
      rw [hes] at hxSource
      exact hxSource.1
    have htwo : 2 ≤ derivativeRadius D := by
      have hh := le_max_right (max (2 * D.R) 1)
        (2 * HorizontalConjugateError.errorConstant D + 2)
      change 2 ≤ max (max (2 * D.R) 1)
        (2 * HorizontalConjugateError.errorConstant D + 2)
      linarith [HorizontalConjugateError.errorConstant_nonneg D]
    have hfar : 2 * valueConstant D ≤ ‖x‖ ^ 2 := by
      dsimp only [sourceRadius] at hsourceRadius
      have : 2 + 2 * valueConstant D < ‖x‖ := by linarith
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hlog0 := NearIdentityRadius.log_radius_error hxPos hfar (hm x hxSource).1
    have hlog : |Real.log ‖x‖ + Real.log ‖z‖| ≤ 2 * valueConstant D := by
      have hbound : 2 * valueConstant D / ‖x‖ ^ 2 ≤ 2 * valueConstant D := by
        apply div_le_self
        · exact mul_nonneg (by norm_num) (valueConstant_nonneg D)
        · nlinarith
      have hrewrite : Real.log ‖e x‖ = -Real.log ‖z‖ := by
        rw [heqPoint, baseComplex.symm.norm_map, norm_inv, Real.log_inv]
      rw [hrewrite] at hlog0
      have habs : |-Real.log ‖z‖ - Real.log ‖x‖| =
          |Real.log ‖x‖ + Real.log ‖z‖| := by
        rw [show -Real.log ‖z‖ - Real.log ‖x‖ =
          -(Real.log ‖x‖ + Real.log ‖z‖) by ring, abs_neg]
      rw [habs] at hlog0
      exact hlog0.trans hbound
    let dip : ℝ :=
      (D.C.1 * (WithLp.ofLp x).1 + D.C.2 * (WithLp.ofLp x).2) / ‖x‖ ^ 2
    let res : ℝ := cartesianRegularResidual D.f D.a D.b D.C x
    have hres : |res| ≤ D.A₀ := by
      have hraw := D.residual_value ⟨x, hxFar.1⟩
      have hraw' : |res| ≤ D.A₀ / ‖x‖ ^ 2 := by
        simpa only [res] using hraw
      exact hraw'.trans (by
        apply div_le_self D.hA₀
        nlinarith)
    have hdip : |dip| ≤ |D.C.1| + |D.C.2| := by
      have hnum := abs_cartesianDipoleNumerator_le_norm_mul D.C x
      have hnorm : 0 ≤ |D.C.1| + |D.C.2| := by positivity
      dsimp only [dip]
      rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
      calc
        |D.C.1 * (WithLp.ofLp x).1 + D.C.2 * (WithLp.ofLp x).2| / ‖x‖ ^ 2 ≤
            ((|D.C.1| + |D.C.2|) * ‖x‖) / ‖x‖ ^ 2 := by
              exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (|D.C.1| + |D.C.2|) / ‖x‖ := by field_simp
        _ ≤ |D.C.1| + |D.C.2| := div_le_self hnorm hxFar.2.le
    rw [show principalPart 1 ((fun _ : Unit ↦ verticalCoefficients D.a) l) z =
      D.a * (-Real.log ‖z‖) by simp]
    change |D.f x - D.a * (-Real.log ‖z‖)| ≤ _
    have hdecomp : D.f x - D.a * (-Real.log ‖z‖) =
        res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b + dip := by
      dsimp only [res, dip, cartesianRegularResidual, cartesianRegularLeading]
      ring
    rw [hdecomp]
    calc
      |res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b + dip| ≤
          |res| + |D.a * (Real.log ‖x‖ + Real.log ‖z‖)| + |D.b| + |dip| := by
            have h₁ := abs_add_le
              (res + D.a * (Real.log ‖x‖ + Real.log ‖z‖) + D.b) dip
            have h₂ := abs_add_le
              (res + D.a * (Real.log ‖x‖ + Real.log ‖z‖)) D.b
            have h₃ := abs_add_le res (D.a * (Real.log ‖x‖ + Real.log ‖z‖))
            linarith
      _ ≤ D.A₀ + (|D.a| * (2 * valueConstant D)) + |D.b| +
          (|D.C.1| + |D.C.2|) := by
            rw [abs_mul]
            gcongr
      _ = |D.a| * (2 * valueConstant D) + |D.b| + |D.C.1| + |D.C.2| + D.A₀ := by
            ring

/-- The same conclusion starts from exactly the differentiated regular graph
end used by the article.  The restricted carrier retains the original height,
Euclidean frame and coefficients, so the preceding admissibility statement is
about the original ambient coordinate functions on a smaller tail. -/
theorem exists_orderOne_admissible_frame_coordinates_of_article
    (G : ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ S : ℝ, ∃ hRS : G.R ≤ S, ∃ D : ExteriorRegularGraphEnd F,
      D.R = S ∧ D.f = G.f ∧ D.frame = G.frame ∧ D.a = G.a ∧
      D.b = G.b ∧ D.C = G.C ∧
      D.endSet = restrictedEnd hRS G.chart ∧
      ∃ p : OpenPartialHomeomorph M ℂ, ∃ R : ℝ,
        0 < R ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R} ∧
        p.source ⊆ D.endSet ∧
        FrameCoordinatesAdmissible D p R := by
  obtain ⟨S, hRS, D, hD, _hGS, _h1S, hf, hframe, ha, hb, hC, hend, _hchart⟩ :=
    exists_exterior_carrier G
  obtain ⟨p, R, hR, htarget, hsource, hadm⟩ :=
    exists_orderOne_admissible_frame_coordinates D hE hminimal
  exact ⟨S, hRS, D, hD, hf, hframe, ha, hb, hC, hend, p, R, hR, htarget,
    hsource, hadm⟩

/-- Article hypotheses also give order-one bounded-remainder expansions for
every linear coordinate of the original, unrotated ambient immersion. -/
theorem exists_orderOne_admissible_original_coordinates_of_article
    (G : ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    ∃ S : ℝ, ∃ hRS : G.R ≤ S, ∃ D : ExteriorRegularGraphEnd F,
      D.R = S ∧ D.f = G.f ∧ D.frame = G.frame ∧ D.a = G.a ∧
      D.b = G.b ∧ D.C = G.C ∧
      D.endSet = restrictedEnd hRS G.chart ∧
      ∃ p : OpenPartialHomeomorph M ℂ, ∃ R : ℝ,
        0 < R ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R} ∧
        FrameCoordinatesAdmissible D p R ∧
        AmbientLinearCoordinatesAdmissible (F := F) p R := by
  obtain ⟨S, hRS, D, hD, hf, hframe, ha, hb, hC, hend,
    p, R, hR, htarget, hsource, hadm⟩ :=
      exists_orderOne_admissible_frame_coordinates_of_article G hE hminimal
  exact ⟨S, hRS, D, hD, hf, hframe, ha, hb, hC, hend, p, R, hR, htarget,
    hadm, ambientLinearCoordinatesAdmissible_of_frame D p R htarget hsource hadm⟩

/-- All data needed from one article regular end, with the original carrier
and affine frame retained.  Bundling the witnesses makes the simultaneous
finite-end construction a genuine dependent family rather than a list of
unrelated existential statements. -/
structure ArticleOrderOneEndData (G : ArticleRegularGraphEnd F) where
  S : ℝ
  hRS : G.R ≤ S
  D : ExteriorRegularGraphEnd F
  radius_eq : D.R = S
  height_eq : D.f = G.f
  frame_eq : D.frame = G.frame
  logRate_eq : D.a = G.a
  constant_eq : D.b = G.b
  dipole_eq : D.C = G.C
  endSet_eq : D.endSet = restrictedEnd hRS G.chart
  puncture : OpenPartialHomeomorph M ℂ
  radius : ℝ
  radius_pos : 0 < radius
  puncture_target : puncture.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < radius}
  framed_admissible : FrameCoordinatesAdmissible D puncture radius
  original_admissible : AmbientLinearCoordinatesAdmissible (F := F) puncture radius

/-- The one-end theorem supplies the bundled article data. -/
theorem articleOrderOneEndData_nonempty
    (G : ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    Nonempty (ArticleOrderOneEndData G) := by
  obtain ⟨S, hRS, D, hD, hf, hframe, ha, hb, hC, hend,
    p, R, hR, htarget, hframed, horiginal⟩ :=
      exists_orderOne_admissible_original_coordinates_of_article G hE hminimal
  exact ⟨{
    S := S
    hRS := hRS
    D := D
    radius_eq := hD
    height_eq := hf
    frame_eq := hframe
    logRate_eq := ha
    constant_eq := hb
    dipole_eq := hC
    endSet_eq := hend
    puncture := p
    radius := R
    radius_pos := hR
    puncture_target := htarget
    framed_admissible := hframed
    original_admissible := horiginal }⟩

/-- A finite family of regular ends admits simultaneous physical puncture
charts and order-one expansions, all on the same original immersion. -/
theorem finite_articleOrderOneEndData_nonempty
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
    (hminimal : IsMinimalImmersion F hE) :
    Nonempty (∀ l : J, ArticleOrderOneEndData (G l)) := by
  exact ⟨fun l ↦ Classical.choice
    (articleOrderOneEndData_nonempty (G l) hE hminimal)⟩

/-- The local original-coordinate expansions assemble into the literal
finite-family `HasCoefficients` relation with constant order one. -/
theorem finite_original_coordinate_hasCoefficients
    {J : Type*} [Fintype J] (G : J → ArticleRegularGraphEnd F)
    (data : ∀ l : J, ArticleOrderOneEndData (G l))
    (L : Ambient3 →L[ℝ] ℝ) :
    ∃ c : Coefficients J (fun _ ↦ 1),
      HasCoefficients (fun _ : J ↦ 1) (fun l ↦ (data l).radius)
        (fun l z ↦ ambientLinearReading (F := F) (data l).puncture L z) c := by
  have hlocal : ∀ l : J, ∃ c : Fin 3 → ℝ,
      HasCoefficients (fun _ : Unit ↦ 1) (fun _ : Unit ↦ (data l).radius)
        (fun _ z ↦ ambientLinearReading (F := F) (data l).puncture L z)
        (fun _ ↦ c) := fun l ↦ (data l).original_admissible L
  let c : Coefficients J (fun _ ↦ 1) := fun l ↦ Classical.choose (hlocal l)
  refine ⟨c, ?_⟩
  intro l
  simpa only [c] using (Classical.choose_spec (hlocal l)) ()

end SteklovLean.RegularEndOrderOneAdmissibility

section AxiomCheck

open SteklovLean.RegularEndOrderOneAdmissibility

/-- info: 'SteklovLean.RegularEndOrderOneAdmissibility.exists_orderOne_admissible_frame_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderOne_admissible_frame_coordinates

/-- info: 'SteklovLean.RegularEndOrderOneAdmissibility.exists_orderOne_admissible_frame_coordinates_of_article' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderOne_admissible_frame_coordinates_of_article

/-- info: 'SteklovLean.RegularEndOrderOneAdmissibility.exists_orderOne_admissible_original_coordinates_of_article' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderOne_admissible_original_coordinates_of_article

/-- info: 'SteklovLean.RegularEndOrderOneAdmissibility.finite_articleOrderOneEndData_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_articleOrderOneEndData_nonempty

/-- info: 'SteklovLean.RegularEndOrderOneAdmissibility.finite_original_coordinate_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_original_coordinate_hasCoefficients

end AxiomCheck
