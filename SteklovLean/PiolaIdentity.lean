module

public import SteklovLean.WeakCotangentTransition

@[expose] public section

open Bundle Filter Manifold Set
open scoped Manifold Topology

noncomputable section

namespace SteklovLean.PiolaIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem coord_apply_fin_two (b : Module.Basis (Fin 2) ℝ E) (A : E →L[ℝ] E)
    (i : Fin 2) (v : E) :
    b.coord i (A v) =
      b.coord 0 v * b.coord i (A (b 0)) +
      b.coord 1 v * b.coord i (A (b 1)) := by
  have hv : (∑ j, b.coord j v • b j) = v := by
    simpa only [Module.Basis.coord_apply] using b.sum_repr v
  calc
    b.coord i (A v) = b.coord i (A (∑ j, b.coord j v • b j)) := by rw [hv]
    _ = b.coord 0 v * b.coord i (A (b 0)) +
        b.coord 1 v * b.coord i (A (b 1)) := by
      rw [Fin.sum_univ_two]
      simp [mul_comm]

theorem det_eq_fin_two (b : Module.Basis (Fin 2) ℝ E) (A : E →L[ℝ] E) :
    A.det = b.coord 0 (A (b 0)) * b.coord 1 (A (b 1)) -
      b.coord 0 (A (b 1)) * b.coord 1 (A (b 0)) := by
  change LinearMap.det (A : E →ₗ[ℝ] E) = _
  rw [← LinearMap.det_toMatrix b (A : E →ₗ[ℝ] E), Matrix.det_fin_two]
  repeat' rw [LinearMap.toMatrix_apply]
  rfl

theorem det_mul_coord_zero_inverse (b : Module.Basis (Fin 2) ℝ E)
    (A : E →L[ℝ] E) (hA : A.IsInvertible) (w : E) :
    A.det * b.coord 0 (ContinuousLinearMap.inverse A w) =
      b.coord 1 (A (b 1)) * b.coord 0 w -
        b.coord 0 (A (b 1)) * b.coord 1 w := by
  let q := ContinuousLinearMap.inverse A w
  have hAw : A q = w := hA.self_apply_inverse w
  have h0 := congrArg (fun z : E ↦ b.coord 0 z) hAw
  have h1 := congrArg (fun z : E ↦ b.coord 1 z) hAw
  rw [coord_apply_fin_two b A 0 q] at h0
  rw [coord_apply_fin_two b A 1 q] at h1
  rw [det_eq_fin_two b A]
  dsimp [q] at h0 h1 ⊢
  calc
    _ = b.coord 1 (A (b 1)) *
          (b.coord 0 (A.inverse w) * b.coord 0 (A (b 0)) +
            b.coord 1 (A.inverse w) * b.coord 0 (A (b 1))) -
        b.coord 0 (A (b 1)) *
          (b.coord 0 (A.inverse w) * b.coord 1 (A (b 0)) +
            b.coord 1 (A.inverse w) * b.coord 1 (A (b 1))) := by ring
    _ = _ := by rw [h0, h1]

theorem det_mul_coord_one_inverse (b : Module.Basis (Fin 2) ℝ E)
    (A : E →L[ℝ] E) (hA : A.IsInvertible) (w : E) :
    A.det * b.coord 1 (ContinuousLinearMap.inverse A w) =
      - b.coord 1 (A (b 0)) * b.coord 0 w +
        b.coord 0 (A (b 0)) * b.coord 1 w := by
  let q := ContinuousLinearMap.inverse A w
  have hAw : A q = w := hA.self_apply_inverse w
  have h0 := congrArg (fun z : E ↦ b.coord 0 z) hAw
  have h1 := congrArg (fun z : E ↦ b.coord 1 z) hAw
  rw [coord_apply_fin_two b A 0 q] at h0
  rw [coord_apply_fin_two b A 1 q] at h1
  rw [det_eq_fin_two b A]
  dsimp [q] at h0 h1 ⊢
  calc
    _ = - b.coord 1 (A (b 0)) *
          (b.coord 0 (A.inverse w) * b.coord 0 (A (b 0)) +
            b.coord 1 (A.inverse w) * b.coord 0 (A (b 1))) +
        b.coord 0 (A (b 0)) *
          (b.coord 0 (A.inverse w) * b.coord 1 (A (b 0)) +
            b.coord 1 (A.inverse w) * b.coord 1 (A (b 1))) := by ring
    _ = _ := by rw [h0, h1]

/-- One matrix entry of the derivative of a map, in a fixed two-dimensional basis. -/
def jacEntry (b : Module.Basis (Fin 2) ℝ E) (F : E → E)
    (i j : Fin 2) (y : E) : ℝ :=
  b.coord i (fderiv ℝ F y (b j))

public def jacEntryEval (b : Module.Basis (Fin 2) ℝ E) (i j : Fin 2) :
    (E →L[ℝ] E) →L[ℝ] ℝ :=
  let c : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  c.comp (ContinuousLinearMap.apply ℝ E (b j))

theorem fderiv_jacEntry {F : E → E} {y : E} (hF : ContDiffAt ℝ 2 F y)
    (b : Module.Basis (Fin 2) ℝ E) (i j : Fin 2) :
    fderiv ℝ (jacEntry b F i j) y =
      (jacEntryEval b i j).comp (fderiv ℝ (fderiv ℝ F) y) := by
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) y :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp := (jacEntryEval b i j).hasFDerivAt.comp y hDF.hasFDerivAt
  exact hcomp.fderiv

/-- First column of the signed cofactor applied to a fixed vector. -/
def signedCofactorComponentZero (b : Module.Basis (Fin 2) ℝ E)
    (F : E → E) (w : E) (y : E) : ℝ :=
  jacEntry b F 1 1 y * b.coord 0 w - jacEntry b F 0 1 y * b.coord 1 w

/-- Second column of the signed cofactor applied to a fixed vector. -/
def signedCofactorComponentOne (b : Module.Basis (Fin 2) ℝ E)
    (F : E → E) (w : E) (y : E) : ℝ :=
  - jacEntry b F 1 0 y * b.coord 0 w + jacEntry b F 0 0 y * b.coord 1 w

/-- The two-dimensional Piola cancellation for the signed cofactor, obtained from symmetry of
the actual second Frechet derivative rather than assumed as a divergence premise. -/
theorem signedCofactor_divergence_eq_zero {F : E → E} {y : E}
    (hF : ContDiffAt ℝ 2 F y) (b : Module.Basis (Fin 2) ℝ E) (w : E) :
    fderiv ℝ (signedCofactorComponentZero b F w) y (b 0) +
      fderiv ℝ (signedCofactorComponentOne b F w) y (b 1) = 0 := by
  have hd : ∀ i j, DifferentiableAt ℝ (jacEntry b F i j) y := by
    intro i j
    change DifferentiableAt ℝ (fun z ↦ (jacEntryEval b i j) (fderiv ℝ F z)) y
    exact (jacEntryEval b i j).differentiableAt.comp y
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hsymm := hF.isSymmSndFDerivAt (by norm_num)
  have h01 := hsymm (b 0) (b 1)
  have h01c0 := congrArg (LinearMap.toContinuousLinearMap (b.coord 0)) h01
  have h01c1 := congrArg (LinearMap.toContinuousLinearMap (b.coord 1)) h01
  have hD0 : fderiv ℝ (signedCofactorComponentZero b F w) y =
      b.coord 0 w • fderiv ℝ (jacEntry b F 1 1) y -
        b.coord 1 w • fderiv ℝ (jacEntry b F 0 1) y := by
    unfold signedCofactorComponentZero
    change fderiv ℝ ((fun z ↦ jacEntry b F 1 1 z * b.coord 0 w) -
      fun z ↦ jacEntry b F 0 1 z * b.coord 1 w) y = _
    have hs := fderiv_sub ((hd 1 1).mul_const (b.coord 0 w))
      ((hd 0 1).mul_const (b.coord 1 w))
    rw [hs, fderiv_mul_const (hd 1 1), fderiv_mul_const (hd 0 1)]
  have hD1 : fderiv ℝ (signedCofactorComponentOne b F w) y =
      -(b.coord 0 w • fderiv ℝ (jacEntry b F 1 0) y) +
        b.coord 1 w • fderiv ℝ (jacEntry b F 0 0) y := by
    unfold signedCofactorComponentOne
    change fderiv ℝ ((fun z ↦ -jacEntry b F 1 0 z * b.coord 0 w) +
      fun z ↦ jacEntry b F 0 0 z * b.coord 1 w) y = _
    have hneg : DifferentiableAt ℝ (fun z ↦ -jacEntry b F 1 0 z) y := (hd 1 0).neg
    have hfdneg : fderiv ℝ (fun z ↦ -jacEntry b F 1 0 z) y =
        -fderiv ℝ (jacEntry b F 1 0) y := by
      change fderiv ℝ (-jacEntry b F 1 0) y = _
      exact fderiv_neg
    have hs := fderiv_add (hneg.mul_const (b.coord 0 w))
      ((hd 0 0).mul_const (b.coord 1 w))
    rw [hs, fderiv_mul_const hneg, fderiv_mul_const (hd 0 0), hfdneg]
    simp only [smul_neg]
  rw [hD0, hD1]
  simp only [smul_eq_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply]
  rw [fderiv_jacEntry hF b 1 1, fderiv_jacEntry hF b 0 1,
    fderiv_jacEntry hF b 1 0, fderiv_jacEntry hF b 0 0]
  unfold jacEntryEval
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [h01c1, h01c0]
  ring

/-- A coordinate of the signed Jacobian-weighted inverse differential. -/
def signedPiolaComponent (b : Module.Basis (Fin 2) ℝ E) (F : E → E)
    (w : E) (i : Fin 2) (y : E) : ℝ :=
  (fderiv ℝ F y).det * b.coord i (ContinuousLinearMap.inverse (fderiv ℝ F y) w)

/-- The signed two-dimensional Piola identity for an actual `C²` local diffeomorphism.
Invertibility is required only at the point; continuity of the derivative supplies a local
equivalence family, and the cofactor cancellation above supplies the differential identity. -/
theorem signedPiola_divergence_eq_zero {F : E → E} {y : E}
    (hF : ContDiffAt ℝ 2 F y) (hA : (fderiv ℝ F y).IsInvertible)
    (b : Module.Basis (Fin 2) ℝ E) (w : E) :
    fderiv ℝ (signedPiolaComponent b F w 0) y (b 0) +
      fderiv ℝ (signedPiolaComponent b F w 1) y (b 1) = 0 := by
  rcases exists_continuousLinearEquiv_fderiv_symm_eq hF hA with
    ⟨N, -, -, hN, -⟩
  have h0 : signedPiolaComponent b F w 0 =ᶠ[𝓝 y]
      signedCofactorComponentZero b F w := by
    filter_upwards [hN] with z hz
    have hAz : (fderiv ℝ F z).IsInvertible := by
      rw [← hz]
      exact ContinuousLinearMap.isInvertible_equiv
    unfold signedPiolaComponent signedCofactorComponentZero jacEntry
    exact det_mul_coord_zero_inverse b (fderiv ℝ F z) hAz w
  have h1 : signedPiolaComponent b F w 1 =ᶠ[𝓝 y]
      signedCofactorComponentOne b F w := by
    filter_upwards [hN] with z hz
    have hAz : (fderiv ℝ F z).IsInvertible := by
      rw [← hz]
      exact ContinuousLinearMap.isInvertible_equiv
    unfold signedPiolaComponent signedCofactorComponentOne jacEntry
    exact det_mul_coord_one_inverse b (fderiv ℝ F z) hAz w
  rw [h0.fderiv_eq, h1.fderiv_eq]
  exact signedCofactor_divergence_eq_zero hF b w

/-- A coordinate of the absolute-Jacobian-weighted inverse differential. -/
def absPiolaComponent (b : Module.Basis (Fin 2) ℝ E) (F : E → E)
    (w : E) (i : Fin 2) (y : E) : ℝ :=
  |(fderiv ℝ F y).det| * b.coord i (ContinuousLinearMap.inverse (fderiv ℝ F y) w)

/-- The two-dimensional Piola identity with the absolute Jacobian.  The determinant has a
constant sign near an invertible derivative, so this is locally either the signed identity or
its negative; no divergence-free cofactor premise is assumed. -/
theorem absPiola_divergence_eq_zero {F : E → E} {y : E}
    (hF : ContDiffAt ℝ 2 F y) (hA : (fderiv ℝ F y).IsInvertible)
    (b : Module.Basis (Fin 2) ℝ E) (w : E) :
    fderiv ℝ (absPiolaComponent b F w 0) y (b 0) +
      fderiv ℝ (absPiolaComponent b F w 1) y (b 1) = 0 := by
  have hD : ContinuousAt (fun z ↦ (fderiv ℝ F z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hF.fderiv_right (m := 1) (by norm_num)).continuousAt
  rcases exists_continuousLinearEquiv_fderiv_symm_eq hF hA with
    ⟨N, -, -, hN, -⟩
  have hdet : (fderiv ℝ F y).det ≠ 0 := by
    rw [← hN.self_of_nhds]
    exact (N y).isUnit_det'.ne_zero
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hsign : ∀ᶠ z in 𝓝 y, (fderiv ℝ F z).det < 0 :=
      hD.eventually_lt_const hneg
    have hi : ∀ i, absPiolaComponent b F w i =ᶠ[𝓝 y]
        fun z ↦ -signedPiolaComponent b F w i z := by
      intro i
      filter_upwards [hsign] with z hz
      simp only [absPiolaComponent, signedPiolaComponent, abs_of_neg hz]
      ring
    rw [(hi 0).fderiv_eq, (hi 1).fderiv_eq]
    have hd0 : fderiv ℝ (fun z ↦ -signedPiolaComponent b F w 0 z) y =
        -fderiv ℝ (signedPiolaComponent b F w 0) y := by
      change fderiv ℝ (-signedPiolaComponent b F w 0) y = _
      exact fderiv_neg
    have hd1 : fderiv ℝ (fun z ↦ -signedPiolaComponent b F w 1 z) y =
        -fderiv ℝ (signedPiolaComponent b F w 1) y := by
      change fderiv ℝ (-signedPiolaComponent b F w 1) y = _
      exact fderiv_neg
    rw [hd0, hd1]
    simp only [ContinuousLinearMap.neg_apply]
    rw [← neg_add]
    simp [signedPiola_divergence_eq_zero hF hA b w]
  · have hsign : ∀ᶠ z in 𝓝 y, 0 < (fderiv ℝ F z).det :=
      hD.eventually_const_lt hpos
    have hi : ∀ i, absPiolaComponent b F w i =ᶠ[𝓝 y]
        signedPiolaComponent b F w i := by
      intro i
      filter_upwards [hsign] with z hz
      simp only [absPiolaComponent, signedPiolaComponent, abs_of_pos hz]
    rw [(hi 0).fderiv_eq, (hi 1).fderiv_eq]
    exact signedPiola_divergence_eq_zero hF hA b w

end SteklovLean.PiolaIdentity

namespace SteklovLean.PiolaIdentity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 2 M]

/-- The Piola residual of an honest two-dimensional extended-chart transition vanishes at every
interior target point.  The proof differentiates the actual `C²` transition, converts its
within derivative to the ordinary derivative on the interior, and invokes the absolute Piola
identity above. -/
theorem piolaResidual_eq_zero_fin_two (b : Module.Basis (Fin 2) ℝ E)
    (x x' : M) (w : E) {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) :
    WeakCotangentTransition.piolaResidual (I := I) b x x' w z = 0 := by
  let S := ((extChartAt I x').symm.trans (extChartAt I x)).source
  let F : E → E := ↑(extChartAt I x) ∘ ↑(extChartAt I x').symm
  let y := ((extChartAt I x').symm.trans (extChartAt I x)).symm z
  have hy : y ∈ interior S := by
    exact mem_interior_inverse_ext_coord_change_source_of_mem_interior_range
      (I := I) x x' hz hzint
  have hsource : S ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hFOn : ContDiffOn ℝ 2 F S := by
    simpa only [F, S] using (contDiffOn_ext_coord_change (I := I) (n := 2) x x')
  have hF : ContDiffAt ℝ 2 F y := hFOn.contDiffAt hsource
  have hA : (fderiv ℝ F y).IsInvertible := by
    have hAw := isInvertible_fderivWithin_ext_coord_change
      (I := I) (n := 2) (by norm_num) x x' (interior_subset hy)
    simpa only [F, S, fderivWithin_of_mem_nhds hsource] using hAw
  have heq : ∀ i, (fun q ↦ |(fderivWithin ℝ F S q).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ F S q) w)) =ᶠ[𝓝 y]
      absPiolaComponent b F w i := by
    intro i
    filter_upwards [isOpen_interior.mem_nhds hy] with q hq
    have hqsource : S ∈ 𝓝 q :=
      mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset
    simp only [absPiolaComponent, fderivWithin_of_mem_nhds hqsource]
  have hnum : (∑ i : Fin 2, fderiv ℝ (fun q ↦ |(fderivWithin ℝ F S q).det| *
        b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ F S q) w)) y (b i)) = 0 := by
    rw [Fin.sum_univ_two, (heq 0).fderiv_eq, (heq 1).fderiv_eq]
    exact absPiola_divergence_eq_zero hF hA b w
  unfold WeakCotangentTransition.piolaResidual
  change (∑ i : Fin 2, fderiv ℝ (fun q ↦ |(fderivWithin ℝ F S q).det| *
      b.coord i (ContinuousLinearMap.inverse (fderivWithin ℝ F S q) w)) y (b i)) / _ = 0
  rw [hnum, zero_div]

/-- Clean first-derivative/cotangent transition law for a genuine two-dimensional extended
chart overlap.  The Jacobian correction vanishes by the proved Piola identity. -/
theorem fullTransformedFirst_eq_principal_fin_two
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (w : E) (f : E → ℝ)
    (g : Fin 2 → E → ℝ) {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) :
    SteklovLean.fullTransformedFirst (I := I) b x x' w f g z =
      WeakCotangentTransition.transformedFirstPrincipal (I := I) b x x' w g z := by
  apply WeakCotangentTransition.fullTransformedFirst_eq_principal_of_piola
  exact piolaResidual_eq_zero_fin_two b x x' w hz hzint

end SteklovLean.PiolaIdentity

section AxiomCheck

/-- info: 'SteklovLean.PiolaIdentity.det_mul_coord_zero_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.det_mul_coord_zero_inverse

/-- info: 'SteklovLean.PiolaIdentity.det_mul_coord_one_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.det_mul_coord_one_inverse

/-- info: 'SteklovLean.PiolaIdentity.signedCofactor_divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.signedCofactor_divergence_eq_zero

/-- info: 'SteklovLean.PiolaIdentity.signedPiola_divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.signedPiola_divergence_eq_zero

/-- info: 'SteklovLean.PiolaIdentity.absPiola_divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.absPiola_divergence_eq_zero

/-- info: 'SteklovLean.PiolaIdentity.piolaResidual_eq_zero_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.piolaResidual_eq_zero_fin_two

/-- info: 'SteklovLean.PiolaIdentity.fullTransformedFirst_eq_principal_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PiolaIdentity.fullTransformedFirst_eq_principal_fin_two

end AxiomCheck
