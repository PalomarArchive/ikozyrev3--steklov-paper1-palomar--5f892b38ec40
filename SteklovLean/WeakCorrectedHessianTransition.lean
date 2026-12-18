module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.InducedCorrectedHessianBundle
public import SteklovLean.WeakCotangentGluing

@[expose] public section

/-!
# Almost-everywhere transition of weak corrected Hessians

This module reconstructs first and second coordinate representatives as actual continuous
linear and bilinear forms.  Weak uniqueness compares an independently selected target weak
second representative with the explicit raw second-chain witness.  The actual induced
Levi--Civita Christoffel law then cancels the inhomogeneous second-coordinate term, yielding the
covariant bilinear transition almost everywhere.

The result is local to one compact interior overlap and makes no measurability claim about a
dependent tensor-bundle section.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold

namespace SteklovLean.WeakCorrectedHessianTransition

open ChartLocalH2 ClosableManifold WeakDeriv WeakCotangentTransition
open CovariantHessianTransition InducedLeviChristoffelTransition
open ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) M]

/-- Reconstruct a continuous bilinear form from its values on a finite basis. -/
def basisBilinear {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (c : ι → ι → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (basisCovector b (c i))

@[simp]
theorem basisCovector_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (g : ι → ℝ) (i : ι) :
    basisCovector b g (b i) = g i := by
  classical
  simp [basisCovector_apply, Finsupp.single_apply]

@[simp]
theorem basisBilinear_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (c : ι → ι → ℝ) (i j : ι) :
    basisBilinear b c (b i) (b j) = c i j := by
  classical
  simp [basisBilinear, basisCovector_apply, Finsupp.single_apply]

/-- The raw second-chain expression in target coordinates.  `A` and `B` are the actual first
and second derivatives of the coordinate change from the target chart to the source chart. -/
def rawSecondChain (A : E →L[ℝ] E) (B : E → E → E)
    (d1 : E →L[ℝ] ℝ) (d2 : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : ℝ :=
  d1 (B v w) + d2 (A v) (A w)

/-- Differentiating one basis coordinate of the reverse transition differential produces the
corresponding basis coordinate of the actual second transition differential. -/
theorem fderiv_reverse_coord_eq_extCoordChangeSecond
    (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) (x x' : M)
    {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) (v w : E) :
    fderiv ℝ (fun y ↦ b.coord i
      (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
        ((extChartAt I x).symm.trans (extChartAt I x')).source y w)) z v =
      b.coord i (extCoordChangeSecond (I := I) x' x z v w) := by
  let S := ((extChartAt I x).symm.trans (extChartAt I x')).source
  let T : E → E := ↑(extChartAt I x') ∘ ↑(extChartAt I x).symm
  have hzS : z ∈ interior S := by
    exact mem_interior_ext_coord_change_source_of_mem_interior_range x' x hz hzint
  have hS : S ∈ nhds z :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset
  have heq : (fun y ↦ b.coord i (fderivWithin ℝ T S y w)) =ᶠ[nhds z]
      (fun y ↦ b.coord i (fderiv ℝ T y w)) := by
    filter_upwards [isOpen_interior.mem_nhds hzS] with y hy
    have hyS : S ∈ nhds y :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
    rw [fderivWithin_of_mem_nhds hyS]
  rw [heq.fderiv_eq]
  let c : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  have hT : ContDiffAt ℝ 2 T z := by
    exact (contDiffOn_ext_coord_change (I := I) (n := 2) x' x).contDiffAt hS
  have hTone : ContDiffAt ℝ 1 (fderiv ℝ T) z := hT.fderiv_right (by norm_num)
  have hD : DifferentiableAt ℝ (fun y ↦ fderiv ℝ T y w) z :=
    ((hTone.clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hc : DifferentiableAt ℝ c (fderiv ℝ T z w) := c.differentiableAt
  change fderiv ℝ (c ∘ (fun y ↦ fderiv ℝ T y w)) z v =
    c (fderiv ℝ (fun y ↦ fderiv ℝ T y w) z v)
  have hcomp := fderiv_comp (x := z) hc hD
  rw [c.fderiv] at hcomp
  have happly := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcomp
  simpa only [ContinuousLinearMap.comp_apply] using happly

/-- The same coefficient calculation after multiplying by a cutoff which is flat and equal to
one at the point. -/
theorem fderiv_mul_reverse_coord_eq_extCoordChangeSecond
    (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) (x x' : M)
    {chi : E → ℝ} (hchi : ContDiff ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) chi)
    {z : E} (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) (hchiz : chi z = 1)
    (hchideriv : fderiv ℝ chi z = 0) (v w : E) :
    fderiv ℝ (fun y ↦ chi y * b.coord i
      (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
        ((extChartAt I x).symm.trans (extChartAt I x')).source y w)) z v =
      b.coord i (extCoordChangeSecond (I := I) x' x z v w) := by
  let c : E → ℝ := fun y ↦ b.coord i
    (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
      ((extChartAt I x).symm.trans (extChartAt I x')).source y w)
  have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hz hzint
  have hc : DifferentiableAt ℝ c z := by
    have hcc : ContDiffAt ℝ ((↑(⊤ : ℕ∞)) : WithTop ℕ∞) c z := by
      simpa only [c] using
        (contDiffOn_coord_apply_fderivWithin_ext_coord_change_interior
          b i x' x w z hzS).contDiffAt (isOpen_interior.mem_nhds hzS)
    exact hcc.differentiableAt (by simp)
  have hchidiff : DifferentiableAt ℝ chi z := hchi.differentiable (by simp) z
  have hprod := (hchidiff.hasFDerivAt.mul hc.hasFDerivAt).fderiv
  change fderiv ℝ (chi * c) z v = _
  rw [hprod]
  simp only [add_apply, smul_apply, smul_eq_mul, hchiz, one_mul, hchideriv,
    zero_apply, mul_zero, add_zero]
  simpa only [c] using
    fderiv_reverse_coord_eq_extCoordChangeSecond b i x x' hz hzint v w

/-- The actual second differential of a smooth extended-coordinate transition is symmetric. -/
theorem extCoordChangeSecond_comm (x x' : M) {z : E}
    (hz : z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hzint : z ∈ interior (range I)) (v w : E) :
    extCoordChangeSecond (I := I) x' x z v w =
      extCoordChangeSecond (I := I) x' x z w v := by
  let T : E → E := ↑(extChartAt I x') ∘ ↑(extChartAt I x).symm
  have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hz hzint
  have hS : ((extChartAt I x).symm.trans (extChartAt I x')).source ∈ nhds z :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset
  have hT : ContDiffAt ℝ 2 T z :=
    (contDiffOn_ext_coord_change (I := I) (n := 2) x' x).contDiffAt hS
  have hTone : ContDiffAt ℝ 1 (fderiv ℝ T) z := hT.fderiv_right (by norm_num)
  have hv : fderiv ℝ (fun y ↦ fderiv ℝ T y v) z w =
      (fderiv ℝ (fderiv ℝ T) z w) v := by
    rw [fderiv_clm_apply]
    · simp
    · exact hTone.differentiableAt (by norm_num)
    · exact differentiableAt_const (c := v)
  have hw : fderiv ℝ (fun y ↦ fderiv ℝ T y w) z v =
      (fderiv ℝ (fderiv ℝ T) z v) w := by
    rw [fderiv_clm_apply]
    · simp
    · exact hTone.differentiableAt (by norm_num)
    · exact differentiableAt_const (c := w)
  change fderiv ℝ (fun y ↦ fderiv ℝ T y w) z v =
    fderiv ℝ (fun y ↦ fderiv ℝ T y v) z w
  rw [hw, hv]
  exact hT.isSymmSndFDerivAt (by norm_num) v w

/-- Transporting one source first weak representative through the Jacobian theorem and then
using Piola yields the clean inverse-chart chain derivative. -/
theorem hasWeakLineDeriv_clean_source_first_of_second
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (w : E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ} {h : Fin 2 → Fin 2 → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt mu f (g i) (h i j) (b i) (b j))
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu) (i : Fin 2) :
    HasWeakLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ g i (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fun z ↦ basisCovector b (fun j ↦ h i j
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z w))
      w (((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)) := by
  have H := hasWeakLineDerivAtOnLocallyL2_jacobian_inverse_weak_target_of_second
    (I := I) (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp)
    mu b x x' w hweak hg hh i
  refine H.congr_on (fun _ _ ↦ rfl) ?_
  intro z hz
  have hfull := transformed_first_eq_jacobian_inverse_weak_representative
    (I := I) (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp)
    b x x' w (f := g i) (g := h i) hz.1
  rw [← hfull]
  change fullTransformedFirst (I := I) b x x' w (g i) (h i) z = _
  rw [PiolaIdentity.fullTransformedFirst_eq_principal_fin_two
    b x x' w (g i) (h i) hz.1 hz.2]
  simp only [transformedFirstPrincipal, extCoordChangeFirst]
  have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hz.1 hz.2
  rw [fderivWithin_of_mem_nhds
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset)]
  rw [basisCovector_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Actual source weak second derivatives construct the raw second-chain witness on every
compact interior overlap; neither the raw chain rule nor the corrected transition is assumed. -/
theorem rawSecondChain_second_family_of_source
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    {g : Fin 2 → E → ℝ} {h : Fin 2 → Fin 2 → E → ℝ}
    (hweak : ∀ i j, HasWeakSecondLineDerivAt mu (chartRep I x' q)
      (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I)) :
    ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x q)
      (fun z ↦ basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)))
      (fun z ↦ rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j)) (b i) (b j) K := by
  classical
  intro i j
  let U := ((extChartAt I x').symm.trans (extChartAt I x)).target ∩ interior (range I)
  have Hclean : ∀ k, HasWeakLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ g k (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
      (fun z ↦ basisCovector b (fun l ↦ h k l
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b j)))
      (b j) U := by
    intro k
    exact hasWeakLineDeriv_clean_source_first_of_second
      (I := I) mu b x x' (b j) hweak hg hh k
  rcases HasWeakLineDerivAtOnLocallyL2.exists_reverse_coeff_finset_sum_mul
      mu b Finset.univ x x' (b i) (b j) Hclean hK
      (fun z hz ↦ ⟨hKoverlap hz, hKint hz⟩) hKoverlap hKint with
    ⟨chi, hchi, hchic, hchisupp, hchione, hchiK, HP⟩
  have HPclean : HasWeakLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (fun z ↦ basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)))
      (fun z ↦ rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j)) (b j) K := by
    refine HP.congr_on ?_ ?_
    · intro z hz
      have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
        mem_interior_ext_coord_change_source_of_mem_interior_range x' x
          (hKoverlap hz) (hKint hz)
      simp only [hchiK z hz |>.1, one_mul]
      rw [fderivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset)]
      rw [basisCovector_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [CovariantHessianTransition.extCoordChangeFirst]
      ring
    · intro z hz
      have hzTarget := hKoverlap hz
      have hzInt := hKint hz
      have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
        mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzTarget hzInt
      simp only [hchiK z hz |>.1, one_mul]
      rw [fderivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset)]
      have hcoeff : ∀ k, fderiv ℝ (fun y ↦ chi y * b.coord k
            (fderivWithin ℝ (↑(extChartAt I x') ∘ ↑(extChartAt I x).symm)
              ((extChartAt I x).symm.trans (extChartAt I x')).source y (b i))) z (b j) =
          b.coord k (extCoordChangeSecond (I := I) x' x z (b j) (b i)) := by
        intro k
        exact fderiv_mul_reverse_coord_eq_extCoordChangeSecond b k x x' hchi
          hzTarget hzInt (hchiK z hz).1 (hchiK z hz).2 (b j) (b i)
      simp_rw [hcoeff]
      rw [extCoordChangeSecond_comm x x' hzTarget hzInt (b j) (b i)]
      rw [rawSecondChain, basisCovector_apply]
      simp only [basisBilinear, sum_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', smul_apply, smul_eq_mul]
      simp_rw [basisCovector_apply]
      rw [Finset.sum_add_distrib]
      simp only [CovariantHessianTransition.extCoordChangeFirst]
      ring
  have Hfirst0 := hasWeakLineDerivAtOnLocallyL2_jacobian_chartRep_target
    (I := I) mu b x x' (b i) (fun k ↦ (hweak k k).1) hf hg
  have Hfirst : HasWeakLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x q)
      (fun z ↦ basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)))
      (b i) K := by
    refine (Hfirst0.restrict (fun z hz ↦ ⟨hKoverlap hz, hKint hz⟩)).congr_on
      (fun _ _ ↦ rfl) ?_
    intro z hz
    have hfull := transformed_first_eq_jacobian_inverse_weak_representative
      (I := I) (n := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)) (by simp)
      b x x' (b i) (f := chartRep I x' q) (g := g) (hKoverlap hz)
    rw [← hfull]
    change fullTransformedFirst (I := I) b x x' (b i) (chartRep I x' q) g z = _
    rw [PiolaIdentity.fullTransformedFirst_eq_principal_fin_two
      b x x' (b i) (chartRep I x' q) g (hKoverlap hz) (hKint hz)]
    simp only [transformedFirstPrincipal, extCoordChangeFirst]
    have hzS : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
      mem_interior_ext_coord_change_source_of_mem_interior_range x' x
        (hKoverlap hz) (hKint hz)
    rw [fderivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hzS) interior_subset)]
    rw [basisCovector_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact Hfirst.second HPclean

/-- Basis values satisfying the raw scalar second-chain rule give the exact corrected bilinear
transition for any connection coefficients satisfying their inhomogeneous law. -/
theorem corrected_basisBilinear_transform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E)
    (A : E →L[ℝ] E) (B : E → E → E)
    (Gamma Gamma' : E →L[ℝ] E →L[ℝ] E)
    (g g' : ι → ℝ) (h h' : ι → ι → ℝ)
    (h1 : ∀ i, g' i = basisCovector b g (A (b i)))
    (h2 : ∀ i j, h' i j = rawSecondChain A B (basisCovector b g) (basisBilinear b h)
      (b i) (b j))
    (hGamma : ChristoffelTransformAt A B Gamma Gamma') :
    correctedChartHessian (basisCovector b g') (basisBilinear b h') Gamma' =
      pullbackBilinear A (correctedChartHessian (basisCovector b g) (basisBilinear b h) Gamma) := by
  have h1map : basisCovector b g' = (basisCovector b g).comp A := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    simpa using h1 i
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  change correctedChartHessian (basisCovector b g') (basisBilinear b h') Gamma'
      (b i) (b j) =
    pullbackBilinear A (correctedChartHessian (basisCovector b g)
      (basisBilinear b h) Gamma) (b i) (b j)
  rw [correctedChartHessian_apply, pullbackBilinear_apply,
    correctedChartHessian_apply, basisBilinear_apply_basis]
  rw [h2 i j]
  change rawSecondChain A B (basisCovector b g) (basisBilinear b h) (b i) (b j) -
      basisCovector b g' (Gamma' (b i) (b j)) =
    basisBilinear b h (A (b i)) (A (b j)) -
      basisCovector b g (Gamma (A (b i)) (A (b j)))
  rw [show basisCovector b g' (Gamma' (b i) (b j)) =
      basisCovector b g (A (Gamma' (b i) (b j))) by
    exact DFunLike.congr_fun h1map (Gamma' (b i) (b j))]
  rw [hGamma (b i) (b j)]
  simp only [rawSecondChain, map_add]
  ring

/-- Pointwise actual-Levi specialization on an honest interior overlap. -/
theorem corrected_basisBilinear_inducedLevi_transform
    (F : C2Immersion (M := M) I) (b : Module.Basis (Fin 2) ℝ E)
    (x x' : M) {z : E}
    (hz : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source)
    (hzint : z ∈ interior (range I))
    (g g' : Fin 2 → ℝ) (h h' : Fin 2 → Fin 2 → ℝ)
    (h1 : ∀ i, g' i = basisCovector b g (extCoordChangeFirst (I := I) x' x z (b i)))
    (h2 : ∀ i j, h' i j = rawSecondChain
      (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
      (basisCovector b g) (basisBilinear b h) (b i) (b j)) :
    correctedChartHessian (basisCovector b g') (basisBilinear b h')
        (inducedLeviChristoffel F x ((extChartAt I x).symm z)) =
      pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
        (correctedChartHessian (basisCovector b g) (basisBilinear b h)
          (inducedLeviChristoffel F x' ((extChartAt I x).symm z))) := by
  exact corrected_basisBilinear_transform b _ _ _ _ g g' h h' h1 h2
    (inducedLeviChristoffel_transform (I := I) F x' x hz hzint)

/-- Weak uniqueness supplies both raw chain equalities; the actual Christoffel law then upgrades
them to equality of corrected bilinear forms almost everywhere on the compact interior piece.
The `Hchain` witnesses are genuine weak derivative witnesses for the displayed raw chain
representatives, not an assumed corrected-Hessian equality. -/
theorem corrected_basisBilinear_inducedLevi_eq_ae_of_weak_unique
    (F : C2Immersion (M := M) I) (mu : Measure E) [IsFiniteMeasureOnCompacts mu]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x q)
      (g' i) (h' i j) (b i) (b j) K)
    (Hchain : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x q)
      (fun z ↦ basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)))
      (fun z ↦ rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j)) (b i) (b j) K) :
    ∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        correctedChartHessian
            (basisCovector b (fun i ↦ g' i z))
            (basisBilinear b (fun i j ↦ h' i j z))
            (inducedLeviChristoffel F x ((extChartAt I x).symm z)) =
          pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
            (correctedChartHessian
              (basisCovector b (fun i ↦ g i
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (basisBilinear b (fun i j ↦ h i j
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (inducedLeviChristoffel F x' ((extChartAt I x).symm z))) := by
  have hu : ∀ i j,
      (∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
        z ∈ interior K → g' i z =
          basisCovector b (fun k ↦ g k
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
            (extCoordChangeFirst (I := I) x' x z (b i))) ∧
      (∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
        z ∈ interior K → h' i j z = rawSecondChain
          (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
          (basisCovector b (fun k ↦ g k
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
          (basisBilinear b (fun k l ↦ h k l
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
          (b i) (b j)) := by
    intro i j
    exact (Htarget i j).unique_on_interior_restrict_measure (Hchain i j)
      (measurableSet_ext_coord_change_target (I := I) x x') hKoverlap
  have hfirst : ∀ᵐ z ∂(mu.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target), ∀ i,
      z ∈ interior K → g' i z = basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)) := by
    exact ae_all_iff.2 (fun i ↦ (hu i 0).1)
  have hsecond : ∀ᵐ z ∂(mu.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target), ∀ i j,
      z ∈ interior K → h' i j z = rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j) := by
    exact ae_all_iff.2 (fun i ↦ ae_all_iff.2 (fun j ↦ (hu i j).2))
  filter_upwards [hfirst, hsecond] with z hz1 hz2 hzK
  have hzTarget := hKoverlap (interior_subset hzK)
  have hzSource : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
    simpa only [PartialEquiv.symm_source] using hzTarget
  have hz : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzSource
      (hKint (interior_subset hzK))
  exact corrected_basisBilinear_inducedLevi_transform F b x x' hz
    (hKint (interior_subset hzK)) _ _ _ _ (fun i ↦ hz1 i hzK) (fun i j ↦ hz2 i j hzK)

/-- End-to-end weak second-order overlap law.  Genuine source weak `H²` data construct the raw
second-chain witnesses; weak uniqueness compares them with independently selected target
representatives, and the actual induced Levi--Civita Christoffel law cancels the inhomogeneous
coordinate term.  No chain witness or Christoffel transformation is assumed by the caller. -/
theorem corrected_basisBilinear_inducedLevi_eq_ae_of_source
    (F : C2Immersion (M := M) I) (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hweak : ∀ i j, HasWeakSecondLineDerivAt mu (chartRep I x' q)
      (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x q)
      (g' i) (h' i j) (b i) (b j) K) :
    ∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        correctedChartHessian
            (basisCovector b (fun i ↦ g' i z))
            (basisBilinear b (fun i j ↦ h' i j z))
            (inducedLeviChristoffel F x ((extChartAt I x).symm z)) =
          pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
            (correctedChartHessian
              (basisCovector b (fun i ↦ g i
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (basisBilinear b (fun i j ↦ h i j
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (inducedLeviChristoffel F x' ((extChartAt I x).symm z))) := by
  have Hchain := rawSecondChain_second_family_of_source
    (I := I) mu b x x' q hweak hf hg hh hK hKoverlap hKint
  exact corrected_basisBilinear_inducedLevi_eq_ae_of_weak_unique
    F mu b x x' q g g' h h' hKoverlap hKint Htarget Hchain

end SteklovLean.WeakCorrectedHessianTransition

section AxiomCheck

/-- info: 'SteklovLean.WeakCorrectedHessianTransition.corrected_basisBilinear_inducedLevi_eq_ae_of_weak_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianTransition.corrected_basisBilinear_inducedLevi_eq_ae_of_weak_unique

/-- info: 'SteklovLean.WeakCorrectedHessianTransition.corrected_basisBilinear_inducedLevi_eq_ae_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakCorrectedHessianTransition.corrected_basisBilinear_inducedLevi_eq_ae_of_source

end AxiomCheck
