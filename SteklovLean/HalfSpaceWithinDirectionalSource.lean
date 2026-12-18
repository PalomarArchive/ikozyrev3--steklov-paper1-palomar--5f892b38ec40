module

public import SteklovLean.HalfSpaceWithinFluxFirstApproximation
public import SteklovLean.LocalVariableEllipticDifferentiatedEquation

@[expose] public section

/-!
# One-sided source for a directionally differentiated half-space equation

The source uses derivatives within the closed upper half-plane, so it is
`L²` up to the boundary.  On the open upper half-plane it agrees with the
ordinary local differentiated source.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology ENNReal

namespace SteklovLean.HalfSpaceWithinDirectionalSource

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceInwardMollifier HalfSpaceWeakFirstApprox HalfSpaceWithinApprox
open HalfSpaceWithinFluxFirstApproximation

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- One-sided directional derivative of the coefficient matrix. -/
def directionalCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (k : Fin 2) :
    Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
  fun i j ↦ withinPartial (a i j) k

/-- Boundary-valid representative of the differentiated equation source. -/
def source
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) (x : CoordinatePlane) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (directionalCoefficient a k i j x * h j i x +
      withinPartial (directionalCoefficient a k i j) i x * g j x)

/-- Boundary-valid first derivative of the differentiated source.  The
third slot `t j i q` represents the `q`-derivative of the ordered Hessian
slot `h j i`.  Every coefficient derivative is taken intrinsically within
the closed physical half-plane. -/
def sourceDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k q : Fin 2) (x : CoordinatePlane) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (withinPartial (directionalCoefficient a k i j) q x * h j i x +
      directionalCoefficient a k i j x * t j i q x +
      withinPartial (withinPartial (directionalCoefficient a k i j) i) q x *
        g j x +
      withinPartial (directionalCoefficient a k i j) i x * h j q x)

/-- Boundary-valid second derivative of the differentiated source.  The
fourth slot `u j i q r` is the `r`-derivative of `t j i q`.  All coefficient
derivatives remain intrinsic to the closed upper half-plane, so this
representative is meaningful up to the physical boundary without extending
the metric across it. -/
def sourceSecondDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k q r : Fin 2) (x : CoordinatePlane) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (withinPartial
          (withinPartial (directionalCoefficient a k i j) q) r x * h j i x +
      withinPartial (directionalCoefficient a k i j) q x * t j i r x +
      withinPartial (directionalCoefficient a k i j) r x * t j i q x +
      directionalCoefficient a k i j x * u j i q r x +
      withinPartial
          (withinPartial
            (withinPartial (directionalCoefficient a k i j) i) q) r x * g j x +
      withinPartial
          (withinPartial (directionalCoefficient a k i j) i) q x * h j r x +
      withinPartial
          (withinPartial (directionalCoefficient a k i j) i) r x * h j q x +
      withinPartial (directionalCoefficient a k i j) i x * t j q r x)

/-- Ordinary-interior form of `sourceDerivative`.  It is kept separate from
the one-sided representative so coordinate changes can be proved using the
usual Fréchet chain rule and then identified with the boundary-valid formula
on the strict upper half-plane. -/
def interiorSourceDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k q : Fin 2) (x : CoordinatePlane) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) x (coordinateAxis q) * h j i x +
      LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j x * t j i q x +
      fderiv ℝ (fun y ↦ fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) y (coordinateAxis i)) x (coordinateAxis q) * g j x +
      fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) x (coordinateAxis i) * h j q x)

/-- Zero extension of the boundary-valid source to the whole coordinate
plane.  It is used only as a global `L²` representative; all weak source
derivatives remain local to the strict upper domain. -/
def globalSource
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) : CoordinatePlane → ℝ :=
  upperHalfPlane.indicator (source a g h k)

theorem globalSource_eq
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    globalSource a g h k x = source a g h k x := by
  exact indicator_of_mem hx _

private theorem directionalCoefficient_hasCompactSupport
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j)) (k : Fin 2) :
    ∀ i j, HasCompactSupport (directionalCoefficient a k i j) := by
  intro i j
  exact hasCompactSupport_withinPartial (hac i j) k

private theorem directionalCoefficient_contDiffOn
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) (k : Fin 2) :
    ∀ i j, ContDiffOn ℝ ∞ (directionalCoefficient a k i j) upperHalfPlane := by
  intro i j
  exact ((has i j).fderivWithin uniqueDiffOn_upper (by simp)).clm_apply
    contDiffOn_const

/-- The one-sided differentiated source is globally `L²` on the closed
physical half-plane. -/
theorem memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (k : Fin 2) : MemLp (source a g h k) 2 ν := by
  let b := directionalCoefficient a k
  have hbc := directionalCoefficient_hasCompactSupport a hac k
  have hbs := directionalCoefficient_contDiffOn a has k
  have hd (i : Fin 2) : MemLp
      (withinFluxDerivative b g (fun j ↦ h j i) i i) 2 ν :=
    (HalfSpaceWithinFluxFirstApproximation.fluxApprox base b hbc hbs i).first_memLp i
  have hsum := memLp_finsetSum Finset.univ fun i _ ↦ hd i
  convert hsum using 1
  ext x
  simp only [source, withinFluxDerivative, b, directionalCoefficient,
    Fin.sum_univ_two]

theorem globalSource_memLp
    (base : InteriorApprox f g h)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (k : Fin 2) : MemLp (globalSource a g h k) 2 volume := by
  exact (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).mpr
    (memLp base a hac has k)

private theorem withinPartial_hasCompactSupport
    {u : CoordinatePlane → ℝ} (huc : HasCompactSupport u) (i : Fin 2) :
    HasCompactSupport (withinPartial u i) :=
  hasCompactSupport_withinPartial huc i

private theorem withinPartial_contDiffOn
    {u : CoordinatePlane → ℝ} (hu : ContDiffOn ℝ ∞ u upperHalfPlane)
    (i : Fin 2) : ContDiffOn ℝ ∞ (withinPartial u i) upperHalfPlane :=
  ((hu.fderivWithin uniqueDiffOn_upper (by simp)).clm_apply contDiffOn_const)

private theorem withinPartial_memLp_top
    {u : CoordinatePlane → ℝ} (hu : ContDiffOn ℝ ∞ u upperHalfPlane)
    (huc : HasCompactSupport u) (i : Fin 2) :
    MemLp (withinPartial u i) (⊤ : ℝ≥0∞) ν := by
  apply HalfSpaceConstantOutsideCompact.withinPartial_memLp_top
    (K := tsupport u) (c := 0) huc (hu.of_le (by norm_num))
  intro x _hx hxc
  exact image_eq_zero_of_notMem_tsupport hxc

private theorem memLp_coefficient_mul
    {c u : CoordinatePlane → ℝ}
    (hc : MemLp c (⊤ : ℝ≥0∞) ν) (hu : MemLp u 2 ν) :
    MemLp (fun x ↦ c x * u x) 2 ν :=
  hc.fun_mul hu

/-- The first derivative of the one-sided physical source is `L²` up to the
boundary whenever the complete ordered third jet is `L²`.  This is the
closed-half-plane estimate missing from a merely interior `L²_loc` weak
source graph. -/
theorem sourceDerivative_memLp
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j, MemLp (g j) 2 ν)
    (hh : ∀ j i, MemLp (h j i) 2 ν)
    (ht : ∀ j i q, MemLp (t j i q) 2 ν)
    (k q : Fin 2) : MemLp (sourceDerivative a g h t k q) 2 ν := by
  have hbSmooth (i j : Fin 2) :
      ContDiffOn ℝ ∞ (directionalCoefficient a k i j) upperHalfPlane :=
    directionalCoefficient_contDiffOn a has k i j
  have hbCompact (i j : Fin 2) :
      HasCompactSupport (directionalCoefficient a k i j) :=
    directionalCoefficient_hasCompactSupport a hac k i j
  have hbTop (i j : Fin 2) :
      MemLp (directionalCoefficient a k i j) (⊤ : ℝ≥0∞) ν := by
    apply HalfSpaceConstantOutsideCompact.memLp_top
      (K := tsupport (directionalCoefficient a k i j))
      (c := 0) (hbCompact i j) (hbSmooth i j).continuousOn
    intro x _hx hxc
    exact image_eq_zero_of_notMem_tsupport hxc
  have hbFirstTop (i j d : Fin 2) : MemLp
      (withinPartial (directionalCoefficient a k i j) d)
      (⊤ : ℝ≥0∞) ν :=
    withinPartial_memLp_top (hbSmooth i j) (hbCompact i j) d
  have hbSecondTop (i j d₁ d₂ : Fin 2) : MemLp
      (withinPartial (withinPartial (directionalCoefficient a k i j) d₁) d₂)
      (⊤ : ℝ≥0∞) ν :=
    withinPartial_memLp_top
      (withinPartial_contDiffOn (hbSmooth i j) d₁)
      (withinPartial_hasCompactSupport (hbCompact i j) d₁) d₂
  unfold sourceDerivative
  apply memLp_finsetSum
  intro i _hi
  apply memLp_finsetSum
  intro j _hj
  exact (((memLp_coefficient_mul (hbFirstTop i j q) (hh j i)).add
    (memLp_coefficient_mul (hbTop i j) (ht j i q))).add
    (memLp_coefficient_mul (hbSecondTop i j i q) (hg j))).add
    (memLp_coefficient_mul (hbFirstTop i j i) (hh j q))

/-- The boundary-valid second source derivative is `L²` on the closed
physical half-plane when the complete ordered fourth jet is `L²`. -/
theorem sourceSecondDerivative_memLp
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j, MemLp (g j) 2 ν)
    (hh : ∀ j i, MemLp (h j i) 2 ν)
    (ht : ∀ j i q, MemLp (t j i q) 2 ν)
    (hu : ∀ j i q r, MemLp (u j i q r) 2 ν)
    (k q r : Fin 2) :
    MemLp (sourceSecondDerivative a g h t u k q r) 2 ν := by
  have hbSmooth (i j : Fin 2) :
      ContDiffOn ℝ ∞ (directionalCoefficient a k i j) upperHalfPlane :=
    directionalCoefficient_contDiffOn a has k i j
  have hbCompact (i j : Fin 2) :
      HasCompactSupport (directionalCoefficient a k i j) :=
    directionalCoefficient_hasCompactSupport a hac k i j
  have hbTop (i j : Fin 2) :
      MemLp (directionalCoefficient a k i j) (⊤ : ℝ≥0∞) ν := by
    apply HalfSpaceConstantOutsideCompact.memLp_top
      (K := tsupport (directionalCoefficient a k i j))
      (c := 0) (hbCompact i j) (hbSmooth i j).continuousOn
    intro x _hx hxc
    exact image_eq_zero_of_notMem_tsupport hxc
  have hbFirstTop (i j d : Fin 2) : MemLp
      (withinPartial (directionalCoefficient a k i j) d)
      (⊤ : ℝ≥0∞) ν :=
    withinPartial_memLp_top (hbSmooth i j) (hbCompact i j) d
  have hbSecondTop (i j d₁ d₂ : Fin 2) : MemLp
      (withinPartial (withinPartial (directionalCoefficient a k i j) d₁) d₂)
      (⊤ : ℝ≥0∞) ν :=
    withinPartial_memLp_top
      (withinPartial_contDiffOn (hbSmooth i j) d₁)
      (withinPartial_hasCompactSupport (hbCompact i j) d₁) d₂
  have hbThirdTop (i j d₁ d₂ d₃ : Fin 2) : MemLp
      (withinPartial
        (withinPartial (withinPartial (directionalCoefficient a k i j) d₁) d₂)
          d₃) (⊤ : ℝ≥0∞) ν :=
    withinPartial_memLp_top
      (withinPartial_contDiffOn
        (withinPartial_contDiffOn (hbSmooth i j) d₁) d₂)
      (withinPartial_hasCompactSupport
        (withinPartial_hasCompactSupport (hbCompact i j) d₁) d₂) d₃
  unfold sourceSecondDerivative
  apply memLp_finsetSum
  intro i _hi
  apply memLp_finsetSum
  intro j _hj
  exact (((((((memLp_coefficient_mul (hbSecondTop i j q r) (hh j i)).add
    (memLp_coefficient_mul (hbFirstTop i j q) (ht j i r))).add
    (memLp_coefficient_mul (hbFirstTop i j r) (ht j i q))).add
    (memLp_coefficient_mul (hbTop i j) (hu j i q r))).add
    (memLp_coefficient_mul (hbThirdTop i j i q r) (hg j))).add
    (memLp_coefficient_mul (hbSecondTop i j i q) (hh j r))).add
    (memLp_coefficient_mul (hbSecondTop i j i r) (hh j q))).add
    (memLp_coefficient_mul (hbFirstTop i j i) (ht j q r))

private theorem fderiv_eq_withinPartial_of_mem_openUpper
    (v : CoordinatePlane → ℝ) (d : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ openUpperHalfPlane) :
    fderiv ℝ v x (coordinateAxis d) = withinPartial v d x := by
  rw [withinPartial, fderivWithin_of_mem_nhds (upper_mem_nhds hx)]

/-- On every open strict-upper domain, the boundary-valid differentiated
source has `sourceDerivative` as its genuine weak derivative.  This is the
one-order version needed when the coefficient correction is evaluated on a
reflected child state. -/
theorem source_weak_sourceDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hUupper : U ⊆ openUpperHalfPlane)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j r, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (g j) (h j r) (coordinateAxis r) U)
    (hh : ∀ j i r, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h j i) (t j i r) (coordinateAxis r) U)
    (k q : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (source a g h k) (sourceDerivative a g h t k q)
      (coordinateAxis q) U := by
  have hterm (i j : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun x ↦ directionalCoefficient a k i j x * h j i x +
          withinPartial (directionalCoefficient a k i j) i x * g j x)
        (fun x ↦
          withinPartial (directionalCoefficient a k i j) q x * h j i x +
          directionalCoefficient a k i j x * t j i q x +
          withinPartial (withinPartial (directionalCoefficient a k i j) i) q x *
            g j x +
          withinPartial (directionalCoefficient a k i j) i x * h j q x)
        (coordinateAxis q) U := by
    let b := directionalCoefficient a k i j
    have hUclosed : U ⊆ upperHalfPlane :=
      hUupper.trans HalfSpaceWithinApprox.open_upper_subset
    have hb : ContDiffOn ℝ ∞ b U :=
      (directionalCoefficient_contDiffOn a has k i j).mono hUclosed
    have hbi : ContDiffOn ℝ ∞ (withinPartial b i) U :=
      (withinPartial_contDiffOn
        (directionalCoefficient_contDiffOn a has k i j) i).mono hUclosed
    have H₁ := WeakC1Multiplier.mul_contDiffOn
      (hh j i q) hU (hb.of_le (by norm_num))
    have H₂ := WeakC1Multiplier.mul_contDiffOn
      (hg j q) hU (hbi.of_le (by norm_num))
    apply (H₁.add H₂).congr_on
    · intro _ _
      rfl
    · intro x hx
      rw [fderiv_eq_withinPartial_of_mem_openUpper b q (hUupper hx),
        fderiv_eq_withinPartial_of_mem_openUpper
          (withinPartial b i) q (hUupper hx)]
      dsimp only [b]
      ring
  have hinner (i : Fin 2) :=
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ (hterm i)
  have houter :=
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ hinner
  convert houter using 1 <;>
    ext x <;>
    simp only [source, sourceDerivative, Fin.sum_univ_two]

/-- On every open strict-upper domain, the boundary-valid second source is
the genuine weak derivative of the boundary-valid first source.  The result
uses only the three finite weak atom layers that occur in the formula. -/
theorem sourceDerivative_weak_sourceSecondDerivative
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (u : Fin 2 → Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hUupper : U ⊆ openUpperHalfPlane)
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (hg : ∀ j r, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (g j) (h j r) (coordinateAxis r) U)
    (hh : ∀ j i r, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (h j i) (t j i r) (coordinateAxis r) U)
    (ht : ∀ j i q r, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (t j i q) (u j i q r) (coordinateAxis r) U)
    (k q r : Fin 2) :
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (sourceDerivative a g h t k q)
      (sourceSecondDerivative a g h t u k q r)
      (coordinateAxis r) U := by
  have hterm (i j : Fin 2) :
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun x ↦
          withinPartial (directionalCoefficient a k i j) q x * h j i x +
          directionalCoefficient a k i j x * t j i q x +
          withinPartial (withinPartial (directionalCoefficient a k i j) i) q x *
            g j x +
          withinPartial (directionalCoefficient a k i j) i x * h j q x)
        (fun x ↦
          withinPartial
              (withinPartial (directionalCoefficient a k i j) q) r x * h j i x +
          withinPartial (directionalCoefficient a k i j) q x * t j i r x +
          withinPartial (directionalCoefficient a k i j) r x * t j i q x +
          directionalCoefficient a k i j x * u j i q r x +
          withinPartial
              (withinPartial
                (withinPartial (directionalCoefficient a k i j) i) q) r x *
            g j x +
          withinPartial
              (withinPartial (directionalCoefficient a k i j) i) q x * h j r x +
          withinPartial
              (withinPartial (directionalCoefficient a k i j) i) r x * h j q x +
          withinPartial (directionalCoefficient a k i j) i x * t j q r x)
        (coordinateAxis r) U := by
    let b := directionalCoefficient a k i j
    have hUclosed : U ⊆ upperHalfPlane :=
      hUupper.trans HalfSpaceWithinApprox.open_upper_subset
    have hb : ContDiffOn ℝ ∞ b U :=
      (directionalCoefficient_contDiffOn a has k i j).mono hUclosed
    have hbq : ContDiffOn ℝ ∞ (withinPartial b q) U :=
      (withinPartial_contDiffOn
        (directionalCoefficient_contDiffOn a has k i j) q).mono hUclosed
    have hbi : ContDiffOn ℝ ∞ (withinPartial b i) U :=
      (withinPartial_contDiffOn
        (directionalCoefficient_contDiffOn a has k i j) i).mono hUclosed
    have hbiq : ContDiffOn ℝ ∞ (withinPartial (withinPartial b i) q) U :=
      (withinPartial_contDiffOn
        (withinPartial_contDiffOn
          (directionalCoefficient_contDiffOn a has k i j) i) q).mono hUclosed
    have H₁ := WeakC1Multiplier.mul_contDiffOn
      (hh j i r) hU (hbq.of_le (by norm_num))
    have H₂ := WeakC1Multiplier.mul_contDiffOn
      (ht j i q r) hU (hb.of_le (by norm_num))
    have H₃ := WeakC1Multiplier.mul_contDiffOn
      (hg j r) hU (hbiq.of_le (by norm_num))
    have H₄ := WeakC1Multiplier.mul_contDiffOn
      (hh j q r) hU (hbi.of_le (by norm_num))
    apply (((H₁.add H₂).add H₃).add H₄).congr_on
    · intro _ _
      rfl
    · intro x hx
      rw [fderiv_eq_withinPartial_of_mem_openUpper
          (withinPartial b q) r (hUupper hx),
        fderiv_eq_withinPartial_of_mem_openUpper b r (hUupper hx),
        fderiv_eq_withinPartial_of_mem_openUpper
          (withinPartial (withinPartial b i) q) r (hUupper hx),
        fderiv_eq_withinPartial_of_mem_openUpper
          (withinPartial b i) r (hUupper hx)]
      dsimp only [b]
      ring
  have hinner (i : Fin 2) :=
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ (hterm i)
  have houter :=
    WeakDeriv.HasWeakLineDerivAtOnLocallyL2.finset_sum Finset.univ hinner
  convert houter using 1 <;>
    ext x <;>
    simp only [sourceDerivative, sourceSecondDerivative, Fin.sum_univ_two]

/-- In the strict interior the closed-half-plane derivative representative
is exactly the ordinary Fréchet-derivative formula. -/
theorem sourceDerivative_eq_interior
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (t : Fin 2 → Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k q : Fin 2) {x : CoordinatePlane} (hx : x ∈ openUpperHalfPlane) :
    sourceDerivative a g h t k q x =
      interiorSourceDerivative a g h t k q x := by
  have hbase (i j : Fin 2) {y : CoordinatePlane}
      (hy : y ∈ openUpperHalfPlane) :
      directionalCoefficient a k i j y =
        LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j y := by
    simp only [directionalCoefficient,
      LocalVariableEllipticDifferentiatedEquation.coefficientDerivative,
      withinPartial]
    rw [fderivWithin_of_mem_nhds (upper_mem_nhds hy)]
  have hfirstAt (i j d : Fin 2) {y : CoordinatePlane}
      (hy : y ∈ openUpperHalfPlane) :
      withinPartial (directionalCoefficient a k i j) d y =
        fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) y (coordinateAxis d) := by
    have heq : directionalCoefficient a k i j =ᶠ[𝓝 y]
        LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j := by
      filter_upwards [isOpen_upper.mem_nhds hy] with z hz
      exact hbase i j hz
    simp only [withinPartial]
    rw [fderivWithin_of_mem_nhds (upper_mem_nhds hy)]
    rw [heq.fderiv_eq]
  have hfirst (i j d : Fin 2) := hfirstAt i j d hx
  have hbaseX (i j : Fin 2) := hbase i j hx
  have hsecond (i j d₁ d₂ : Fin 2) :
      withinPartial
          (withinPartial (directionalCoefficient a k i j) d₁) d₂ x =
        fderiv ℝ (fun y ↦ fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) y (coordinateAxis d₁)) x (coordinateAxis d₂) := by
    have heq : withinPartial (directionalCoefficient a k i j) d₁ =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ
          (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
            k a i j) y (coordinateAxis d₁) := by
      filter_upwards [isOpen_upper.mem_nhds hx] with y hy
      exact hfirstAt i j d₁ hy
    simp only [withinPartial]
    rw [fderivWithin_of_mem_nhds (upper_mem_nhds hx)]
    rw [heq.fderiv_eq]
  simp only [sourceDerivative, interiorSourceDerivative, hbaseX, hfirst, hsecond]

/-- In the strict interior, one-sided and ordinary directional sources agree
pointwise. -/
theorem eq_local_source
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (g : Fin 2 → CoordinatePlane → ℝ)
    (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) {x : CoordinatePlane} (hx : x ∈ openUpperHalfPlane) :
    source a g h k x =
      LocalVariableEllipticDifferentiatedEquation.source k a g h x := by
  have hxN : upperHalfPlane ∈ 𝓝 x := upper_mem_nhds hx
  have hfirst (i j : Fin 2) :
      directionalCoefficient a k i j x =
        fderiv ℝ (a i j) x (coordinateAxis k) := by
    simp only [directionalCoefficient, withinPartial]
    rw [fderivWithin_of_mem_nhds hxN]
  have hsecond (i j : Fin 2) :
      withinPartial (directionalCoefficient a k i j) i x =
        fderiv ℝ (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j) x (coordinateAxis i) := by
    have heq : directionalCoefficient a k i j =ᶠ[𝓝 x]
        LocalVariableEllipticDifferentiatedEquation.coefficientDerivative k a i j := by
      filter_upwards [isOpen_upper.mem_nhds hx] with y hy
      simp only [directionalCoefficient,
        LocalVariableEllipticDifferentiatedEquation.coefficientDerivative,
        withinPartial]
      rw [fderivWithin_of_mem_nhds (upper_mem_nhds hy)]
    simp only [withinPartial]
    rw [fderivWithin_of_mem_nhds hxN]
    rw [heq.fderiv_eq]
  simp only [source, LocalVariableEllipticDifferentiatedEquation.source,
    LocalVariableEllipticDifferentiatedEquation.coefficientDerivative,
    Fin.sum_univ_two, hfirst, hsecond]
  ring

end SteklovLean.HalfSpaceWithinDirectionalSource

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.memLp

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.globalSource_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.globalSource_memLp

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_memLp

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.sourceSecondDerivative_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.sourceSecondDerivative_memLp

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.source_weak_sourceDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.source_weak_sourceDerivative

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_weak_sourceSecondDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_weak_sourceSecondDerivative

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_eq_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.sourceDerivative_eq_interior

/-- info: 'SteklovLean.HalfSpaceWithinDirectionalSource.eq_local_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWithinDirectionalSource.eq_local_source

end AxiomCheck
