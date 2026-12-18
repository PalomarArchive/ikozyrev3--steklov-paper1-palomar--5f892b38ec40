module

public import SteklovLean.FullChartBoundaryH2Rellich
public import SteklovLean.FrozenEllipticDistributionH2
public import SteklovLean.CompactWeakH2Continuous

@[expose] public section

/-!
# Fourier-ready readings of a whole-plane weak W²,² carrier

This turns the function-valued odd-extension carrier into actual `L²`
classes, transports it to the standard Euclidean plane, and exposes its
weak second derivatives in the form consumed by the frozen elliptic estimate.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SteklovLean.WholePlaneWeakW22Elliptic

open WeakDeriv AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

abbrev StandardPlane := EuclideanSpace ℝ (Fin 2)

def valueL2 (u : WholePlaneWeakW22) : Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  u.value_memLp.toLp u.value

def firstL2 (u : WholePlaneWeakW22) (i : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (u.first_memLp i).toLp (u.first i)

def secondL2 (u : WholePlaneWeakW22) (i j : Fin 2) :
    Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (u.second_memLp i j).toLp (u.second i j)

theorem weak_second (u : WholePlaneWeakW22) (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume (valueL2 u) (firstL2 u i) (secondL2 u i j)
      (coordinateAxis i) (coordinateAxis j) := by
  exact WeakDeriv.HasWeakSecondLineDerivAt.congr
    (And.intro (u.weak_first i) (u.weak_second i j))
    u.value_memLp.coeFn_toLp.symm (u.first_memLp i).coeFn_toLp.symm
      (u.second_memLp i j).coeFn_toLp.symm

def standardValue (u : WholePlaneWeakW22) : Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0 (valueL2 u)

def standardFirst (u : WholePlaneWeakW22) (i : Fin 2) :
    Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0 (firstL2 u i)

def standardSecond (u : WholePlaneWeakW22) (i j : Fin 2) :
    Lp ℝ 2 (volume : Measure StandardPlane) :=
  transportL2 volume volume FullChartBoundaryH2Rellich.planeEquiv 0 (secondL2 u i j)

/-- The transported odd carrier has the genuine standard-coordinate weak
second derivatives required by whole-plane Fourier multipliers. -/
theorem standard_weak_second (u : WholePlaneWeakW22) (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume (standardValue u) (standardFirst u i)
      (standardSecond u i j) ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) j) := by
  have H := (weak_second u i j).toOnLocallyL2 (Lp.memLp _) (Lp.memLp _) (Lp.memLp _)
    (U := univ)
  have HT := transportL2_weakSecond volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 _ _ _ H
  have HU : HasWeakSecondLineDerivAtOn volume (standardValue u) (standardFirst u i)
      (standardSecond u i j)
      (FullChartBoundaryH2Rellich.planeEquiv (coordinateAxis i))
      (FullChartBoundaryH2Rellich.planeEquiv (coordinateAxis j)) univ := by
    simpa [standardValue, standardFirst, standardSecond] using HT.1
  rw [FullChartBoundaryH2Rellich.planeEquiv_coordinateAxis,
    FullChartBoundaryH2Rellich.planeEquiv_coordinateAxis] at HU
  exact ⟨fun φ hφ hφc ↦ HU.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ HU.2 φ hφ hφc (subset_univ _)⟩

private theorem planeAffineSymm_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving
      (affine FullChartBoundaryH2Rellich.planeEquiv 0).symm
      (volume : Measure StandardPlane) (volume : Measure CoordinatePlane) := by
  have heq : (affine FullChartBoundaryH2Rellich.planeEquiv 0).symm =
      affine FullChartBoundaryH2Rellich.planeEquiv.symm 0 := by
    ext x j
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine FullChartBoundaryH2Rellich.planeEquiv.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume FullChartBoundaryH2Rellich.planeEquiv.symm 0]
  exact Measure.smul_absolutelyContinuous

/-- A common support of a whole-plane carrier transports to the image of
that support in the standard Euclidean plane. -/
theorem standard_zero_ae_outside (u : WholePlaneWeakW22) {S : Set CoordinatePlane}
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      u.value x = 0 ∧ (∀ i, u.first i x = 0) ∧ ∀ i j, u.second i j x = 0) :
    let A := affine FullChartBoundaryH2Rellich.planeEquiv 0
    ∀ᵐ y ∂volume, y ∉ A '' S →
      standardValue u y = 0 ∧ (∀ i, standardFirst u i y = 0) ∧
        ∀ i j, standardSecond u i j y = 0 := by
  let A := affine FullChartBoundaryH2Rellich.planeEquiv 0
  have hv0 : (valueL2 u : CoordinatePlane → ℝ) =ᵐ[volume] u.value :=
    u.value_memLp.coeFn_toLp
  have hg0 := ae_all_iff.mpr fun i ↦ (u.first_memLp i).coeFn_toLp
  have hh0 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (u.second_memLp i j).coeFn_toLp
  have hzL2 : ∀ᵐ x ∂volume, x ∉ S →
      (valueL2 u : CoordinatePlane → ℝ) x = 0 ∧
        (∀ i, (firstL2 u i : CoordinatePlane → ℝ) x = 0) ∧
          ∀ i j, (secondL2 u i j : CoordinatePlane → ℝ) x = 0 := by
    filter_upwards [hz, hv0, hg0, hh0] with x hx hvx hgx hhx
    intro hnot
    have hzero := hx hnot
    exact ⟨hvx.trans hzero.1, fun i ↦ (hgx i).trans (hzero.2.1 i),
      fun i j ↦ (hhx i j).trans (hzero.2.2 i j)⟩
  have hp := QuasiMeasurePreserving.ae planeAffineSymm_quasiMeasurePreserving hzL2
  have hv := transportL2_coe_ae volume volume FullChartBoundaryH2Rellich.planeEquiv 0
    (valueL2 u) (.rfl)
  have hg := ae_all_iff.mpr fun i ↦ transportL2_coe_ae volume volume
    FullChartBoundaryH2Rellich.planeEquiv 0 (firstL2 u i) (.rfl)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    transportL2_coe_ae volume volume FullChartBoundaryH2Rellich.planeEquiv 0
      (secondL2 u i j) (.rfl)
  filter_upwards [hp, hv, hg, hh] with y hy hvy hgy hhy hnot
  have hnot' : A.symm y ∉ S := by
    intro hm
    exact hnot ⟨A.symm y, hm, A.apply_symm_apply y⟩
  have hzero := hy hnot'
  exact ⟨hvy.trans hzero.1, fun i ↦ (hgy i).trans (hzero.2.1 i),
    fun i j ↦ (hhy i j).trans (hzero.2.2 i j)⟩

/-- A compactly supported whole-plane weak `W²,²` carrier has an actual continuous scalar
representative in standard Euclidean coordinates. -/
theorem exists_continuous_standard_representative (u : WholePlaneWeakW22)
    {K : Set StandardPlane} (hK : IsCompact K)
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      standardValue u y = 0 ∧ (∀ i, standardFirst u i y = 0) ∧
        ∀ i j, standardSecond u i j y = 0) :
    ∃ v : StandardPlane → ℝ, Continuous v ∧
      (standardValue u : StandardPlane → ℝ) =ᵐ[volume] v := by
  exact CompactWeakH2Continuous.exists_continuous_ae
    (EuclideanSpace.basisFun (Fin 2) ℝ)
    (Lp.memLp (standardValue u))
    (fun i ↦ Lp.memLp (standardFirst u i))
    (fun i ↦ Lp.memLp (standardSecond u i i)) hK
    (hz.mono fun y hy hyK ↦
      ⟨(hy hyK).1, (hy hyK).2.1, fun i ↦ (hy hyK).2.2 i i⟩)
    (fun i ↦ standard_weak_second u i i)

/-- The continuous representative can be pulled back from the standard plane to the actual
boundary coordinate plane, retaining almost-everywhere equality with the original value field. -/
theorem exists_continuous_representative_of_compact_support (u : WholePlaneWeakW22)
    {K : Set StandardPlane} (hK : IsCompact K)
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      standardValue u y = 0 ∧ (∀ i, standardFirst u i y = 0) ∧
        ∀ i j, standardSecond u i j y = 0) :
    ∃ v : CoordinatePlane → ℝ, Continuous v ∧ u.value =ᵐ[volume] v := by
  let A := affine FullChartBoundaryH2Rellich.planeEquiv 0
  obtain ⟨v, hv, he⟩ := exists_continuous_standard_representative u hK hz
  have htransport : (standardValue u : StandardPlane → ℝ) =ᵐ[volume]
      (valueL2 u : CoordinatePlane → ℝ) ∘ A.symm :=
    transportL2_coe_ae volume volume FullChartBoundaryH2Rellich.planeEquiv 0
      (valueL2 u) Filter.EventuallyEq.rfl
  have hq : Measure.QuasiMeasurePreserving A
      (volume : Measure CoordinatePlane) (volume : Measure StandardPlane) := by
    refine ⟨A.continuous.measurable, ?_⟩
    rw [map_affine volume volume FullChartBoundaryH2Rellich.planeEquiv 0]
    exact Measure.smul_absolutelyContinuous
  have hpull := QuasiMeasurePreserving.ae_eq_comp hq (htransport.symm.trans he)
  refine ⟨v ∘ A, hv.comp A.continuous, ?_⟩
  filter_upwards [u.value_memLp.coeFn_toLp.symm, hpull] with y hyv hy
  change (valueL2 u : CoordinatePlane → ℝ) (A.symm (A y)) = v (A y) at hy
  exact hyv.trans (by simpa only [A.symm_apply_apply, Function.comp_apply, valueL2] using hy)

/-- Coordinate-plane compact support is enough to construct the continuous
representative; the standard-plane support required by the Fourier theorem is
obtained by the fixed linear coordinate equivalence. -/
theorem exists_continuous_representative_of_coordinate_compact_support
    (u : WholePlaneWeakW22) {S : Set CoordinatePlane} (hS : IsCompact S)
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      u.value x = 0 ∧ (∀ i, u.first i x = 0) ∧
        ∀ i j, u.second i j x = 0) :
    ∃ v : CoordinatePlane → ℝ, Continuous v ∧ u.value =ᵐ[volume] v := by
  let A := affine FullChartBoundaryH2Rellich.planeEquiv 0
  have hK : IsCompact (A '' S) := hS.image A.continuous
  have hstandard : ∀ᵐ y ∂(volume : Measure StandardPlane), y ∉ A '' S →
      standardValue u y = 0 ∧ (∀ i, standardFirst u i y = 0) ∧
        ∀ i j, standardSecond u i j y = 0 :=
    standard_zero_ae_outside u hz
  exact exists_continuous_representative_of_compact_support u hK hstandard

/-- The continuous representative may be chosen with compact support in the
same coordinate compact set.  Almost-everywhere vanishing off the compact set
becomes pointwise vanishing there because its complement is open and planar
Lebesgue measure has full support. -/
theorem exists_continuous_compact_representative_of_coordinate_compact_support
    (u : WholePlaneWeakW22) {S : Set CoordinatePlane} (hS : IsCompact S)
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      u.value x = 0 ∧ (∀ i, u.first i x = 0) ∧
        ∀ i j, u.second i j x = 0) :
    ∃ v : CoordinatePlane → ℝ, Continuous v ∧ HasCompactSupport v ∧
      tsupport v ⊆ S ∧ u.value =ᵐ[volume] v := by
  obtain ⟨v, hv, hae⟩ :=
    exists_continuous_representative_of_coordinate_compact_support u hS hz
  have hzv : ∀ᵐ x ∂volume, x ∉ S → v x = 0 := by
    filter_upwards [hae, hz] with x hxv hxzero hnot
    exact hxv.symm.trans (hxzero hnot).1
  have hO : IsOpen Sᶜ := hS.isClosed.isOpen_compl
  have hae0 : v =ᵐ[(volume : Measure CoordinatePlane).restrict Sᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae hzv,
      ae_restrict_mem hO.measurableSet] with x hx hxS
    simpa only [Pi.zero_apply] using hx hxS
  have heq : EqOn v 0 Sᶜ :=
    Measure.eqOn_open_of_ae_eq hae0 hO hv.continuousOn continuousOn_const
  have hsupp : Function.support v ⊆ S := by
    intro x hx
    by_contra hxS
    exact hx (by simpa only [Pi.zero_apply] using heq hxS)
  have hcompact : HasCompactSupport v :=
    hS.of_isClosed_subset (isClosed_tsupport v)
      (closure_minimal hsupp hS.isClosed)
  exact ⟨v, hv, hcompact, closure_minimal hsupp hS.isClosed, hae⟩

/-- Once a common compact support is supplied by the localized chart,
the odd carrier feeds directly into the frozen matrix elliptic estimate. -/
theorem sum_norm_standardSecond_le_frozen
    (u : WholePlaneWeakW22) (A : Matrix (Fin 2) (Fin 2) ℝ)
    {K : Set StandardPlane} (hK : IsCompact K)
    (hz : ∀ᵐ y ∂volume, y ∉ K →
      standardValue u y = 0 ∧ (∀ i, standardFirst u i y = 0) ∧
        ∀ i j, standardSecond u i j y = 0)
    (hq0 : ∀ ξ, 0 ≤ FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hell : ∀ ξ, ‖ξ‖ ^ 2 ≤ C₀ * FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ)
    (hainv : (fun ξ : StandardPlane ↦
      (1 + FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ : ℂ)⁻¹).HasTemperateGrowth) :
    (∑ ij : Fin 2 × Fin 2, ‖standardSecond u ij.1 ij.2‖) ≤
      4 * ((2 * Real.pi) ^ 2 * C₀) *
        (‖standardValue u‖ + ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
          ‖FrozenEllipticDistributionH2.frozenReading A
            (fun i j ↦ RealLaplacianH2.complexifyL2 (standardSecond u i j))‖) := by
  exact FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix
    (EuclideanSpace.basisFun (Fin 2) ℝ) A hK (standardValue u)
      (standardFirst u) (standardSecond u) hz
      (standard_weak_second u) hq0 C₀ hC₀ hell hainv

end SteklovLean.WholePlaneWeakW22Elliptic

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.standard_weak_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.standard_weak_second

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.sum_norm_standardSecond_le_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.sum_norm_standardSecond_le_frozen

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.standard_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.standard_zero_ae_outside

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_standard_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_standard_representative

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_representative_of_compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_representative_of_compact_support

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_representative_of_coordinate_compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_representative_of_coordinate_compact_support

/-- info: 'SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_compact_representative_of_coordinate_compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WholePlaneWeakW22Elliptic.exists_continuous_compact_representative_of_coordinate_compact_support
