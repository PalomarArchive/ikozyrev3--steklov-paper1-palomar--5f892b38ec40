module

public import SteklovLean.FullChartCoherentWeakJet
public import SteklovLean.FullChartCoreJet
public import SteklovLean.CompatibleWeakFlux
public import SteklovLean.ImmersionWeakFluxTrace
public import SteklovLean.BoundaryWeakScalarClasses
public import SteklovLean.FullChartInteriorH2Rellich

@[expose] public section

/-! # The localized interior principal part

This file expands the true variable-coefficient principal contraction of the common localized
chart jet.  The second-order term is the cutoff times the original weak flux divergence; every
remaining term contains only the value or first weak derivatives.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartInteriorPrincipalPart

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv FullChartCoherentWeakJet
open CompatibleInteriorCanonicalReadings ImmersionFluxDerivatives
open ImmersionChartFlux

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- All lower-order terms created when the geometric flux matrix contracts the second
derivatives of `ψ u`. -/
def cutoffCommutator
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (z : E) : ℝ :=
  let f := (InvariantWeakW22T.raw I μ b u.1).fn
    ((extChartAt I (C.centres n)).symm z)
  let g := first I μ b F rho δ hE C (C.centres n) u
  (∑ i, ∑ j,
      fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
        (g j z * fderiv ℝ ψ z (b i) + g i z * fderiv ℝ ψ z (b j) +
          f * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) z (b i))) -
    ψ z * ∑ i, ∑ j,
      g j z * fderiv ℝ ((fluxCoeff F b (C.centres n) i j) ∘
        (extChartAt I (C.centres n)).symm) z (b i)

/-- The coefficient multiplying the value reading in the cutoff commutator. -/
def cutoffValueCoeff (z : E) : ℝ :=
  ∑ i, ∑ j,
    fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) z (b i)

/-- The coefficient multiplying the `k`-th first reading after regrouping the commutator. -/
def cutoffFirstCoeff (k : Fin 2) (z : E) : ℝ :=
  (∑ i,
      fluxCoeff F b (C.centres n) i k ((extChartAt I (C.centres n)).symm z) *
        fderiv ℝ ψ z (b i)) +
    (∑ j,
      fluxCoeff F b (C.centres n) k j ((extChartAt I (C.centres n)).symm z) *
        fderiv ℝ ψ z (b j)) -
    ψ z * ∑ i,
      fderiv ℝ ((fluxCoeff F b (C.centres n) i k) ∘
        (extChartAt I (C.centres n)).symm) z (b i)

/-- The sixteen displayed product-rule terms regroup into one value multiplier and two first
multipliers.  This is the form used to build the bounded commutator operator. -/
theorem cutoffCommutator_eq_regrouped
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (z : E) :
    cutoffCommutator I μ b C F rho δ hE n ψ u z =
      cutoffValueCoeff I b C F n ψ z *
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm z) +
      ∑ k, cutoffFirstCoeff I b C F n ψ k z *
        CompatibleInteriorCanonicalReadings.first
          I μ b F rho δ hE C (C.centres n) u k z := by
  simp only [cutoffCommutator, cutoffValueCoeff, cutoffFirstCoeff, Fin.sum_univ_two]
  ring

/-- The regrouped value coefficient is continuous on every compact subset of the honest chart. -/
theorem cutoffValueCoeff_continuousOn
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    ContinuousOn (cutoffValueCoeff I b C F n ψ) K := by
  have hflux (i j : Fin 2) : ContinuousOn
      (fun w ↦ fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm w)) K :=
    (ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i j).continuousOn.mono hKU
  have hd2ψ (i j : Fin 2) : ContinuousOn
      (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) w (b i)) K :=
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply hψ (b j)) (b i)).continuous.continuousOn
  change ContinuousOn (fun z ↦ ∑ i, ∑ j,
    fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) z (b i)) K
  have H :=
    (((hflux 0 0).mul (hd2ψ 0 0)).add ((hflux 0 1).mul (hd2ψ 0 1))).add
      (((hflux 1 0).mul (hd2ψ 1 0)).add ((hflux 1 1).mul (hd2ψ 1 1)))
  apply H.congr
  intro z hz
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

/-- Each regrouped first-order coefficient is continuous on the compact chart patch. -/
theorem cutoffFirstCoeff_continuousOn
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (k : Fin 2) :
    ContinuousOn (cutoffFirstCoeff I b C F n ψ k) K := by
  have hflux (i j : Fin 2) : ContinuousOn
      (fun w ↦ fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm w)) K :=
    (ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i j).continuousOn.mono hKU
  have hdψ (i : Fin 2) : ContinuousOn (fun w ↦ fderiv ℝ ψ w (b i)) K :=
    (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous.continuousOn
  have hdflux (i : Fin 2) : ContinuousOn
      (fun w ↦ fderiv ℝ ((fluxCoeff F b (C.centres n) i k) ∘
        (extChartAt I (C.centres n)).symm) w (b i)) K := by
    have hc := ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i k
    have hd := hc.continuousOn_fderiv_of_isOpen
      (ClosableManifold.isOpen_chartU I (C.centres n)) (by norm_num)
    exact (hd.clm_apply continuousOn_const).mono hKU
  change ContinuousOn (fun z ↦
    (∑ i, fluxCoeff F b (C.centres n) i k ((extChartAt I (C.centres n)).symm z) *
      fderiv ℝ ψ z (b i)) +
    (∑ j, fluxCoeff F b (C.centres n) k j ((extChartAt I (C.centres n)).symm z) *
      fderiv ℝ ψ z (b j)) -
    ψ z * ∑ i, fderiv ℝ ((fluxCoeff F b (C.centres n) i k) ∘
      (extChartAt I (C.centres n)).symm) z (b i)) K
  have H := (((hflux 0 k).mul (hdψ 0)).add ((hflux 1 k).mul (hdψ 1))).add
      (((hflux k 0).mul (hdψ 0)).add ((hflux k 1).mul (hdψ 1))) |>.sub
        (hψ.continuous.continuousOn.mul ((hdflux 0).add (hdflux 1)))
  apply H.congr
  intro z hz
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]

/-- The bounded compact-chart value reader used by the lower-order commutator. -/
def cutoffValueReader
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  (ContinuousLinearMap.fst ℝ
    (Lp ℝ 2 (μ.restrict K))
    (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K))).comp
      (FullChartWeakRestriction.chartReadingsToHaarL2
        I μ b C F rho δ hE hrho hpos n 0 0 hK hKT)

/-- The bounded compact-chart `k`-th first reader used by the lower-order commutator. -/
def cutoffFirstReader
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target) (k : Fin 2) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  (ContinuousLinearMap.fst ℝ
    (Lp ℝ 2 (μ.restrict K)) (Lp ℝ 2 (μ.restrict K))).comp
    ((ContinuousLinearMap.snd ℝ
      (Lp ℝ 2 (μ.restrict K))
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K))).comp
        (FullChartWeakRestriction.chartReadingsToHaarL2
          I μ b C F rho δ hE hrho hpos n k k hK hKT))

/-- The complete cutoff commutator as a bounded operator from the genuine compatible chart
carrier to local `L²`. -/
def cutoffCommutatorOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  ((WeakLocalMultiplier.compactMultiplier hK
      (cutoffValueCoeff_continuousOn I b C F n ψ hψ hKU)).comp
    (cutoffValueReader I μ b C F rho δ hE n hrho hpos hK hKT)) +
  ∑ k, (WeakLocalMultiplier.compactMultiplier hK
      (cutoffFirstCoeff_continuousOn I b C F n ψ hψ hKU k)).comp
    (cutoffFirstReader I μ b C F rho δ hE n hrho hpos hK hKT k)

/-- The bounded commutator operator represents exactly the product-rule commutator almost
everywhere on the compact chart patch. -/
theorem cutoffCommutatorOperator_coe_ae
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    (cutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU u : E → ℝ) =ᵐ[μ.restrict K]
        cutoffCommutator I μ b C F rho δ hE n ψ u := by
  classical
  let valueReader := cutoffValueReader I μ b C F rho δ hE n hrho hpos hK hKT
  let firstReader := cutoffFirstReader I μ b C F rho δ hE n hrho hpos hK hKT
  let valueMul := WeakLocalMultiplier.compactMultiplier (μ := μ) hK
    (cutoffValueCoeff_continuousOn I b C F n ψ hψ hKU)
  let firstMul (k : Fin 2) := WeakLocalMultiplier.compactMultiplier (μ := μ) hK
    (cutoffFirstCoeff_continuousOn I b C F n ψ hψ hKU k)
  have hQ (k : Fin 2) := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n k k hK hKT u
  have hv : (valueReader u : E → ℝ) =ᵐ[μ.restrict K]
      fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm z) := by
    change (((FullChartWeakRestriction.chartReadingsToHaarL2
      I μ b C F rho δ hE hrho hpos n 0 0 hK hKT) u).1 : E → ℝ) =ᵐ[μ.restrict K] _
    exact (hQ 0).mono fun _ h ↦ h.1
  have hg : ∀ᵐ z ∂μ.restrict K, ∀ k,
      firstReader k u z = CompatibleInteriorCanonicalReadings.first
        I μ b F rho δ hE C (C.centres n) u k z := by
    rw [ae_all_iff]
    intro k
    have hc := FullChartCoreJet.stored_eq_canonical
      I μ b C F rho δ hE hrho hpos n u k k
    filter_upwards [hQ k, ae_restrict_of_ae hc,
      ae_restrict_mem hK.measurableSet] with z hq hcz hz
    change (((FullChartWeakRestriction.chartReadingsToHaarL2
      I μ b C F rho δ hE hrho hpos n k k hK hKT) u).2.1 : E → ℝ) z = _
    exact hq.2.1.trans (hcz (hKU hz)).1
  have hvm := WeakLocalMultiplier.compactMultiplier_coe_ae hK
    (cutoffValueCoeff_continuousOn I b C F n ψ hψ hKU) (valueReader u)
  have hfm : ∀ᵐ z ∂μ.restrict K, ∀ k,
      firstMul k (firstReader k u) z =
        cutoffFirstCoeff I b C F n ψ k z * firstReader k u z := by
    rw [ae_all_iff]
    intro k
    exact WeakLocalMultiplier.compactMultiplier_coe_ae hK
      (cutoffFirstCoeff_continuousOn I b C F n ψ hψ hKU k) (firstReader k u)
  have hsum := L2CoefficientFreezing.coeFn_finset_sum_ae (μ := μ.restrict K)
    Finset.univ (fun k : Fin 2 ↦ firstMul k (firstReader k u))
  have hadd := Lp.coeFn_add (valueMul (valueReader u))
    (∑ k, firstMul k (firstReader k u))
  filter_upwards [hadd, hsum, hvm, hfm, hv, hg] with z ha hs hmv hmf hvz hgz
  rw [cutoffCommutator_eq_regrouped]
  change (valueMul (valueReader u) + ∑ k, firstMul k (firstReader k u) :
    Lp ℝ 2 (μ.restrict K)) z = _
  rw [ha]
  change (valueMul (valueReader u) : E → ℝ) z +
    ((∑ k, firstMul k (firstReader k u) : Lp ℝ 2 (μ.restrict K)) : E → ℝ) z = _
  rw [hs, hmv, hvz]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hmf k, hgz k]

/-- The bounded lower-order commutator on the quadratic Hilbert carrier used by the Fourier
argument.  It is obtained through the canonical equivalence with the auxiliary completion. -/
def completedCutoffCommutatorOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  (cutoffCommutatorOperator I μ b C F rho δ hE n ψ
    hrho hpos hK hKT hψ hKU).fromCompletion.comp
      (CompatibleQuadraticHilbert.equiv
        I μ b F rho δ hE (C.fullAtlas I)).toContinuousLinearMap

/-- Completion preserves the exact commutator operator on every original weak element. -/
theorem completedCutoffCommutatorOperator_ofRaw
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) =
      cutoffCommutatorOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ hKU u := by
  rw [completedCutoffCommutatorOperator, ContinuousLinearMap.comp_apply]
  change (cutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU).fromCompletion
    (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I)
      (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u)) = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw,
    ContinuousLinearMap.fromCompletion_apply_coe]

/-- On original representatives, the completed operator still has the exact geometric
commutator as its almost-everywhere representative. -/
theorem completedCutoffCommutatorOperator_coe_ae_ofRaw
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    (completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) : E → ℝ)
      =ᵐ[μ.restrict K] cutoffCommutator I μ b C F rho δ hE n ψ u := by
  rw [completedCutoffCommutatorOperator_ofRaw]
  exact cutoffCommutatorOperator_coe_ae I μ b C F rho δ hE n ψ
    hrho hpos hK hKT hψ hKU u

/-- Zero extension followed by the exact affine Haar transport turns the completed commutator
into a bounded operator on the standard Fourier plane. -/
def standardCompletedCutoffCommutatorOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ hKU))

/-- On original representatives the bounded standard-plane operator is exactly the transported
zero extension of the geometric commutator. -/
theorem standardCompletedCutoffCommutatorOperator_coe_ae_ofRaw
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    (standardCompletedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) :
          FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
      K.indicator (cutoffCommutator I μ b C F rho δ hE n ψ u) ∘
        (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm := by
  have hlocal := completedCutoffCommutatorOperator_coe_ae_ofRaw
    I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU u
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ hK.measurableSet
    (completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u)) hlocal
  have htransport := AffineHaarWeakTransport.transportL2_coe_ae μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
      (RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet
        (completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
          hrho hpos hK hKT hψ hKU
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u))) hzero
  rw [standardCompletedCutoffCommutatorOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [htransport] with y hy
  change (AffineHaarWeakTransport.transportL2 μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
        (RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet
          (completedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
            hrho hpos hK hKT hψ hKU
              (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE
                (C.fullAtlas I) u))) : FullChartInteriorH2Rellich.Plane → ℝ) y = _
  rw [hy]
  simp only [Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply, sub_zero]

/-- The compact chart coefficient multiplying the completed intrinsic Laplacian. -/
def laplacianCutoffCoeff (w : E) : ℝ :=
  ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w)

/-- The cutoff-area coefficient is continuous on the compact chart patch. -/
theorem laplacianCutoffCoeff_continuousOn
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    ContinuousOn (laplacianCutoffCoeff I b C F n ψ) K := by
  let S := (extChartAt I (C.centres n)).symm '' K
  have hsym : ContinuousOn (fun w ↦ (extChartAt I (C.centres n)).symm w) K :=
    (continuousOn_extChartAt_symm (C.centres n)).mono hKT
  have hsource : S ⊆ (chartAt H (C.centres n)).source := by
    rintro _ ⟨w, hw, rfl⟩
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres n)).map_target (hKT hw)
  have hareaM : ContinuousOn (area F b (C.centres n)) S := fun p hp ↦
    (ImmersionChartFlux.contMDiffAt_area F b (C.centres n) p
      (hsource hp)).continuousAt.continuousWithinAt
  have harea : ContinuousOn
      (fun w ↦ area F b (C.centres n) ((extChartAt I (C.centres n)).symm w)) K :=
    hareaM.comp hsym (mapsTo_image _ _)
  exact hψ.continuous.continuousOn.mul harea

/-- The completed intrinsic Laplacian pulled back to the compact Haar chart, as a bounded
operator on the quadratic Hilbert carrier. -/
def completedLaplacianChartReader
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  let S := (extChartAt I (C.centres n)).symm '' K
  let restrictLaplacian :
      Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
        Lp ℝ 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using
        (Measure.restrict_le_self :
          (MS.mu0 I μ b rho (δ + 2)).restrict S ≤ MS.mu0 I μ b rho (δ + 2)))
  (CompactChartL2Transport.chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos
      (2 * (δ + 2)) hK hKT).comp
    (restrictLaplacian.comp
      ((CompatibleWeakLaplacian.completedLaplacianToW02
        I μ b F rho δ hE (C.fullAtlas I)).comp
          (CompatibleQuadraticHilbert.equiv
            I μ b F rho δ hE (C.fullAtlas I)).toContinuousLinearMap))

/-- The bounded chart reader has the expected pullback representative. -/
theorem completedLaplacianChartReader_coe_ae
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    (completedLaplacianChartReader I μ b C F rho δ hE n
      hrho hpos hK hKT x : E → ℝ) =ᵐ[μ.restrict K]
      fun w ↦
        ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
          CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE (C.fullAtlas I)
              (CompatibleQuadraticHilbert.equiv
                I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
          ((extChartAt I (C.centres n)).symm w) := by
  let S := (extChartAt I (C.centres n)).symm '' K
  let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
    CompatibleWeakLaplacian.completedLaplacianToW02
      I μ b F rho δ hE (C.fullAtlas I)
        (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I) x)
  let hlap : MemLp (lap : M → ℝ) 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    (Lp.memLp lap).restrict S
  let restrictLaplacian :
      Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
        Lp ℝ 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using
        (Measure.restrict_le_self :
          (MS.mu0 I μ b rho (δ + 2)).restrict S ≤ MS.mu0 I μ b rho (δ + 2)))
  have hr : restrictLaplacian lap = hlap.toLp (lap : M → ℝ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa only [one_smul] using
          (Measure.restrict_le_self :
            (MS.mu0 I μ b rho (δ + 2)).restrict S ≤ MS.mu0 I μ b rho (δ + 2))) lap,
      hlap.coeFn_toLp] with p hp hplap
    exact hp.trans hplap.symm
  have hc := CompactChartL2Transport.chartLpToHaarL2_toLp_coe_ae
    I μ b (C.centres n) hrho hpos (2 * (δ + 2)) hK hKT hlap
  have hop : completedLaplacianChartReader I μ b C F rho δ hE n
        hrho hpos hK hKT x =
      CompactChartL2Transport.chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos
        (2 * (δ + 2)) hK hKT (hlap.toLp (lap : M → ℝ)) := by
    unfold completedLaplacianChartReader
    exact congrArg
      (CompactChartL2Transport.chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos
        (2 * (δ + 2)) hK hKT) hr
  rw [hop]
  simpa only [lap] using hc

/-- Multiplication by the cutoff-area coefficient turns the completed intrinsic Laplacian
reader into a bounded operator on the compact chart patch. -/
def completedLaplacianCutoffOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (μ.restrict K) :=
  (WeakLocalMultiplier.compactMultiplier (μ := μ) hK
      (laplacianCutoffCoeff_continuousOn I b C F n ψ hKT hψ)).comp
    (completedLaplacianChartReader I μ b C F rho δ hE n hrho hpos hK hKT)

/-- The bounded cutoff-Laplacian operator has exactly the geometric product as its local
representative. -/
theorem completedLaplacianCutoffOperator_coe_ae
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    (completedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ x : E → ℝ) =ᵐ[μ.restrict K]
      fun w ↦ laplacianCutoffCoeff I b C F n ψ w *
        ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
          CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE (C.fullAtlas I)
              (CompatibleQuadraticHilbert.equiv
                I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
          ((extChartAt I (C.centres n)).symm w) := by
  let reader := completedLaplacianChartReader I μ b C F rho δ hE n
    hrho hpos hK hKT
  have hm := WeakLocalMultiplier.compactMultiplier_coe_ae (μ := μ) hK
    (laplacianCutoffCoeff_continuousOn I b C F n ψ hKT hψ) (reader x)
  have hr := completedLaplacianChartReader_coe_ae
    I μ b C F rho δ hE n hrho hpos hK hKT x
  rw [completedLaplacianCutoffOperator, ContinuousLinearMap.comp_apply]
  filter_upwards [hm, hr] with w hmw hrw
  rw [hmw, hrw]

/-- Zero extension and affine Haar transport place the cutoff-Laplacian summand in the
standard Fourier plane by one bounded operator. -/
def standardCompletedLaplacianCutoffOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (completedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ))

/-- Everything in the localized Laplacian summand after the global completed intrinsic
Laplacian has been evaluated.  Naming this postprocessor makes the dependence of the local
right-hand side on the global Laplacian norm explicit. -/
def standardLaplacianCutoffPostOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  let S := (extChartAt I (C.centres n)).symm '' K
  let restrictLaplacian :
      Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) →L[ℝ]
        Lp ℝ 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using
        (Measure.restrict_le_self :
          (MS.mu0 I μ b rho (δ + 2)).restrict S ≤ MS.mu0 I μ b rho (δ + 2)))
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      ((WeakLocalMultiplier.compactMultiplier (μ := μ) hK
        (laplacianCutoffCoeff_continuousOn I b C F n ψ hKT hψ)).comp
          ((CompactChartL2Transport.chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos
            (2 * (δ + 2)) hK hKT).comp restrictLaplacian)))

/-- The standard-plane cutoff-Laplacian is exactly a bounded postprocessing of the one global
completed intrinsic Laplacian. -/
theorem standardCompletedLaplacianCutoffOperator_eq_post_comp
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    standardCompletedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ =
      (standardLaplacianCutoffPostOperator I μ b C F rho δ n ψ
        hrho hpos hK hKT hψ).comp
        ((CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE (C.fullAtlas I)).comp
            (CompatibleQuadraticHilbert.equiv
              I μ b F rho δ hE (C.fullAtlas I)).toContinuousLinearMap) := by
  rfl

/-- Consequently the localized principal Laplacian term is bounded by the norm of the global
completed Laplacian, with a constant depending only on the fixed patch. -/
theorem norm_standardCompletedLaplacianCutoffOperator_le
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    ‖standardCompletedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
        hrho hpos hK hKT hψ x‖ ≤
      ‖standardLaplacianCutoffPostOperator I μ b C F rho δ n ψ
        hrho hpos hK hKT hψ‖ *
        ‖CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE (C.fullAtlas I)
            (CompatibleQuadraticHilbert.equiv
              I μ b F rho δ hE (C.fullAtlas I) x)‖ := by
  rw [standardCompletedLaplacianCutoffOperator_eq_post_comp]
  change ‖standardLaplacianCutoffPostOperator I μ b C F rho δ n ψ
      hrho hpos hK hKT hψ
        (CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE (C.fullAtlas I)
            (CompatibleQuadraticHilbert.equiv
              I μ b F rho δ hE (C.fullAtlas I) x))‖ ≤ _
  exact (standardLaplacianCutoffPostOperator I μ b C F rho δ n ψ
    hrho hpos hK hKT hψ).le_opNorm _

/-- The standard-plane cutoff-Laplacian operator retains its exact pointwise representative. -/
theorem standardCompletedLaplacianCutoffOperator_coe_ae
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    (standardCompletedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ x : FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
      K.indicator (fun w ↦ laplacianCutoffCoeff I b C F n ψ w *
        ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
          CompatibleWeakLaplacian.completedLaplacianToW02
            I μ b F rho δ hE (C.fullAtlas I)
              (CompatibleQuadraticHilbert.equiv
                I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
          ((extChartAt I (C.centres n)).symm w)) ∘
        (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm := by
  have hlocal := completedLaplacianCutoffOperator_coe_ae
    I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ x
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ hK.measurableSet
    (completedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ x) hlocal
  have htransport := AffineHaarWeakTransport.transportL2_coe_ae μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
      (RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet
        (completedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
          hrho hpos hK hKT hψ x)) hzero
  rw [standardCompletedLaplacianCutoffOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [htransport] with y hy
  change (AffineHaarWeakTransport.transportL2 μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
        (RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet
          (completedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
            hrho hpos hK hKT hψ x)) : FullChartInteriorH2Rellich.Plane → ℝ) y = _
  rw [hy]
  simp only [Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply, sub_zero]

/-- The entire transported right-hand side of the localized principal identity is one bounded
operator on the quadratic Hilbert carrier. -/
def standardCompletedPrincipalRhsOperator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  standardCompletedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ +
    standardCompletedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU

/-- On every original weak representative, the single bounded right-hand-side operator is
the transported cutoff-area Laplacian plus the exact geometric commutator. -/
theorem standardCompletedPrincipalRhsOperator_coe_ae_ofRaw
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    (standardCompletedPrincipalRhsOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) :
          FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
      K.indicator (fun w ↦
        ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
          ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02
              I μ b F rho δ hE (C.fullAtlas I)
                (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I)
                  (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE
                    (C.fullAtlas I) u))) : M → ℝ)
            ((extChartAt I (C.centres n)).symm w) +
          cutoffCommutator I μ b C F rho δ hE n ψ u w) ∘
        (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm := by
  have hl := standardCompletedLaplacianCutoffOperator_coe_ae
    I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ
      (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u)
  have hc := standardCompletedCutoffCommutatorOperator_coe_ae_ofRaw
    I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU u
  have ha := Lp.coeFn_add
    (standardCompletedLaplacianCutoffOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u))
    (standardCompletedCutoffCommutatorOperator I μ b C F rho δ hE n ψ
      hrho hpos hK hKT hψ hKU
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u))
  rw [standardCompletedPrincipalRhsOperator, add_apply]
  filter_upwards [ha, hl, hc] with y hay hly hcy
  rw [hay]
  simp only [Pi.add_apply]
  rw [hly, hcy]
  simp only [Function.comp_apply, laplacianCutoffCoeff]
  by_cases hy : (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm y ∈ K
  · simp only [indicator_of_mem hy]
  · simp [Set.indicator, hy]

/-- The explicit cutoff commutator is genuinely L² on the compact chart patch.  Its proof uses
only the value and first weak readings; no second derivative enters this lower-order term. -/
theorem cutoffCommutator_memLp
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    MemLp (cutoffCommutator I μ b C F rho δ hE n ψ u) 2 (μ.restrict K) := by
  let f : E → ℝ := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
    ((extChartAt I (C.centres n)).symm z)
  let g : Fin 2 → E → ℝ :=
    CompatibleInteriorCanonicalReadings.first I μ b F rho δ hE C (C.centres n) u
  let Q (i : Fin 2) := FullChartWeakRestriction.chartReadingsToHaarL2
    I μ b C F rho δ hE hrho hpos n i i hK hKT u
  have hQ (i : Fin 2) := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n i i hK hKT u
  have hf : MemLp f 2 (μ.restrict K) :=
    MeasureTheory.MemLp.ae_eq ((hQ 0).mono fun _ h ↦ h.1) (Lp.memLp (Q 0).1)
  have hg (i : Fin 2) : MemLp (g i) 2 (μ.restrict K) := by
    have hc := FullChartCoreJet.stored_eq_canonical
      I μ b C F rho δ hE hrho hpos n u i i
    have heq : ((Q i).2.1 : E → ℝ) =ᵐ[μ.restrict K] g i := by
      filter_upwards [hQ i, ae_restrict_of_ae hc,
        ae_restrict_mem hK.measurableSet] with w hq hcw hw
      exact hq.2.1.trans (hcw (hKU hw)).1
    exact MeasureTheory.MemLp.ae_eq heq (Lp.memLp (Q i).2.1)
  have hflux (i j : Fin 2) : ContinuousOn
      (fun w ↦ fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm w)) K :=
    (ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i j).continuousOn.mono hKU
  have hdψ (i : Fin 2) : Continuous
      (fun w ↦ fderiv ℝ ψ w (b i)) :=
    (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous
  have hd2ψ (i j : Fin 2) : Continuous
      (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) w (b i)) :=
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply hψ (b j)) (b i)).continuous
  have hdflux (i j : Fin 2) : ContinuousOn
      (fun w ↦ fderiv ℝ ((fluxCoeff F b (C.centres n) i j) ∘
        (extChartAt I (C.centres n)).symm) w (b i)) K := by
    have hc := ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i j
    have hd := hc.continuousOn_fderiv_of_isOpen
      (ClosableManifold.isOpen_chartU I (C.centres n)) (by norm_num)
    exact (hd.clm_apply continuousOn_const).mono hKU
  let term (i j : Fin 2) : E → ℝ := fun w ↦
    fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm w) *
          fderiv ℝ ψ w (b i) * g j w +
      fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm w) *
          fderiv ℝ ψ w (b j) * g i w +
      fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm w) *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b j)) w (b i) * f w -
      ψ w * fderiv ℝ ((fluxCoeff F b (C.centres n) i j) ∘
          (extChartAt I (C.centres n)).symm) w (b i) * g j w
  have hterm (i j : Fin 2) : MemLp (term i j) 2 (μ.restrict K) := by
    have h1 := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      (hg j) hK ((hflux i j).mul (hdψ i).continuousOn)
    have h2 := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      (hg i) hK ((hflux i j).mul (hdψ j).continuousOn)
    have h3 := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      hf hK ((hflux i j).mul (hd2ψ i j).continuousOn)
    have h4 := WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
      (hg j) hK (hψ.continuous.continuousOn.mul (hdflux i j))
    exact ((h1.add h2).add h3).sub h4
  have hsum := (((hterm 0 0).add (hterm 0 1)).add (hterm 1 0)).add (hterm 1 1)
  convert hsum using 1
  ext w
  simp only [cutoffCommutator, term, f, g, Fin.sum_univ_two, Pi.add_apply]
  ring

/-- The zero extension of the lower-order commutator has an actual standard-plane L² class under
the same affine Haar transport as the weak Hessian. -/
theorem exists_standard_cutoffCommutator
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ∃ q : Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane),
      (q : FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
        K.indicator (cutoffCommutator I μ b C F rho δ hE n ψ u) ∘
          (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm := by
  have hm := cutoffCommutator_memLp I μ b C F rho δ hE n ψ
    hrho hpos hK hKT hψ hKU u
  have hi : MemLp (K.indicator (cutoffCommutator I μ b C F rho δ hE n ψ u)) 2 μ :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hm
  let source : Lp ℝ 2 μ := hi.toLp
    (K.indicator (cutoffCommutator I μ b C F rho δ hE n ψ u))
  let q := AffineHaarWeakTransport.transportL2 μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 source
  refine ⟨q, ?_⟩
  have H := AffineHaarWeakTransport.transportL2_coe_ae μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 source hi.coeFn_toLp
  filter_upwards [H] with y hy
  simpa [q, Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply] using hy

/-- Cutoff times area times the completed intrinsic Laplacian is L² on the same compact chart
patch.  This is the second summand in the transported principal identity. -/
theorem completed_laplacian_cutoff_memLp
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    let gMetric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨gMetric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨gMetric.inner, gMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I),
      MemLp (fun w ↦
        ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
          ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            CompatibleWeakLaplacian.completedLaplacianToW02
              I μ b F rho δ hE (C.fullAtlas I)
                (CompatibleQuadraticHilbert.equiv
                  I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
            ((extChartAt I (C.centres n)).symm w)) 2 (μ.restrict K) := by
  intro gMetric instMetric instContinuous x
  let lap : Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) :=
    CompatibleWeakLaplacian.completedLaplacianToW02
      I μ b F rho δ hE (C.fullAtlas I)
        (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I) x)
  let S := (extChartAt I (C.centres n)).symm '' K
  have hlap : MemLp (lap : M → ℝ) 2 ((MS.mu0 I μ b rho (δ + 2)).restrict S) :=
    (Lp.memLp lap).restrict S
  have hpull : MemLp (fun w ↦ (lap : M → ℝ)
      ((extChartAt I (C.centres n)).symm w)) 2 (μ.restrict K) := by
    exact CompactChartL2Transport.memLp_comp_symm_of_compactWeighted_memLp
      I μ b (C.centres n) hrho hpos (2 * (δ + 2)) hK hKT hlap
  have hsym : ContinuousOn (fun w ↦ (extChartAt I (C.centres n)).symm w) K :=
    (continuousOn_extChartAt_symm (C.centres n)).mono hKT
  have hsource : S ⊆ (chartAt H (C.centres n)).source := by
    rintro _ ⟨w, hw, rfl⟩
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres n)).map_target (hKT hw)
  have hareaM : ContinuousOn (area F b (C.centres n)) S := fun p hp ↦
    (ImmersionChartFlux.contMDiffAt_area F b (C.centres n) p
      (hsource hp)).continuousAt.continuousWithinAt
  have harea : ContinuousOn
      (fun w ↦ area F b (C.centres n) ((extChartAt I (C.centres n)).symm w)) K :=
    hareaM.comp hsym (mapsTo_image _ _)
  exact WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hpull hK
    (hψ.continuous.continuousOn.mul harea)

/-- The compactly supported completed-Laplacian summand has its exact L² representative on the
standard plane. -/
theorem exists_standard_laplacian_cutoff
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I (C.centres n)).target)
    (hψ : ContDiff ℝ ∞ ψ) :
    let gMetric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨gMetric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨gMetric.inner, gMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I),
      ∃ q : Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane),
        (q : FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
          K.indicator (fun w ↦
            ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
              ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
                CompatibleWeakLaplacian.completedLaplacianToW02
                  I μ b F rho δ hE (C.fullAtlas I)
                    (CompatibleQuadraticHilbert.equiv
                      I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
                ((extChartAt I (C.centres n)).symm w)) ∘
            (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm := by
  intro gMetric instMetric instContinuous x
  have hm := completed_laplacian_cutoff_memLp I μ b C F rho δ hE n ψ
    hrho hpos hK hKT hψ x
  let sourceFunction : E → ℝ := fun w ↦
    ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
      ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
        CompatibleWeakLaplacian.completedLaplacianToW02
          I μ b F rho δ hE (C.fullAtlas I)
            (CompatibleQuadraticHilbert.equiv
              I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
        ((extChartAt I (C.centres n)).symm w)
  have hi : MemLp (K.indicator sourceFunction) 2 μ :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hm
  let source : Lp ℝ 2 μ := hi.toLp (K.indicator sourceFunction)
  let q := AffineHaarWeakTransport.transportL2 μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 source
  refine ⟨q, ?_⟩
  have H := AffineHaarWeakTransport.transportL2_coe_ae μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 source hi.coeFn_toLp
  filter_upwards [H] with y hy
  simpa [q, sourceFunction, Function.comp_apply,
    AffineHaarWeakTransport.affine_symm_apply] using hy

/-- The variable principal contraction of the common localized jet equals cutoff times the
original weak flux divergence plus the explicit value/gradient commutator.  The equality holds
simultaneously for one genuine representative and all four ordered second slots. -/
theorem principal_eq_cutoff_fluxDerivative_add_commutator
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    ∀ᵐ z ∂μ, z ∈ K → z ∈ ClosableManifold.chartU I (C.centres n) →
      (∑ i, ∑ j,
        fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
          v.2.2 j i z) =
        ψ z * (∑ i, CompatibleWeakFlux.fluxDerivative
          I μ b F rho δ hE C (C.centres n) u i z) +
          cutoffCommutator I μ b C F rho δ hE n ψ u z := by
  let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
    (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hj := coherentJet_coe_ae I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ u
  have hc : ∀ᵐ z ∂μ, ∀ i j : Fin 2,
      z ∈ ClosableManifold.chartU I (C.centres n) →
      gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z =
          first I μ b F rho δ hE C (C.centres n) u i z ∧
      rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z =
          second I μ b F rho δ hE C (C.centres n) u i j z := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact FullChartCoreJet.stored_eq_canonical I μ b C F rho δ hE hrho hpos n u i j
  filter_upwards [hj, hc] with z hz hc zK zU
  have hs (i j : Fin 2) :
      v.2.2 i j z =
        ψ z * second I μ b F rho δ hE C (C.centres n) u i j z +
          first I μ b F rho δ hE C (C.centres n) u i z * fderiv ℝ ψ z (b j) +
          first I μ b F rho δ hE C (C.centres n) u j z * fderiv ℝ ψ z (b i) +
          (InvariantWeakW22T.raw I μ b u.1).fn
              ((extChartAt I (C.centres n)).symm z) *
            fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j) := by
    rw [(hz.2.2 i j), indicator_of_mem zK, (hc i j zU).1,
      (hc j i zU).1, (hc i j zU).2]
  simp only [Fin.sum_univ_two]
  rw [hs 0 0, hs 1 0, hs 0 1, hs 1 1]
  simp only [CompatibleWeakFlux.fluxDerivative, cutoffCommutator, Fin.sum_univ_two]
  ring

/-- With the genuine induced metric installed, the divergence term in the localized principal
identity is the original area density times the intrinsic weak Hessian trace. -/
theorem principal_eq_cutoff_area_trace_add_commutator :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
      let v := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
      ∀ᵐ z ∂μ, z ∈ K → z ∈ ClosableManifold.chartU I (C.centres n) →
        (∑ i, ∑ j,
          fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
            v.2.2 j i z) =
          ψ z * area F b (C.centres n) ((extChartAt I (C.centres n)).symm z) *
            IntrinsicHessianTrace.weakIntrinsicHessianTrace I (C.fullAtlas I)
              (InvariantWeakW22T.raw I μ b u.1)
                ((extChartAt I (C.centres n)).symm z) +
            cutoffCommutator I μ b C F rho δ hE n ψ u z := by
  intro g instMetric instContinuous u
  have H := principal_eq_cutoff_fluxDerivative_add_commutator
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ u
  filter_upwards [H] with z hz zK zU
  rw [hz zK zU,
    ImmersionWeakFluxTrace.sum_fluxDerivative_eq_area_trace
      I F b μ rho δ hE C (C.centres n) zU u]
  ring

/-- Every completed compatible input has one genuine representative for which the localized
variable principal part is cutoff times the unchanged completed Laplacian, with the same
explicit lower-order commutator. -/
theorem completed_principal_eq :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let jet := coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
    let lap := CompatibleWeakLaplacian.completedLaplacianToW02
      I μ b F rho δ hE (C.fullAtlas I)
    ∀ x : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE),
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) = x ∧
        ∀ᵐ z ∂μ, z ∈ K → z ∈ ClosableManifold.chartU I (C.centres n) →
          (∑ i, ∑ j,
            fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm z) *
              (jet x).2.2 j i z) =
            ψ z * area F b (C.centres n) ((extChartAt I (C.centres n)).symm z) *
              ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from lap x) : M → ℝ)
                ((extChartAt I (C.centres n)).symm z) +
              cutoffCommutator I μ b C F rho δ hE n ψ u z := by
  intro g instMetric instContinuous jet lap x
  obtain ⟨u, hu⟩ := CompatibleWeakLaplacian.exists_representative
    I μ b F rho δ hE hrho hpos (C.fullAtlas I) x
  refine ⟨u, hu, ?_⟩
  subst x
  have hp := principal_eq_cutoff_area_trace_add_commutator
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ u
  have hlapRaw := CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae
    I μ b F rho δ hE (C.fullAtlas I) u
  have hlap := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted
    I μ b (C.centres n) hrho.measurable hpos (2 * (δ + 2)) hlapRaw
  filter_upwards [hp, hlap] with z hz hl zK zU
  rw [hz zK zU, hl (hKT zK)]

/-- On the quadratic Hilbert carrier used by the Fourier estimate, the standard-plane
variable principal part is exactly the compactly supported pullback of cutoff times the
completed intrinsic Laplacian plus the explicit first-order commutator. -/
theorem completed_standard_principal_eq
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let lap := CompatibleWeakLaplacian.completedLaplacianToW02
      I μ b F rho δ hE (C.fullAtlas I)
    ∀ x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I),
      ∃ u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE,
        CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u = x ∧
        ∀ᵐ y ∂(volume : Measure FullChartInteriorH2Rellich.Plane),
          (∑ i, ∑ j,
            FullChartInteriorH2Rellich.standardFluxCoeff I b C F n (K := K) z i j y *
              FullChartInteriorH2Rellich.second I μ b C F rho δ hE hrho hpos
                n hK hKT ψ hψ i j x y) =
          K.indicator (fun w ↦
            ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
              ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
                lap (CompatibleQuadraticHilbert.equiv
                  I μ b F rho δ hE (C.fullAtlas I) x)) : M → ℝ)
                  ((extChartAt I (C.centres n)).symm w) +
              cutoffCommutator I μ b C F rho δ hE n ψ u w)
            ((FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm y) := by
  intro g instMetric instContinuous lap x
  obtain ⟨u, hu⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE (C.fullAtlas I) hrho hpos x
  refine ⟨u, hu, ?_⟩
  subst x
  have ht := FullChartInteriorH2Rellich.standard_principal_coe_ae_ofRaw
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hKU z hz u
  have hp := principal_eq_cutoff_area_trace_add_commutator
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ u
  have hlapRaw := CompatibleWeakLaplacian.completedLaplacianToW02_coe_ae
    I μ b F rho δ hE (C.fullAtlas I) u
  have hlap := BoundaryWeakScalarClasses.ae_chart_of_ae_weighted
    I μ b (C.centres n) hrho.measurable hpos (2 * (δ + 2)) hlapRaw
  have hsource : ∀ᵐ w ∂μ, w ∈ K →
      (∑ i, ∑ j,
        fluxCoeff F b (C.centres n) i j ((extChartAt I (C.centres n)).symm w) *
          (coherentJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
            (u : UniformSpace.Completion
              (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 j i w) =
        ψ w * area F b (C.centres n) ((extChartAt I (C.centres n)).symm w) *
          ((show Lp ℝ 2 (MS.mu0 I μ b rho (δ + 2)) from
            lap (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE
              (C.fullAtlas I)
                (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE
                  (C.fullAtlas I) u))) : M → ℝ)
              ((extChartAt I (C.centres n)).symm w) +
            cutoffCommutator I μ b C F rho δ hE n ψ u w := by
    filter_upwards [hp, hlap] with w hpw hlw
    intro hw
    rw [hpw hw (hKU hw), CompatibleQuadraticHilbert.equiv_ofRaw, hlw (hKT hw)]
  have htarget := FullChartAffineCoreJet.ae_inverse μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 hsource
  filter_upwards [ht, htarget] with y hty hy
  rw [hty]
  by_cases hw : (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm y ∈ K
  · rw [indicator_of_mem hw, indicator_of_mem hw]
    have hw' :
        (AffineHaarWeakTransport.affine
          (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).symm y ∈ K := by
      simpa [AffineHaarWeakTransport.affine_symm_apply] using hw
    simpa [AffineHaarWeakTransport.affine_symm_apply] using hy hw'
  · rw [indicator_of_notMem hw, indicator_of_notMem hw]

set_option maxHeartbeats 1000000 in
/-- The standard-plane variable principal contraction is represented by the single bounded
right-hand-side operator, for every element of the quadratic Hilbert completion. -/
theorem completed_standard_principal_eq_operator
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I),
      ∀ᵐ y ∂(volume : Measure FullChartInteriorH2Rellich.Plane),
        (∑ ij : Fin 2 × Fin 2,
          FullChartInteriorH2Rellich.standardFluxCoeff I b C F n (K := K) z ij.1 ij.2 y *
            FullChartInteriorH2Rellich.second I μ b C F rho δ hE hrho hpos
              n hK hKT ψ hψ ij.1 ij.2 x y) =
          (standardCompletedPrincipalRhsOperator I μ b C F rho δ hE n ψ
            hrho hpos hK hKT hψ hKU x : FullChartInteriorH2Rellich.Plane → ℝ) y := by
  intro g instMetric instContinuous x
  obtain ⟨u, hu, hp⟩ := completed_standard_principal_eq
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hKU z hz x
  subst x
  have hr := standardCompletedPrincipalRhsOperator_coe_ae_ofRaw
    I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU u
  filter_upwards [hp, hr] with y hpy hry
  rw [Fintype.sum_prod_type]
  exact hpy.trans hry.symm

/-- The L² class constructed from the variable coefficient contraction is definitionally
identified with the bounded geometric right-hand-side operator. -/
theorem variablePrincipalPart_eq_operator
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I))
      (principal : Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane)),
      ((principal : FullChartInteriorH2Rellich.Plane → ℝ) =ᵐ[volume]
        fun y ↦ ∑ ij : Fin 2 × Fin 2,
          FullChartInteriorH2Rellich.standardFluxCoeff I b C F n (K := K) z ij.1 ij.2 y *
            FullChartInteriorH2Rellich.second I μ b C F rho δ hE hrho hpos
              n hK hKT ψ hψ ij.1 ij.2 x y) →
        principal = standardCompletedPrincipalRhsOperator I μ b C F rho δ hE n ψ
          hrho hpos hK hKT hψ hKU x := by
  intro g instMetric instContinuous x principal hprincipal
  apply Lp.ext
  filter_upwards [hprincipal,
    completed_standard_principal_eq_operator I μ b C F rho δ hE hrho hpos n
      hK hKT ψ hψ hKU z hz x] with y hp ho
  exact hp.trans ho

/-- Quantitative coefficient freezing now compares the bounded geometric right-hand side,
rather than an existentially chosen L² representative, with the frozen contraction. -/
theorem exists_rhsOperator_freezing
    (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r) :
    let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I),
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧
      ‖standardCompletedPrincipalRhsOperator I μ b C F rho δ hE n ψ
          hrho hpos hK hKT hψ hKU x -
        L2CoefficientFreezing.frozenRealReading
          (FullChartInteriorH2Rellich.frozenFluxMatrix I b C F n z)
          (FullChartInteriorH2Rellich.second I μ b C F rho δ hE hrho hpos
            n hK hKT ψ hψ · · x)‖ ≤
        (L * r) * ∑ ij : Fin 2 × Fin 2,
          ‖FullChartInteriorH2Rellich.second I μ b C F rho δ hE hrho hpos
            n hK hKT ψ hψ ij.1 ij.2 x‖ := by
  intro g instMetric instContinuous x
  obtain ⟨L, hL, hLr, principal, hp, hbound⟩ :=
    FullChartInteriorH2Rellich.exists_variablePrincipalPart_freezing
      I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hK hconv hKU
        z hz r hKr x
  have heq := variablePrincipalPart_eq_operator
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hKU z hz x principal hp
  refine ⟨L, hL, hLr, ?_⟩
  rwa [heq] at hbound

end SteklovLean.FullChartInteriorPrincipalPart

section AxiomCheck

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completed_standard_principal_eq_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completed_standard_principal_eq_operator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.variablePrincipalPart_eq_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.variablePrincipalPart_eq_operator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.exists_rhsOperator_freezing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.exists_rhsOperator_freezing

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.laplacianCutoffCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.laplacianCutoffCoeff

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.laplacianCutoffCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.laplacianCutoffCoeff_continuousOn

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianChartReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianChartReader

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianChartReader_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianChartReader_coe_ae

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianCutoffOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianCutoffOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianCutoffOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedLaplacianCutoffOperator_coe_ae

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator_coe_ae

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedPrincipalRhsOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedPrincipalRhsOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedPrincipalRhsOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedPrincipalRhsOperator_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffValueCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffValueCoeff

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstCoeff

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator_eq_regrouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator_eq_regrouped

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffValueCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffValueCoeff_continuousOn

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstCoeff_continuousOn

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffValueReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffValueReader

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffFirstReader

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutatorOperator_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutatorOperator_coe_ae

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator_ofRaw

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardLaplacianCutoffPostOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardLaplacianCutoffPostOperator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator_eq_post_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.standardCompletedLaplacianCutoffOperator_eq_post_comp

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.norm_standardCompletedLaplacianCutoffOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.norm_standardCompletedLaplacianCutoffOperator_le

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.cutoffCommutator_memLp

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.exists_standard_cutoffCommutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.exists_standard_cutoffCommutator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completed_laplacian_cutoff_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completed_laplacian_cutoff_memLp

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.exists_standard_laplacian_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.exists_standard_laplacian_cutoff

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.principal_eq_cutoff_fluxDerivative_add_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.principal_eq_cutoff_fluxDerivative_add_commutator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.principal_eq_cutoff_area_trace_add_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.principal_eq_cutoff_area_trace_add_commutator

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completed_principal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completed_principal_eq

/-- info: 'SteklovLean.FullChartInteriorPrincipalPart.completed_standard_principal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPrincipalPart.completed_standard_principal_eq

end AxiomCheck
