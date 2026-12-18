module

public import SteklovLean.FullChartInteriorPrincipalPart
public import SteklovLean.InvariantWeakW22CompactW12Restriction

@[expose] public section

/-! # Compact-W12 readers on one interior chart patch

The value and first chart readings used by the cutoff commutator factor through the exact
compact lower-order carrier.  Their continuity estimates use only the value and gradient on the
physical inverse image of the chart buffer; no Hessian term enters.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartCompactW12Readings

set_option maxHeartbeats 1000000

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas InvariantWeakCoefficientBounds
open InvariantWeakW22CompactW12Restriction CompactChartL2Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)

/-- The physical compact region corresponding exactly to a compact target-chart piece. -/
def chartRegion : CompactRegion (M := M) where
  carrier := (extChartAt I (C.centres n)).symm '' K
  isCompact_carrier := hK.image_of_continuousOn
    ((continuousOn_extChartAt_symm (C.centres n)).mono hKT)

@[simp] theorem chartRegion_carrier :
    (chartRegion I C n hK hKT).carrier = (extChartAt I (C.centres n)).symm '' K := rfl

theorem chartRegion_subset_patch :
    (chartRegion I C n hK hKT).carrier ⊆ (C.fullAtlas I).patch n := by
  rintro p ⟨z, hz, rfl⟩
  exact (extChartAt I (C.centres n)).map_target (hKT hz)

local notation "A" => C.fullAtlas I
local notation "L" => chartRegion I C n hK hKT
local notation "CW" => CompactW12T I μ b rho δ hE A L

/-- The value slot restricted to the physical inverse image of the chart buffer. -/
def compactValuePhysicalLinear :
    CW →ₗ[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict (L).carrier) where
  toFun u := ((InvariantWeakW22T.data I μ b u.global).value_mem.restrict (L).carrier).toLp
    (InvariantWeakW22T.raw I μ b u.global).fn
  map_add' u v := MemLp.toLp_add
    ((InvariantWeakW22T.data I μ b u.global).value_mem.restrict (L).carrier)
    ((InvariantWeakW22T.data I μ b v.global).value_mem.restrict (L).carrier)
  map_smul' a u := MemLp.toLp_const_smul a
    ((InvariantWeakW22T.data I μ b u.global).value_mem.restrict (L).carrier)

/-- The compact physical value reader is bounded by the value summand of the compact W12 norm. -/
def compactValuePhysical :
    CW →L[ℝ] Lp ℝ 2 ((MS.mu0 I μ b rho δ).restrict (L).carrier) :=
  (compactValuePhysicalLinear I μ b C rho δ hE n hK hKT).mkContinuous 1 (fun u ↦ by
    change ‖((InvariantWeakW22T.data I μ b u.global).value_mem.restrict (L).carrier).toLp
      (InvariantWeakW22T.raw I μ b u.global).fn‖ ≤ 1 * ‖u‖
    rw [Lp.norm_toLp, one_mul, norm_compactW12T, compactW12GraphNorm]
    exact le_add_of_nonneg_right (weakLpTerm_nonneg _ _))

/-- The first stored coefficient on the physical chart region, before Haar transport. -/
theorem compactFirst_memLp (i : Fin 2) (u : CW) :
    MemLp ((InvariantWeakW22T.raw I μ b u.global).gradientCoeff n i) 2
      ((MS.mu1 I μ b rho δ).restrict (L).carrier) :=
  gradientCoeff_memLp_on_compact I μ b
    (InvariantWeakW22T.data I μ b u.global) n i (L).isCompact_carrier
      (chartRegion_subset_patch I C n hK hKT)

/-- Forgetting the compact tag is algebraically linear, although it is not bounded for the
global W22 norm and is used here only before a localized reader. -/
def compactGlobalLinear : CW →ₗ[ℝ] InvariantWeakW22T I μ b rho δ hE A where
  toFun u := u.global
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The first stored coefficient on the physical chart region, before Haar transport. -/
def compactFirstPhysicalLinear (i : Fin 2) :
    CW →ₗ[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict (L).carrier) :=
  (gradientCoeffToL2Linear I μ b rho δ hE A n i (L).isCompact_carrier
    (chartRegion_subset_patch I C n hK hKT)).comp
      (compactGlobalLinear I μ b C rho δ hE n hK hKT)

theorem norm_compactFirstPhysicalLinear (i : Fin 2) (u : CW) :
    ‖compactFirstPhysicalLinear I μ b C rho δ hE n hK hKT i u‖ =
      weakLpTerm ((InvariantWeakW22T.raw I μ b u.global).gradientCoeff n i)
        ((MS.mu1 I μ b rho δ).restrict (L).carrier) := by
  change ‖gradientCoeffToL2Linear I μ b rho δ hE A n i (L).isCompact_carrier
    (chartRegion_subset_patch I C n hK hKT) u.global‖ = _
  change ‖(gradientCoeff_memLp_on_compact I μ b
    (InvariantWeakW22T.data I μ b u.global) n i (L).isCompact_carrier
      (chartRegion_subset_patch I C n hK hKT)).toLp _‖ = _
  rw [Lp.norm_toLp]
  rfl

/-- The chosen uniform chart-frame constant for the compact first reader. -/
def compactFirstConstant (i : Fin 2) : ℝ :=
  (exists_gradientCoeff_L2_bound_on_compact_restrict I μ b rho δ hE A n i
    (L).isCompact_carrier (chartRegion_subset_patch I C n hK hKT)).choose

/-- The first coefficient is bounded using only the localized gradient part of the compact W12
norm. -/
theorem compactFirstPhysicalLinear_bound (i : Fin 2) (u : CW) :
    ‖compactFirstPhysicalLinear I μ b C rho δ hE n hK hKT i u‖ ≤
      compactFirstConstant I μ b C rho δ hE n hK hKT i * ‖u‖ := by
  let c := compactFirstConstant I μ b C rho δ hE n hK hKT i
  have hc : 0 ≤ c :=
    (exists_gradientCoeff_L2_bound_on_compact_restrict I μ b rho δ hE A n i
      (L).isCompact_carrier (chartRegion_subset_patch I C n hK hKT)).choose_spec.1
  have hlocal :=
    (exists_gradientCoeff_L2_bound_on_compact_restrict I μ b rho δ hE A n i
      (L).isCompact_carrier (chartRegion_subset_patch I C n hK hKT)).choose_spec.2
  let r := InvariantWeakW22T.raw I μ b u.global
  have hb := hlocal r (InvariantWeakW22T.data I μ b u.global)
  rw [norm_compactFirstPhysicalLinear]
  rw [norm_compactW12T, compactW12GraphNorm]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (weakLpTerm_nonneg _ _)) hc)

/-- The bounded physical first reader on the compact lower-order carrier. -/
def compactFirstPhysical (i : Fin 2) :
    CW →L[ℝ] Lp ℝ 2 ((MS.mu1 I μ b rho δ).restrict (L).carrier) :=
  (compactFirstPhysicalLinear I μ b C rho δ hE n hK hKT i).mkContinuous
    (compactFirstConstant I μ b C rho δ hE n hK hKT i)
    (compactFirstPhysicalLinear_bound I μ b C rho δ hE n hK hKT i)

/-- Haar-coordinate value reading factored through compact W12 data. -/
def compactValueToHaarL2 : CW →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos (2 * δ) hK hKT).comp
    (compactValuePhysical I μ b C rho δ hE n hK hKT)

/-- Haar-coordinate first reading factored through compact W12 data. -/
def compactFirstToHaarL2 (i : Fin 2) : CW →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (chartLpToHaarL2 I μ b (C.centres n) rho hrho hpos (2 * δ + 2) hK hKT).comp
    (compactFirstPhysical I μ b C rho δ hE n hK hKT i)

/-- The compact value reader retains the original inverse-chart scalar representative. -/
theorem compactValueToHaarL2_coe_ae (u : CW) :
    (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT u : E → ℝ)
      =ᵐ[μ.restrict K]
        fun z ↦ (InvariantWeakW22T.raw I μ b u.global).fn
          ((extChartAt I (C.centres n)).symm z) := by
  exact chartLpToHaarL2_toLp_coe_ae I μ b (C.centres n) hrho hpos (2 * δ) hK hKT
    ((InvariantWeakW22T.data I μ b u.global).value_mem.restrict (L).carrier)

/-- The compact first reader retains the stored native-chart coefficient. -/
theorem compactFirstToHaarL2_coe_ae (i : Fin 2) (u : CW) :
    (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT i u : E → ℝ)
      =ᵐ[μ.restrict K]
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.global) n i := by
  exact chartLpToHaarL2_toLp_coe_ae I μ b (C.centres n) hrho hpos
    (2 * δ + 2) hK hKT (compactFirst_memLp I μ b C rho δ hE n hK hKT i u)

variable (F : C2Immersion (M := M) I)

/-- On a compatible raw input, the old full-W22 value reader equals the new factorized
compact-W12 reader. -/
theorem compactValueToHaarL2_eq_cutoffValueReader
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩ =
      FullChartInteriorPrincipalPart.cutoffValueReader
        I μ b C F rho δ hE n hrho hpos hK hKT u := by
  apply Lp.ext
  have hc := compactValueToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩
  have hq := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n 0 0 hK hKT u
  filter_upwards [hc, hq] with z hcz hqz
  exact hcz.trans hqz.1.symm

/-- On a compatible raw input, each old full-W22 first reader equals the corresponding
factorized compact-W12 reader. -/
theorem compactFirstToHaarL2_eq_cutoffFirstReader
    (i : Fin 2) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT i ⟨u.1⟩ =
      FullChartInteriorPrincipalPart.cutoffFirstReader
        I μ b C F rho δ hE n hrho hpos hK hKT i u := by
  apply Lp.ext
  have hc := compactFirstToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT i ⟨u.1⟩
  have hq := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n i i hK hKT u
  filter_upwards [hc, hq] with z hcz hqz
  exact hcz.trans hqz.2.1.symm

variable (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))

/-- Multiplication by the chart cutoff after reading only the compact physical value. -/
def compactLocalizedValueOperator : CW →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (WeakLocalMultiplier.compactMultiplier (μ := μ) hK hψ.continuous.continuousOn).comp
    (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT)

/-- The compact-W12 localized value in the standard Euclidean coordinates used by the
interior elliptic estimate. -/
def standardCompactValueOperator :
    UniformSpace.Completion CW →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (compactLocalizedValueOperator (I := I) (μ := μ) (b := b) (C := C)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
        (n := n) (hK := hK) (hKT := hKT)
        (ψ := ψ) (hψ := hψ)).fromCompletion)

/-- The standard localized value factors exactly through the compact-W12 restriction on the
physical inverse image of its chart buffer. -/
theorem standardValue_eq_compactRestriction
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    FullChartInteriorH2Rellich.value
        I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x =
      standardCompactValueOperator (I := I) (μ := μ) (b := b) (C := C)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
        (n := n) (hK := hK) (hKT := hKT)
        (ψ := ψ) (hψ := hψ)
        (quadraticCompactW12Restriction I μ b F rho δ hE A L x) := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [quadraticCompactW12Restriction_ofRaw]
  rw [standardCompactValueOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change (FullChartAffineWeakJet.transportedJet
      I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u))).1 = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  change _ = (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0)
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet)
      (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos n hK hKT
        ψ hψ ⟨u.1⟩))
  apply Lp.ext
  have hfull := FullChartAffineWeakJet.transportedJet_value_ae
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I b F A μ rho δ hE))
  have hc := compactValueToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩
  have hraw := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n 0 0 hK hKT u
  have hglobal := FullChartWeakRestriction.completedChartReadingsToHaarL2_value_ae
    I μ b C F rho δ hE hrho hpos n 0 0 hK hKT
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))
  rw [FullChartWeakRestriction.completedChartReadingsToHaarL2_coe] at hglobal
  have hm := WeakLocalMultiplier.compactMultiplier_coe_ae
    (μ := μ) hK hψ.continuous.continuousOn
      (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩)
  have hlocalized :
      ((compactLocalizedValueOperator (I := I) (μ := μ) (b := b) (C := C)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
        (n := n) (hK := hK) (hKT := hKT) (ψ := ψ) (hψ := hψ) ⟨u.1⟩ :
          Lp ℝ 2 (μ.restrict K)) : E → ℝ) =ᵐ[μ.restrict K]
        fun z ↦ ψ z *
          (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
            CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE
              (u : UniformSpace.Completion
                (CompatibleWeakW22 I b F A μ rho δ hE)))
            ((extChartAt I (C.centres n)).symm z) := by
    rw [compactLocalizedValueOperator, ContinuousLinearMap.comp_apply]
    filter_upwards [hm, hc, hraw, hglobal] with z hzm hzc hzraw hzglobal
    exact hzm.trans (congrArg (ψ z * ·)
      (hzc.trans (hzraw.1.symm.trans hzglobal)))
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ hK.measurableSet
    (compactLocalizedValueOperator (I := I) (μ := μ) (b := b) (C := C)
      (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
      (n := n) (hK := hK) (hKT := hKT)
      (ψ := ψ) (hψ := hψ) ⟨u.1⟩)
    hlocalized
  have hcompact := AffineHaarWeakTransport.transportL2_coe_ae μ
    (volume : Measure FullChartInteriorH2Rellich.Plane)
    (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet)
      (compactLocalizedValueOperator I μ b C rho δ hE hrho hpos n hK hKT
        ψ hψ ⟨u.1⟩)) hzero
  exact hfull.trans hcompact.symm

/-- Consequently the standard localized value norm uses only the same compact-W12
restriction. -/
theorem norm_standardValue_le_compactRestriction
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖FullChartInteriorH2Rellich.value
        I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x‖ ≤
      ‖standardCompactValueOperator (I := I) (μ := μ) (b := b) (C := C)
        (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
        (n := n) (hK := hK) (hKT := hKT)
        (ψ := ψ) (hψ := hψ)‖ *
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A L x‖ := by
  rw [standardValue_eq_compactRestriction]
  exact (standardCompactValueOperator (I := I) (μ := μ) (b := b) (C := C)
    (rho := rho) (δ := δ) (hE := hE) (hrho := hrho) (hpos := hpos)
    (n := n) (hK := hK) (hKT := hKT)
    (ψ := ψ) (hψ := hψ)).le_opNorm _

/-- The first derivative of the localized scalar, assembled only from the compact value and
first-coefficient readers. -/
def compactLocalizedFirstOperator (i : Fin 2) : CW →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (WeakLocalMultiplier.compactMultiplier (μ := μ) hK hψ.continuous.continuousOn).comp
      (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT i) +
    (WeakLocalMultiplier.compactMultiplier (μ := μ) hK
      (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous.continuousOn).comp
      (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT)

/-- On compatible data the compact first operator is the first slot of the original localized
weak jet. -/
theorem compactLocalizedFirstOperator_eq_ofCompatible
    (i : Fin 2) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    compactLocalizedFirstOperator I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i ⟨u.1⟩ =
      (FullChartWeakLocalization.localizedReadingsToHaarL2
        I μ b C F rho δ hE hrho hpos n i 0 hK hKT ψ hψ u).2.1 := by
  apply Lp.ext
  have hv := compactValueToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩
  have hg := compactFirstToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT i ⟨u.1⟩
  have hp := WeakLocalMultiplier.compactMultiplier_coe_ae (μ := μ) hK
    hψ.continuous.continuousOn
    (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT i ⟨u.1⟩)
  have hd := WeakLocalMultiplier.compactMultiplier_coe_ae (μ := μ) hK
    (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous.continuousOn
    (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩)
  have hl := FullChartWeakLocalization.localizedReadingsToHaarL2_coe_ae
    I μ b C F rho δ hE hrho hpos n i 0 hK hKT ψ hψ u
  have hs := Lp.coeFn_add
    ((WeakLocalMultiplier.compactMultiplier (μ := μ) hK
        hψ.continuous.continuousOn)
      (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT i ⟨u.1⟩))
    ((WeakLocalMultiplier.compactMultiplier (μ := μ) hK
        (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous.continuousOn)
      (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩))
  simp only [compactLocalizedFirstOperator, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply]
  filter_upwards [hv, hg, hp, hd, hl, hs] with z hzv hzg hzp hzd hzl hzs
  rw [hzs, Pi.add_apply, hzp, hzd, hzv, hzg, hzl.2.1]
  ring

/-- The localized first derivative in standard Euclidean coordinates, factored through the
compact-W12 completion. -/
def standardCompactFirstOperator (i : Fin 2) :
    UniformSpace.Completion CW →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (compactLocalizedFirstOperator I μ b C rho δ hE hrho hpos n hK hKT
        ψ hψ i).fromCompletion)

/-- Each standard first reading factors exactly through the compact-W12 restriction. -/
theorem standardFirst_eq_compactRestriction
    (i : Fin 2)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    FullChartInteriorH2Rellich.first
        I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i x =
      standardCompactFirstOperator I μ b C rho δ hE hrho hpos n hK hKT
        ψ hψ i (quadraticCompactW12Restriction I μ b F rho δ hE A L x) := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [quadraticCompactW12Restriction_ofRaw]
  rw [standardCompactFirstOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change (FullChartAffineWeakJet.transportedJet
      I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE A
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u))).2.1 i = _
  rw [CompatibleQuadraticHilbert.equiv_ofRaw,
    FullChartAffineWeakJet.transportedJet_first]
  have hp :
      (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
        n hK hKT ψ hψ
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))).2.1 i =
        (FullChartWeakDomainExtension.extendedReadingsToHaarL2
          I μ b C F rho δ hE hrho hpos n i 0 hK hKT ψ hψ
            (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE))).2.1 := by
    simpa only using congrArg (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.1)
      (FullChartCoherentWeakJet.coherentJet_pair
        I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i 0
          (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)))
  rw [hp]
  change _ = (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0)
        ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet)
          (compactLocalizedFirstOperator I μ b C rho δ hE hrho hpos
            n hK hKT ψ hψ i ⟨u.1⟩))
  congr 1
  rw [FullChartWeakDomainExtension.extendedReadingsToHaarL2,
    ContinuousLinearMap.comp_apply,
    FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_coe]
  simp only [ContinuousLinearMap.coe_prodMap']
  rw [compactLocalizedFirstOperator_eq_ofCompatible
    I μ b C rho δ hE hrho hpos n hK hKT F ψ hψ i u]
  rfl

/-- Hence every standard first-reading norm is controlled by the same compact-W12
restriction. -/
theorem norm_standardFirst_le_compactRestriction
    (i : Fin 2)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖FullChartInteriorH2Rellich.first
        I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i x‖ ≤
      ‖standardCompactFirstOperator I μ b C rho δ hE hrho hpos n hK hKT
        ψ hψ i‖ *
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A L x‖ := by
  rw [standardFirst_eq_compactRestriction]
  exact (standardCompactFirstOperator I μ b C rho δ hE hrho hpos n hK hKT
    ψ hψ i).le_opNorm _

/-- The cutoff commutator as a bounded operator on the exact compact lower-order carrier. -/
def compactCutoffCommutatorOperator : CW →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  ((WeakLocalMultiplier.compactMultiplier hK
      (FullChartInteriorPrincipalPart.cutoffValueCoeff_continuousOn
        I b C F n ψ hψ hKU)).comp
    (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT)) +
  ∑ k, (WeakLocalMultiplier.compactMultiplier hK
      (FullChartInteriorPrincipalPart.cutoffFirstCoeff_continuousOn
        I b C F n ψ hψ hKU k)).comp
    (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT k)

/-- On every original compatible representative, the compact-W12 commutator is exactly the
previous geometric cutoff commutator operator. -/
theorem compactCutoffCommutatorOperator_eq_ofCompatible
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    compactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos n hK hKT
        F ψ hψ hKU ⟨u.1⟩ =
      FullChartInteriorPrincipalPart.cutoffCommutatorOperator
        I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU u := by
  let VM := WeakLocalMultiplier.compactMultiplier (μ := μ) hK
    (FullChartInteriorPrincipalPart.cutoffValueCoeff_continuousOn
      I b C F n ψ hψ hKU)
  let FM := fun k ↦ WeakLocalMultiplier.compactMultiplier (μ := μ) hK
    (FullChartInteriorPrincipalPart.cutoffFirstCoeff_continuousOn
      I b C F n ψ hψ hKU k)
  change VM (compactValueToHaarL2 I μ b C rho δ hE hrho hpos n hK hKT ⟨u.1⟩) +
      ∑ k, FM k (compactFirstToHaarL2
        I μ b C rho δ hE hrho hpos n hK hKT k ⟨u.1⟩) =
    VM (FullChartInteriorPrincipalPart.cutoffValueReader
      I μ b C F rho δ hE n hrho hpos hK hKT u) +
      ∑ k, FM k (FullChartInteriorPrincipalPart.cutoffFirstReader
        I μ b C F rho δ hE n hrho hpos hK hKT k u)
  rw [compactValueToHaarL2_eq_cutoffValueReader
    I μ b C rho δ hE hrho hpos n hK hKT F u]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro k hk
  rw [compactFirstToHaarL2_eq_cutoffFirstReader
    I μ b C rho δ hE hrho hpos n hK hKT F k u]

/-- Zero extension and affine Haar transport of the compact-W12 commutator, defined on the
separated completion used by the Peetre remainder. -/
def standardCompactCutoffCommutatorOperator :
    UniformSpace.Completion CW →L[ℝ]
      Lp ℝ 2 (volume : Measure FullChartInteriorH2Rellich.Plane) :=
  (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap.comp
      (compactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos n hK hKT
        F ψ hψ hKU).fromCompletion)

/-- The completed geometric commutator factors exactly through the concrete compact-W12
restriction associated with its physical chart buffer. -/
theorem standardCompletedCutoffCommutatorOperator_eq_compactRestriction
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator
        I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU x =
      standardCompactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos
        n hK hKT F ψ hψ hKU
          (quadraticCompactW12Restriction I μ b F rho δ hE A L x) := by
  obtain ⟨u, rfl⟩ := CompatibleQuadraticHilbert.exists_representative
    I μ b F rho δ hE A hrho hpos x
  rw [FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    FullChartInteriorPrincipalPart.completedCutoffCommutatorOperator_ofRaw]
  rw [quadraticCompactW12Restriction_ofRaw]
  rw [standardCompactCutoffCommutatorOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]
  change _ = (AffineHaarWeakTransport.transportL2 μ
      (volume : Measure FullChartInteriorH2Rellich.Plane)
      (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0)
    ((RestrictedL2ZeroExtension.zeroExtension μ hK.measurableSet).toContinuousLinearMap
      (compactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos n hK hKT
        F ψ hψ hKU ⟨u.1⟩))
  rw [compactCutoffCommutatorOperator_eq_ofCompatible]

/-- In particular, the commutator norm is bounded by the compact-W12 restriction norm, with the
operator norm of the fixed local postprocessor as constant. -/
theorem norm_standardCompletedCutoffCommutatorOperator_le_compactRestriction
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖FullChartInteriorPrincipalPart.standardCompletedCutoffCommutatorOperator
        I μ b C F rho δ hE n ψ hrho hpos hK hKT hψ hKU x‖ ≤
      ‖standardCompactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos
        n hK hKT F ψ hψ hKU‖ *
        ‖quadraticCompactW12Restriction I μ b F rho δ hE A L x‖ := by
  rw [standardCompletedCutoffCommutatorOperator_eq_compactRestriction]
  exact (standardCompactCutoffCommutatorOperator I μ b C rho δ hE hrho hpos
    n hK hKT F ψ hψ hKU).le_opNorm _

end SteklovLean.FullChartCompactW12Readings

section AxiomCheck

/-- info: 'SteklovLean.FullChartCompactW12Readings.chartRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.chartRegion

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactValuePhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactValuePhysical

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactFirstPhysicalLinear_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactFirstPhysicalLinear_bound

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactFirstPhysical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactFirstPhysical

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2_coe_ae

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2_coe_ae

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2_eq_cutoffValueReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactValueToHaarL2_eq_cutoffValueReader

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2_eq_cutoffFirstReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactFirstToHaarL2_eq_cutoffFirstReader

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactLocalizedValueOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactLocalizedValueOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardCompactValueOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardCompactValueOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardValue_eq_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardValue_eq_compactRestriction

/-- info: 'SteklovLean.FullChartCompactW12Readings.norm_standardValue_le_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.norm_standardValue_le_compactRestriction

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactLocalizedFirstOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactLocalizedFirstOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactLocalizedFirstOperator_eq_ofCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactLocalizedFirstOperator_eq_ofCompatible

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardCompactFirstOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardCompactFirstOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardFirst_eq_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardFirst_eq_compactRestriction

/-- info: 'SteklovLean.FullChartCompactW12Readings.norm_standardFirst_le_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.norm_standardFirst_le_compactRestriction

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.compactCutoffCommutatorOperator_eq_ofCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.compactCutoffCommutatorOperator_eq_ofCompatible

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardCompactCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardCompactCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartCompactW12Readings.standardCompletedCutoffCommutatorOperator_eq_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.standardCompletedCutoffCommutatorOperator_eq_compactRestriction

/-- info: 'SteklovLean.FullChartCompactW12Readings.norm_standardCompletedCutoffCommutatorOperator_le_compactRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCompactW12Readings.norm_standardCompletedCutoffCommutatorOperator_le_compactRestriction

end AxiomCheck
