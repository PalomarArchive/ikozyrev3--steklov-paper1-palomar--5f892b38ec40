module

public import SteklovLean.FullChartBoundaryH2Rellich
public import SteklovLean.FullChartInteriorPlateauEstimate
public import SteklovLean.HalfSpaceEnergyLift

@[expose] public section

/-!
# Quantitative readings on a boundary plateau

The coherent chart jet agrees with the original value and first covector readings wherever the
cutoff has germ one.  Centering puts its compact support in the closed upper half-plane, so the
three-scale reflection retains the complete physical `L²` norm.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryPlateauEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas AffineHaarWeakTransport FullChartAffineWeakJet
open FullChartBoundaryTraceSupport HalfSpaceW22Extension HalfSpaceW22LpExtensionOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

include hz in
private theorem coordinateJet_zero_outside_upper
    (u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE) :
    let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
    ∀ᵐ q ∂volume, q ∉ upperHalfPlane →
      J.1 q = 0 ∧ (∀ i, J.2.1 i q = 0) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
    (u : UniformSpace.Completion
      (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have h0 := coordinateJet_zero_off_buffer e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  filter_upwards [h0] with q hq hqu
  have hnot : q ∉ T '' K := by
    rintro ⟨y, hyK, rfl⟩
    exact hqu (HalfSpaceEnergyLift.center_mem_upper e z hz
      (extChartAt_target_subset_range (C.centres n) (hKT hyK)))
  exact ⟨(hq hnot).1, (hq hnot).2.1⟩

include hz in
/-- A boundary plateau's chart value is bounded by its reflected compact reading. -/
theorem value_term_le {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU (I e) (C.centres n)) (hDK : D ⊆ K)
    (hone : ∀ y ∈ D, ψ =ᶠ[𝓝 y] 1)
    (u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE) :
    weakLpTerm
        (fun y ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
          ((extChartAt (I e) (C.centres n)).symm y)) (μ.restrict D) ≤
      ((haarFactor (volume : Measure CoordinatePlane) μ (coordinateFrame e).symm)⁻¹).toReal ^
          (1 / (2 : ℝ)) *
        ‖FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos n
          hK hKT ψ hψ z
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u)‖ := by
  let w := FullChartCoherentWeakJet.coherentJet (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
    (u : UniformSpace.Completion
      (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have hc := FullChartCoreJet.coherentJet_coe_on_one (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n u hK hKT ψ hψ 0 0
  have heq : (w.1 : E → ℝ) =ᵐ[μ.restrict D]
      fun y ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
        ((extChartAt (I e) (C.centres n)).symm y) := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    exact (hy (hDU hyD) (hDK hyD) (hone y hyD)).1
  have hre : weakLpTerm
      (fun y ↦ (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).fn
        ((extChartAt (I e) (C.centres n)).symm y)) (μ.restrict D) ≤ ‖w.1‖ := by
    change (eLpNorm _ 2 (μ.restrict D)).toReal ≤ ‖w.1‖
    rw [← eLpNorm_congr_ae heq, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp w.1).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have ht := norm_le_transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) w.1
  have hJ : J.1 = transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) w.1 := by
    rfl
  have hzero := coordinateJet_zero_outside_upper e μ C F rho δ hE hrho hpos n hK hKT
    ψ hψ z hz u
  have href := norm_le_reflectedLp_of_ae_zero_outside_upper 0 J.1
    (hzero.mono fun q hq hqu ↦ (hq hqu).1)
  have hout : FullChartBoundaryH2Rellich.value e μ C F rho δ hE hrho hpos n
      hK hKT ψ hψ z
        (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e)) u) = reflectedLp 0 J.1 := by
    change reflectedLp 0
      ((coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
        (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e))
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u))).1 = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  calc
    _ ≤ ‖w.1‖ := hre
    _ ≤ _ * ‖J.1‖ := by simpa only [hJ] using ht
    _ ≤ _ * ‖reflectedLp 0 J.1‖ :=
      mul_le_mul_of_nonneg_left href (by positivity)
    _ = _ := by rw [hout]

include hz in
/-- Each chart-frame component of the physical covector is bounded by the corresponding
reflected compact first reading. -/
theorem first_term_le {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU (I e) (C.centres n)) (hDK : D ⊆ K)
    (hone : ∀ y ∈ D, ψ =ᶠ[𝓝 y] 1)
    (u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE)
    (i : Fin 2) :
    weakLpTerm
        (InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e)
          (C.centres n) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient i)
        (μ.restrict D) ≤
      ((haarFactor (volume : Measure CoordinatePlane) μ (coordinateFrame e).symm)⁻¹).toReal ^
          (1 / (2 : ℝ)) *
        ‖FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
          hK hKT ψ hψ z i
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u)‖ := by
  let w := FullChartCoherentWeakJet.coherentJet (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
    (u : UniformSpace.Completion
      (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have hc := FullChartCoreJet.coherentJet_coe_on_one (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n u hK hKT ψ hψ i i
  have heq : (w.2.1 i : E → ℝ) =ᵐ[μ.restrict D]
      InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e)
        (C.centres n) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient i := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    have h := (hy (hDU hyD) (hDK hyD) (hone y hyD)).2.1
    simpa only [FullChartInteriorH2Rellich.canonical_first_eq_gradientFieldChartReading] using h
  have hre : weakLpTerm
      (InvariantFieldChartLimits.gradientFieldChartReading (I e) (halfSpaceBasis e)
        (C.centres n) (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e) u.1).gradient i)
      (μ.restrict D) ≤ ‖w.2.1 i‖ := by
    change (eLpNorm _ 2 (μ.restrict D)).toReal ≤ ‖w.2.1 i‖
    rw [← eLpNorm_congr_ae heq, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (w.2.1 i)).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have ht := norm_le_transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) (w.2.1 i)
  have hJ : J.2.1 i =
      transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) (w.2.1 i) := by
    rfl
  have hzero := coordinateJet_zero_outside_upper e μ C F rho δ hE hrho hpos n hK hKT
    ψ hψ z hz u
  have href := norm_le_reflectedLp_of_ae_zero_outside_upper
    (HalfSpaceW22Extension.normalMultiplicity₁ i) (J.2.1 i)
      (hzero.mono fun q hq hqu ↦ (hq hqu).2 i)
  have hout : FullChartBoundaryH2Rellich.first e μ C F rho δ hE hrho hpos n
      hK hKT ψ hψ z i
        (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e)) u) =
      reflectedLp (HalfSpaceW22Extension.normalMultiplicity₁ i) (J.2.1 i) := by
    change reflectedLp (HalfSpaceW22Extension.normalMultiplicity₁ i)
      (((coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
        (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e))
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u))).2.1 i) = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  calc
    _ ≤ ‖w.2.1 i‖ := hre
    _ ≤ _ * ‖J.2.1 i‖ := by simpa only [hJ] using ht
    _ ≤ _ * ‖reflectedLp (HalfSpaceW22Extension.normalMultiplicity₁ i) (J.2.1 i)‖ :=
      mul_le_mul_of_nonneg_left href (by positivity)
    _ = _ := by rw [hout]

include hz in
/-- Each raw second chart coefficient is bounded by the corresponding reflected compact second
reading.  This is the second-order companion of `first_term_le`; the reflection multiplicity is
the number of normal indices in the ordered derivative pair. -/
theorem second_term_le {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU (I e) (C.centres n)) (hDK : D ⊆ K)
    (hone : ∀ y ∈ D, ψ =ᶠ[𝓝 y] 1)
    (u : CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE)
    (i j : Fin 2) :
    weakLpTerm
        (CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e) F rho δ hE C
          (C.centres n) u i j) (μ.restrict D) ≤
      ((haarFactor (volume : Measure CoordinatePlane) μ (coordinateFrame e).symm)⁻¹).toReal ^
          (1 / (2 : ℝ)) *
        ‖FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
          hK hKT ψ hψ z i j
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u)‖ := by
  let w := FullChartCoherentWeakJet.coherentJet (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n hK hKT ψ hψ
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z
    (u : UniformSpace.Completion
      (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have hc := FullChartCoreJet.coherentJet_coe_on_one (I e) μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos n u hK hKT ψ hψ i j
  have heq : (w.2.2 i j : E → ℝ) =ᵐ[μ.restrict D]
      CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e) F rho δ hE C
        (C.centres n) u i j := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    exact (hy (hDU hyD) (hDK hyD) (hone y hyD)).2.2
  have hre : weakLpTerm
      (CompatibleInteriorCanonicalReadings.second (I e) μ (halfSpaceBasis e) F rho δ hE C
        (C.centres n) u i j) (μ.restrict D) ≤ ‖w.2.2 i j‖ := by
    change (eLpNorm _ 2 (μ.restrict D)).toReal ≤ ‖w.2.2 i j‖
    rw [← eLpNorm_congr_ae heq, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (w.2.2 i j)).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  have ht := norm_le_transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) (w.2.2 i j)
  have hJ : J.2.2 i j =
      transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) (w.2.2 i j) := by
    rfl
  have hzero := coordinateJet_zero_off_buffer e μ C F rho δ hE hrho hpos n hK hKT
    ψ hψ z
      (u : UniformSpace.Completion
        (CompatibleWeakW22 (I e) (halfSpaceBasis e) F (C.fullAtlas (I e)) μ rho δ hE))
  have hzeroUpper : ∀ᵐ q ∂volume, q ∉ upperHalfPlane → J.2.2 i j q = 0 := by
    filter_upwards [hzero] with q hq hqu
    have hnot : q ∉ (affine (coordinateFrame e) (-coordinateFrame e z)) '' K := by
      rintro ⟨y, hyK, rfl⟩
      exact hqu (HalfSpaceEnergyLift.center_mem_upper e z hz
        (extChartAt_target_subset_range (C.centres n) (hKT hyK)))
    exact (hq hnot).2.2 i j
  have href := norm_le_reflectedLp_of_ae_zero_outside_upper
    (HalfSpaceW22Extension.normalMultiplicity₂ i j) (J.2.2 i j) hzeroUpper
  have hout : FullChartBoundaryH2Rellich.second e μ C F rho δ hE hrho hpos n
      hK hKT ψ hψ z i j
        (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e)) u) =
      reflectedLp (HalfSpaceW22Extension.normalMultiplicity₂ i j) (J.2.2 i j) := by
    change reflectedLp (HalfSpaceW22Extension.normalMultiplicity₂ i j)
      (((coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
        (CompatibleQuadraticHilbert.equiv (I e) μ (halfSpaceBasis e) F rho δ hE
          (C.fullAtlas (I e))
            (CompatibleQuadraticHilbert.ofRaw (I e) μ (halfSpaceBasis e) F rho δ hE
              (C.fullAtlas (I e)) u))).2.2 i j) = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
  calc
    _ ≤ ‖w.2.2 i j‖ := hre
    _ ≤ _ * ‖J.2.2 i j‖ := by simpa only [hJ] using ht
    _ ≤ _ * ‖reflectedLp (HalfSpaceW22Extension.normalMultiplicity₂ i j) (J.2.2 i j)‖ :=
      mul_le_mul_of_nonneg_left href (by positivity)
    _ = _ := by rw [hout]

end SteklovLean.FullChartBoundaryPlateauEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryPlateauEstimate.value_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPlateauEstimate.value_term_le

/-- info: 'SteklovLean.FullChartBoundaryPlateauEstimate.first_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPlateauEstimate.first_term_le

/-- info: 'SteklovLean.FullChartBoundaryPlateauEstimate.second_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryPlateauEstimate.second_term_le

end AxiomCheck
