module

public import SteklovLean.FullChartInteriorH2Rellich
public import SteklovLean.InvariantWeakW22CollarRestriction

@[expose] public section

/-!
# Quantitative reading estimates on an interior plateau

On a set where the geometric cutoff has germ one, the original chart value and first coefficient
are controlled by the compact standard-plane readings.  The only constant is the inverse affine
Haar transport factor.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartInteriorPlateauEstimate

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas AffineHaarWeakTransport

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

/-- The coordinate value on any measurable germ-one subset is controlled by the compact
standard-plane value reading. -/
theorem value_term_le {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU I (C.centres n)) (hDK : D ⊆ K)
    (hone : ∀ z ∈ D, ψ =ᶠ[𝓝 z] 1)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    weakLpTerm
        (fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm z)) (μ.restrict D) ≤
      ((haarFactor (volume : Measure FullChartInteriorH2Rellich.Plane) μ
          (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm)⁻¹).toReal ^
          (1 / (2 : ℝ)) *
        ‖FullChartInteriorH2Rellich.value I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u)‖ := by
  let w := FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
    n hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hc := FullChartCoreJet.coherentJet_coe_on_one I μ b C F rho δ hE hrho hpos
    n u hK hKT ψ hψ 0 0
  have heq : (w.1 : E → ℝ) =ᵐ[μ.restrict D]
      fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm z) := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with z hz hzD
    exact (hz (hDU hzD) (hDK hzD) (hone z hzD)).1
  have hre : weakLpTerm
      (fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
        ((extChartAt I (C.centres n)).symm z)) (μ.restrict D) ≤ ‖w.1‖ := by
    change (eLpNorm (fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm z)) 2 (μ.restrict D)).toReal ≤ ‖w.1‖
    rw [← eLpNorm_congr_ae heq]
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp w.1).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  refine hre.trans ?_
  have ht := norm_le_transportL2 μ volume
    (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 w.1
  have hval :
      FullChartInteriorH2Rellich.value I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) =
        transportL2 μ volume (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 w.1 := by
    change (FullChartAffineWeakJet.transportedJet I μ b C F rho δ hE hrho hpos
      n hK hKT ψ hψ volume (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
        (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I)
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u))).1 = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
    rfl
  rw [hval]
  exact ht

/-- Each intrinsic coordinate component of the original covector on a measurable germ-one subset
is controlled by the corresponding compact standard-plane first reading. -/
theorem first_term_le {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU I (C.centres n)) (hDK : D ⊆ K)
    (hone : ∀ z ∈ D, ψ =ᶠ[𝓝 z] 1)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i : Fin 2) :
    weakLpTerm
        (InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
          (InvariantWeakW22T.raw I μ b u.1).gradient i) (μ.restrict D) ≤
      ((haarFactor (volume : Measure FullChartInteriorH2Rellich.Plane) μ
          (FullChartInteriorH2Rellich.orthonormalizingEquiv b).symm)⁻¹).toReal ^
          (1 / (2 : ℝ)) *
        ‖FullChartInteriorH2Rellich.first I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ i
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u)‖ := by
  let w := FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
    n hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  have hc := FullChartCoreJet.coherentJet_coe_on_one I μ b C F rho δ hE hrho hpos
    n u hK hKT ψ hψ i i
  have heq : (w.2.1 i : E → ℝ) =ᵐ[μ.restrict D]
      InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
        (InvariantWeakW22T.raw I μ b u.1).gradient i := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with z hz hzD
    have h := (hz (hDU hzD) (hDK hzD) (hone z hzD)).2.1
    simpa only [FullChartInteriorH2Rellich.canonical_first_eq_gradientFieldChartReading] using h
  have hre : weakLpTerm
      (InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
        (InvariantWeakW22T.raw I μ b u.1).gradient i) (μ.restrict D) ≤ ‖w.2.1 i‖ := by
    change (eLpNorm (InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
      (InvariantWeakW22T.raw I μ b u.1).gradient i) 2 (μ.restrict D)).toReal ≤ ‖w.2.1 i‖
    rw [← eLpNorm_congr_ae heq]
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (w.2.1 i)).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _)
  refine hre.trans ?_
  have ht := norm_le_transportL2 μ volume
    (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 (w.2.1 i)
  have hfirst :
      FullChartInteriorH2Rellich.first I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ i
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) =
        transportL2 μ volume (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0 (w.2.1 i) := by
    change (FullChartAffineWeakJet.transportedJet I μ b C F rho δ hE hrho hpos
      n hK hKT ψ hψ volume (FullChartInteriorH2Rellich.orthonormalizingEquiv b) 0
        (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I)
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u))).2.1 i = _
    rw [CompatibleQuadraticHilbert.equiv_ofRaw]
    rfl
  rw [hfirst]
  exact ht

end SteklovLean.FullChartInteriorPlateauEstimate

section AxiomCheck

/-- info: 'SteklovLean.FullChartInteriorPlateauEstimate.value_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPlateauEstimate.value_term_le

/-- info: 'SteklovLean.FullChartInteriorPlateauEstimate.first_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorPlateauEstimate.first_term_le

end AxiomCheck
