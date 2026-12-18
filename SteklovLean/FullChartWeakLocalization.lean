module

public import SteklovLean.FullChartBoundaryCutoff
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Bounded localization of genuine full-chart weak readings

Smooth ambient multipliers act on the value, gradient and ordered second weak
derivatives by the full Leibniz formula. All L² bounds are derived on the compact
full chart buffer. In particular, the cutoffs constructed in
`FullChartBoundaryCutoff` preserve the function near a physical boundary point.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartWeakLocalization

section Multiplier

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) {K : Set E} (hK : IsCompact K)

include hK in
public theorem continuous_memLp_top (ψ : E → ℝ) (hψ : Continuous ψ) :
    MemLp ψ ⊤ (μ.restrict K) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  exact memLp_top_of_bound hψ.aestronglyMeasurable.restrict D (by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hD z hz)

/-- Multiplication by a continuous function on a compact buffer is a bounded
L² operator, with its L∞ input constructed by compactness. -/
def compactMultiplier (ψ : E → ℝ) (hψ : Continuous ψ) :
    Lp ℝ 2 (μ.restrict K) →L[ℝ] Lp ℝ 2 (μ.restrict K) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (μ.restrict K) ⊤ 2 2
    ((continuous_memLp_top μ hK ψ hψ).toLp ψ)

/-- The multiplier represents the actual pointwise product, on arbitrary
a.e. representatives of the input L² class. -/
theorem compactMultiplier_coe_ae (ψ : E → ℝ) (hψ : Continuous ψ)
    (f : Lp ℝ 2 (μ.restrict K)) {g : E → ℝ} (hfg : (f : E → ℝ) =ᵐ[μ.restrict K] g) :
    (compactMultiplier μ hK ψ hψ f : E → ℝ) =ᵐ[μ.restrict K] fun z ↦ ψ z * g z := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    ((continuous_memLp_top μ hK ψ hψ).toLp ψ) f (r := 2)
  filter_upwards [h, (continuous_memLp_top μ hK ψ hψ).coeFn_toLp, hfg] with z hz hψz hfz
  exact hz.trans (by simp only [hψz, hfz, ContinuousLinearMap.mul_apply'])

end Multiplier

private theorem coe_add_ae {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {f g : Lp ℝ 2 ν} {f' g' : E → ℝ}
    (hf : (f : E → ℝ) =ᵐ[ν] f') (hg : (g : E → ℝ) =ᵐ[ν] g') :
    ((f + g : Lp ℝ 2 ν) : E → ℝ) =ᵐ[ν] fun z ↦ f' z + g' z :=
  (Lp.coeFn_add f g).trans (hf.add hg)

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- The localized scalar, first coefficient and ordered second coefficient
as a bounded operator on the same compatible global weak carrier. All four
terms in the second Leibniz rule are included. -/
def localizedReadingsToHaarL2 :
    CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) := by
  let Q := FullChartWeakRestriction.chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT
  let Q' := FullChartWeakRestriction.chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n j i hK hKT
  let V := (ContinuousLinearMap.fst ℝ _ _).comp Q
  let G := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp Q)
  let G' := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp Q')
  let S := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp Q)
  let P := compactMultiplier μ hK ψ hψ.continuous
  let Pi := compactMultiplier μ hK (fun z ↦ fderiv ℝ ψ z (b i))
    (EuclideanClosable.contDiff_fderiv_apply hψ (b i)).continuous
  let Pj := compactMultiplier μ hK (fun z ↦ fderiv ℝ ψ z (b j))
    (EuclideanClosable.contDiff_fderiv_apply hψ (b j)).continuous
  let Pij := compactMultiplier μ hK (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j))
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply hψ (b i)) (b j)).continuous
  exact (P.comp V).prod ((P.comp G + Pi.comp V).prod
    (P.comp S + Pj.comp G + Pi.comp G' + Pij.comp V))

/-- The localized L² classes are precisely the scalar product and the full
first/second Leibniz expressions in the original weak chart coefficients. -/
theorem localizedReadingsToHaarL2_coe_ae
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    let v := localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u
    let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    ∀ᵐ z ∂μ.restrict K,
      v.1 z = ψ z * f z ∧
      v.2.1 z = ψ z * g i z + f z * fderiv ℝ ψ z (b i) ∧
      v.2.2 z = ψ z * s i j z + g i z * fderiv ℝ ψ z (b j) +
        g j z * fderiv ℝ ψ z (b i) +
        f z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j) := by
  let Q := FullChartWeakRestriction.chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT u
  let Q' := FullChartWeakRestriction.chartReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n j i hK hKT u
  have heq := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae I μ b C F rho δ hE
    hrho hpos n i j hK hKT u
  have heq' := FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae I μ b C F rho δ hE
    hrho hpos n j i hK hKT u
  have hi := EuclideanClosable.contDiff_fderiv_apply hψ (b i)
  have hj := EuclideanClosable.contDiff_fderiv_apply hψ (b j)
  have hij := EuclideanClosable.contDiff_fderiv_apply hi (b j)
  have h0 := compactMultiplier_coe_ae μ hK ψ hψ.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  have h1 := compactMultiplier_coe_ae μ hK ψ hψ.continuous Q.2.1 (heq.mono (fun _ hz ↦ hz.2.1))
  have h2 := compactMultiplier_coe_ae μ hK _ hi.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  have h3 := compactMultiplier_coe_ae μ hK ψ hψ.continuous Q.2.2 (heq.mono (fun _ hz ↦ hz.2.2))
  have h4 := compactMultiplier_coe_ae μ hK _ hj.continuous Q.2.1 (heq.mono (fun _ hz ↦ hz.2.1))
  have h5 := compactMultiplier_coe_ae μ hK _ hi.continuous Q'.2.1 (heq'.mono (fun _ hz ↦ hz.2.1))
  have h6 := compactMultiplier_coe_ae μ hK _ hij.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  filter_upwards [h0, coe_add_ae h1 h2, coe_add_ae (coe_add_ae (coe_add_ae h3 h4) h5) h6]
    with z hz0 hz1 hz2
  refine ⟨hz0, ?_, ?_⟩
  · exact hz1.trans (by ring)
  · exact hz2.trans (by ring)

/-- Localization retains both weak derivatives. The extra first derivative
in direction j is read from the same original scalar function. -/
theorem localizedReadingsToHaarL2_mem_weakSecondLpGraph
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) := by
  let v := localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u
  have hu := InvariantWeakW22T.data I μ b u.1
  have Hji := hu.weak_reading n j i
  have Hj : HasWeakLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn)
      (gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j) (b j)
      (WeakW22Atlas.testDomain I (C.fullAtlas I) n) := by
    refine ⟨Hji.1.1, ?_⟩
    intro L hL hLU
    exact ⟨(Hji.2 L hL hLU).1, (Hji.2 L hL hLU).2.1⟩
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have H := (((hu.weak_reading n i j).mul_smooth_locallyL2 Hj hψ).restrict hKU).restrict_measure
    hK.measurableSet interior_subset
  have heq := localizedReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u
  have heqOn : ∀ᵐ z ∂μ.restrict K, z ∈ interior K →
      v.1 z = ψ z * ClosableManifold.chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z ∧
      v.2.1 z = ψ z * gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z +
        ClosableManifold.chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z *
          fderiv ℝ ψ z (b i) ∧
      v.2.2 z = ψ z * rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z * fderiv ℝ ψ z (b j) +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j z * fderiv ℝ ψ z (b i) +
        ClosableManifold.chartRep I (C.centres n) (InvariantWeakW22T.raw I μ b u.1).fn z *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j) := by
    filter_upwards [heq] with z hz hzK
    simpa only [ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
      (CompactChartL2Transport.testDomain_subset_chartU I (C.fullAtlas I) n (hKU hzK))] using hz
  refine ⟨⟨H.1.1.congr_ae_on
    (heqOn.mono (fun _ hz h ↦ (hz h).1.symm))
    (heqOn.mono (fun _ hz h ↦ (hz h).2.1.symm)), H.1.2.congr_ae_on
    (heqOn.mono (fun _ hz h ↦ (hz h).2.1.symm))
    (heqOn.mono (fun _ hz h ↦ (hz h).2.2.symm))⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L, (Lp.memLp v.2.2).restrict L⟩

/-- Localization on the entire completed compatible carrier. -/
def completedLocalizedReadingsToHaarL2 :
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      (Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K) × Lp ℝ 2 (μ.restrict K)) :=
  (localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ).fromCompletion

theorem completedLocalizedReadingsToHaarL2_coe
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    completedLocalizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) =
        localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- The whole completed carrier retains both local weak derivatives after
localization, without a smooth approximation hypothesis. -/
theorem completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    completedLocalizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedLocalizedReadingsToHaarL2_coe]
  exact localizedReadingsToHaarL2_mem_weakSecondLpGraph I μ b C F rho δ hE hrho hpos
    n i j hK hKT ψ hψ u

/-- The localized value is multiplication of the same global scalar L²
class by the prescribed ambient cutoff, pulled back into the chart. -/
theorem completedLocalizedReadingsToHaarL2_value_ae
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    ((completedLocalizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x).1 : E → ℝ)
      =ᵐ[μ.restrict K] fun z ↦ ψ z *
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          CompatibleWeakLaplacian.completedValueToW02 I μ b C F rho δ hE x)
            ((extChartAt I (C.centres n)).symm z) := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedLocalizedReadingsToHaarL2_coe]
  have hglobal := FullChartWeakRestriction.completedChartReadingsToHaarL2_value_ae I μ b C F rho δ hE
    hrho hpos n i j hK hKT (u : UniformSpace.Completion
      (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
  rw [FullChartWeakRestriction.completedChartReadingsToHaarL2_coe] at hglobal
  filter_upwards [localizedReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ u,
    FullChartWeakRestriction.chartReadingsToHaarL2_coe_ae I μ b C F rho δ hE hrho hpos n i j hK hKT u,
    hglobal] with z hz hraw hglob
  exact hz.1.trans (congrArg (fun t ↦ ψ z * t) (hraw.1.symm.trans hglob))

/-- The sum of localized value, first and ordered second L² energies is
controlled uniformly by the original global graph norm. -/
theorem completedLocalizedReadingsToHaarL2_energy_le
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) :
    let v := completedLocalizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
      3 * ‖localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨u, rfl⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos
    (C.fullAtlas I) x
  rw [completedLocalizedReadingsToHaarL2_coe, UniformSpace.Completion.norm_coe]
  let T := localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ
  let v := T u
  have h := T.le_opNorm u
  have h0 := mul_self_le_mul_self (norm_nonneg v.1) ((norm_fst_le v).trans h)
  have h1 := mul_self_le_mul_self (norm_nonneg v.2.1)
    (((norm_fst_le v.2).trans (norm_snd_le v)).trans h)
  have h2 := mul_self_le_mul_self (norm_nonneg v.2.2)
    (((norm_snd_le v.2).trans (norm_snd_le v)).trans h)
  change ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤ _
  nlinarith

/-- At every full chart point, choose one ambient cutoff and compact buffer
which work for every completed weak element and every ordered pair of basis
directions. The cutoff equals one near the point, also at a physical boundary.
All weak identities and local energy bounds are conclusions. -/
theorem exists_boundary_localization {z : E} (hz : z ∈ (extChartAt I (C.centres n)).target) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I (C.centres n)).target) (hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧ tsupport ψ ∩ range I ⊆ K ∧
      tsupport ψ ∩ interior (range I) ⊆ interior K ∧
      ∀ (i j : Fin 2)
        (x : UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)),
        let v := completedLocalizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ x
        v ∈ WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior K) (b i) (b j) ∧
        ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
          3 * ‖localizedReadingsToHaarL2 I μ b C F rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs, hsi⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I (C.centres n) hz
  refine ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs, hsi, fun i j x ↦ ?_⟩
  exact ⟨completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph I μ b C F rho δ hE hrho hpos
      n i j hK hKT ψ hψ x,
    completedLocalizedReadingsToHaarL2_energy_le I μ b C F rho δ hE hrho hpos
      n i j hK hKT ψ hψ x⟩

/-- info: 'SteklovLean.FullChartWeakLocalization.compactMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactMultiplier

/-- info: 'SteklovLean.FullChartWeakLocalization.compactMultiplier_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactMultiplier_coe_ae

/-- info: 'SteklovLean.FullChartWeakLocalization.localizedReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedReadingsToHaarL2

/-- info: 'SteklovLean.FullChartWeakLocalization.localizedReadingsToHaarL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedReadingsToHaarL2_coe_ae

/-- info: 'SteklovLean.FullChartWeakLocalization.localizedReadingsToHaarL2_mem_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedReadingsToHaarL2_mem_weakSecondLpGraph

/-- info: 'SteklovLean.FullChartWeakLocalization.completedLocalizedReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadingsToHaarL2

/-- info: 'SteklovLean.FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadingsToHaarL2_coe

/-- info: 'SteklovLean.FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph

/-- info: 'SteklovLean.FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadingsToHaarL2_value_ae

/-- info: 'SteklovLean.FullChartWeakLocalization.completedLocalizedReadingsToHaarL2_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadingsToHaarL2_energy_le

/-- info: 'SteklovLean.FullChartWeakLocalization.exists_boundary_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_localization

end SteklovLean.FullChartWeakLocalization
