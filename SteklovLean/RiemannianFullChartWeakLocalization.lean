module

public import SteklovLean.RiemannianFullChartWeakRestriction
public import SteklovLean.RiemannianCompatibleWeakToW12
public import SteklovLean.GlobalScalarWeakLimits
public import SteklovLean.FullChartWeakLocalization

@[expose] public section

/-! # Intrinsic localization of full-chart weak readings

Smooth ambient cutoffs act on the intrinsic value, first, and ordered second
coordinate readings by the full second-order Leibniz rule.  The construction
is bounded on the metric-compatible carrier and therefore on its completion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartWeakLocalization

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open RiemannianFullChartWeakRestriction

set_option autoImplicit false

private theorem coe_add_ae {E : Type*} [MeasurableSpace E] {nu : Measure E}
    {f g : Lp ℝ 2 nu} {f' g' : E → ℝ}
    (hf : (f : E → ℝ) =ᵐ[nu] f') (hg : (g : E → ℝ) =ᵐ[nu] g') :
    ((f + g : Lp ℝ 2 nu) : E → ℝ) =ᵐ[nu]
      fun z ↦ f' z + g' z :=
  (Lp.coeFn_add f g).trans (hf.add hg)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi)

public abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I mu b rho delta hE (C.fullAtlas I)

public abbrev X := UniformSpace.Completion
  (Raw I mu b C rho delta hE)

/-- Localized value, first coefficient, and ordered second coefficient with
all four terms of the second-order Leibniz rule. -/
def localizedReadingsToHaarL2 :
    Raw I mu b C rho delta hE →L[ℝ]
      (Lp ℝ 2 (mu.restrict K) × Lp ℝ 2 (mu.restrict K) ×
        Lp ℝ 2 (mu.restrict K)) := by
  let Q := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT
  let Q' := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n j i hK hKT
  let V := (ContinuousLinearMap.fst ℝ _ _).comp Q
  let G := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp Q)
  let G' := (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp Q')
  let S := (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp Q)
  let P := FullChartWeakLocalization.compactMultiplier mu hK psi hpsi.continuous
  let Pi := FullChartWeakLocalization.compactMultiplier mu hK
    (fun z ↦ fderiv ℝ psi z (b i))
    (EuclideanClosable.contDiff_fderiv_apply hpsi (b i)).continuous
  let Pj := FullChartWeakLocalization.compactMultiplier mu hK
    (fun z ↦ fderiv ℝ psi z (b j))
    (EuclideanClosable.contDiff_fderiv_apply hpsi (b j)).continuous
  let Pij := FullChartWeakLocalization.compactMultiplier mu hK
    (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ psi y (b i)) z (b j))
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply hpsi (b i))
        (b j)).continuous
  exact (P.comp V).prod ((P.comp G + Pi.comp V).prod
    (P.comp S + Pj.comp G + Pi.comp G' + Pij.comp V))

/-- The localized classes are the literal pointwise Leibniz expressions. -/
theorem localizedReadingsToHaarL2_coe_ae
    (u : Raw I mu b C rho delta hE) :
    let v := localizedReadingsToHaarL2 I mu b C rho delta hE
      hrho hpos n i j hK hKT psi hpsi u
    let f := fun z ↦ (InvariantWeakW22T.raw I mu b u.1).fn
      ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I
      (InvariantWeakW22T.raw I mu b u.1) n
    let s := rawSecondChartReading I
      (InvariantWeakW22T.raw I mu b u.1) n
    ∀ᵐ z ∂mu.restrict K,
      v.1 z = psi z * f z ∧
      v.2.1 z = psi z * g i z + f z * fderiv ℝ psi z (b i) ∧
      v.2.2 z = psi z * s i j z +
        g i z * fderiv ℝ psi z (b j) +
        g j z * fderiv ℝ psi z (b i) +
        f z * fderiv ℝ (fun y ↦ fderiv ℝ psi y (b i)) z (b j) := by
  let Q := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT u
  let Q' := chartReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n j i hK hKT u
  have heq := chartReadingsToHaarL2_coe_ae I mu b C rho delta hE
    hrho hpos n i j hK hKT u
  have heq' := chartReadingsToHaarL2_coe_ae I mu b C rho delta hE
    hrho hpos n j i hK hKT u
  have hi := EuclideanClosable.contDiff_fderiv_apply hpsi (b i)
  have hj := EuclideanClosable.contDiff_fderiv_apply hpsi (b j)
  have hij := EuclideanClosable.contDiff_fderiv_apply hi (b j)
  have h0 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK psi hpsi.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  have h1 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK psi hpsi.continuous Q.2.1 (heq.mono (fun _ hz ↦ hz.2.1))
  have h2 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK _ hi.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  have h3 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK psi hpsi.continuous Q.2.2 (heq.mono (fun _ hz ↦ hz.2.2))
  have h4 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK _ hj.continuous Q.2.1 (heq.mono (fun _ hz ↦ hz.2.1))
  have h5 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK _ hi.continuous Q'.2.1 (heq'.mono (fun _ hz ↦ hz.2.1))
  have h6 := FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK _ hij.continuous Q.1 (heq.mono (fun _ hz ↦ hz.1))
  filter_upwards [h0, coe_add_ae h1 h2,
    coe_add_ae (coe_add_ae (coe_add_ae h3 h4) h5) h6]
      with z hz0 hz1 hz2
  refine ⟨hz0, ?_, ?_⟩
  · exact hz1.trans (by ring)
  · exact hz2.trans (by ring)

/-- Localization retains both weak derivatives on the compact chart. -/
theorem localizedReadingsToHaarL2_mem_weakSecondLpGraph
    (u : Raw I mu b C rho delta hE) :
    localizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
        n i j hK hKT psi hpsi u ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j) := by
  let v := localizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT psi hpsi u
  have hu := InvariantWeakW22T.data I mu b u.1
  have Hji := hu.weak_reading n j i
  have Hj : HasWeakLineDerivAtOnLocallyL2 mu
      (ClosableManifold.chartRep I (C.centres n)
        (InvariantWeakW22T.raw I mu b u.1).fn)
      (gradientCoeffChartReading I (InvariantWeakW22T.raw I mu b u.1) n j)
      (b j) (WeakW22Atlas.testDomain I (C.fullAtlas I) n) := by
    refine ⟨Hji.1.1, ?_⟩
    intro L hL hLU
    exact ⟨(Hji.2 L hL hLU).1, (Hji.2 L hL hLU).2.1⟩
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have H := (((hu.weak_reading n i j).mul_smooth_locallyL2 Hj hpsi).restrict
    hKU).restrict_measure hK.measurableSet interior_subset
  have heq := localizedReadingsToHaarL2_coe_ae I mu b C rho delta hE
    hrho hpos n i j hK hKT psi hpsi u
  have heqOn : ∀ᵐ z ∂mu.restrict K, z ∈ interior K →
      v.1 z = psi z * ClosableManifold.chartRep I (C.centres n)
        (InvariantWeakW22T.raw I mu b u.1).fn z ∧
      v.2.1 z = psi z * gradientCoeffChartReading I
          (InvariantWeakW22T.raw I mu b u.1) n i z +
        ClosableManifold.chartRep I (C.centres n)
          (InvariantWeakW22T.raw I mu b u.1).fn z *
            fderiv ℝ psi z (b i) ∧
      v.2.2 z = psi z * rawSecondChartReading I
          (InvariantWeakW22T.raw I mu b u.1) n i j z +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I mu b u.1)
          n i z * fderiv ℝ psi z (b j) +
        gradientCoeffChartReading I (InvariantWeakW22T.raw I mu b u.1)
          n j z * fderiv ℝ psi z (b i) +
        ClosableManifold.chartRep I (C.centres n)
          (InvariantWeakW22T.raw I mu b u.1).fn z *
            fderiv ℝ (fun y ↦ fderiv ℝ psi y (b i)) z (b j) := by
    filter_upwards [heq] with z hz hzK
    simpa only [ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
      (CompactChartL2Transport.testDomain_subset_chartU I
        (C.fullAtlas I) n (hKU hzK))] using hz
  refine ⟨⟨H.1.1.congr_ae_on
    (heqOn.mono (fun _ hz h ↦ (hz h).1.symm))
    (heqOn.mono (fun _ hz h ↦ (hz h).2.1.symm)),
    H.1.2.congr_ae_on
      (heqOn.mono (fun _ hz h ↦ (hz h).2.1.symm))
      (heqOn.mono (fun _ hz h ↦ (hz h).2.2.symm))⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L,
    (Lp.memLp v.2.2).restrict L⟩

/-- Localization on the completed intrinsic carrier. -/
def completedLocalizedReadingsToHaarL2 :
    X I mu b C rho delta hE →L[ℝ]
      (Lp ℝ 2 (mu.restrict K) × Lp ℝ 2 (mu.restrict K) ×
        Lp ℝ 2 (mu.restrict K)) :=
  (localizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
    n i j hK hKT psi hpsi).fromCompletion

theorem completedLocalizedReadingsToHaarL2_coe
    (u : Raw I mu b C rho delta hE) :
    completedLocalizedReadingsToHaarL2 I mu b C rho delta hE
      hrho hpos n i j hK hKT psi hpsi
        (u : X I mu b C rho delta hE) =
      localizedReadingsToHaarL2 I mu b C rho delta hE
        hrho hpos n i j hK hKT psi hpsi u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

/-- Canonical compact-chart reading of the global scalar class carried by a
completed intrinsic element. -/
def completedValueToHaarL2 :
    X I mu b C rho delta hE →L[ℝ] Lp ℝ 2 (mu.restrict K) :=
  (GlobalScalarWeakLimits.weightedL2ToHaarL2 I mu b (C.centres n)
      rho hrho hpos (2 * delta) hK hKT).comp
    (RiemannianCompatibleWeakToW12.valueToW02
      I mu b C rho delta hE hrho hpos)

/-- On raw carriers, the canonical chart scalar is the literal scalar slot
composed with the inverse full chart. -/
theorem completedValueToHaarL2_coe_ae
    (u : Raw I mu b C rho delta hE) :
    (completedValueToHaarL2 I mu b C rho delta hE hrho hpos
      n hK hKT (u : X I mu b C rho delta hE) : E → ℝ) =ᵐ[mu.restrict K]
        fun z ↦ (InvariantWeakW22T.raw I mu b u.1).fn
          ((extChartAt I (C.centres n)).symm z) := by
  let q : Lp ℝ 2 (MS.mu0 I mu b rho delta) :=
    RiemannianCompatibleWeakToW12.valueToW02
      I mu b C rho delta hE hrho hpos (u : X I mu b C rho delta hE)
  let S := (extChartAt I (C.centres n)).symm '' K
  have hq := RiemannianCompatibleWeakToW12.valueToW02_coe_ae
    I mu b C rho delta hE hrho hpos u
  have hr := (GlobalScalarWeakLimits.restrictGlobalL2_coe_ae
    (MS.mu0 I mu b rho delta) S q).trans (ae_restrict_of_ae hq)
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    I mu b (C.centres n) hrho hpos (2 * delta) hK hKT hr
  have hc := CompactChartL2Transport.chartLpToHaarL2_coe_ae
    I mu b (C.centres n) rho hrho hpos (2 * delta) hK hKT
      (GlobalScalarWeakLimits.restrictGlobalL2
        (MS.mu0 I mu b rho delta) S q)
  exact hc.trans hp

/-- The scalar component of intrinsic localization is multiplication of the
canonical compact-chart scalar class by the cutoff. -/
theorem completedLocalizedReadingsToHaarL2_value_eq
    (x : X I mu b C rho delta hE) :
    (completedLocalizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
      n i j hK hKT psi hpsi x).1 =
      FullChartWeakLocalization.compactMultiplier mu hK psi hpsi.continuous
        (completedValueToHaarL2 I mu b C rho delta hE hrho hpos
          n hK hKT x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
      rw [completedLocalizedReadingsToHaarL2_coe]
      apply Lp.ext
      change ((localizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
        n i j hK hKT psi hpsi u).1 : E → ℝ) =ᵐ[mu.restrict K]
          (FullChartWeakLocalization.compactMultiplier mu hK psi hpsi.continuous
            (completedValueToHaarL2 I mu b C rho delta hE hrho hpos
              n hK hKT (u : X I mu b C rho delta hE)) : E → ℝ)
      have hl := localizedReadingsToHaarL2_coe_ae
        I mu b C rho delta hE hrho hpos n i j hK hKT psi hpsi u
      have hv := completedValueToHaarL2_coe_ae
        I mu b C rho delta hE hrho hpos n hK hKT u
      have hm := FullChartWeakLocalization.compactMultiplier_coe_ae
        mu hK psi hpsi.continuous
          (completedValueToHaarL2 I mu b C rho delta hE hrho hpos
            n hK hKT (u : X I mu b C rho delta hE)) hv
      exact Filter.EventuallyEq.trans (hl.mono (fun _ hz ↦ hz.1)) hm.symm

/-- The localized value is the cutoff times the same global scalar `L²`
class used by the canonical weak `W¹,²` reading. -/
theorem completedLocalizedReadingsToHaarL2_value_ae
    (x : X I mu b C rho delta hE) :
    ((completedLocalizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
      n i j hK hKT psi hpsi x).1 : E → ℝ) =ᵐ[mu.restrict K]
        fun z ↦ psi z *
          (show Lp ℝ 2 (MS.mu0 I mu b rho delta) from
            RiemannianCompatibleWeakToW12.valueToW02
              I mu b C rho delta hE hrho hpos x)
                ((extChartAt I (C.centres n)).symm z) := by
  rw [completedLocalizedReadingsToHaarL2_value_eq]
  let q : Lp ℝ 2 (MS.mu0 I mu b rho delta) :=
    RiemannianCompatibleWeakToW12.valueToW02
      I mu b C rho delta hE hrho hpos x
  let S := (extChartAt I (C.centres n)).symm '' K
  have hr := GlobalScalarWeakLimits.restrictGlobalL2_coe_ae
    (MS.mu0 I mu b rho delta) S q
  have hp := CompactChartL2Transport.comp_symm_ae_eq_of_compactWeighted_ae_eq
    I mu b (C.centres n) hrho hpos (2 * delta) hK hKT hr
  have hc := CompactChartL2Transport.chartLpToHaarL2_coe_ae
    I mu b (C.centres n) rho hrho hpos (2 * delta) hK hKT
      (GlobalScalarWeakLimits.restrictGlobalL2
        (MS.mu0 I mu b rho delta) S q)
  exact FullChartWeakLocalization.compactMultiplier_coe_ae
    mu hK psi hpsi.continuous
      (completedValueToHaarL2 I mu b C rho delta hE hrho hpos
        n hK hKT x) (hc.trans hp)

/-- Closedness passes the localized weak second derivatives to every
completed intrinsic element. -/
theorem completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph
    (x : X I mu b C rho delta hE) :
    completedLocalizedReadingsToHaarL2 I mu b C rho delta hE hrho hpos
        n i j hK hKT psi hpsi x ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact (WeakDerivativeLimits.isClosed_weakSecondLpGraph
        (mu.restrict K) (interior K) (b i) (b j)).preimage
          (completedLocalizedReadingsToHaarL2 I mu b C rho delta hE
            hrho hpos n i j hK hKT psi hpsi).continuous
  | ih u =>
      rw [completedLocalizedReadingsToHaarL2_coe]
      exact localizedReadingsToHaarL2_mem_weakSecondLpGraph
        I mu b C rho delta hE hrho hpos n i j hK hKT psi hpsi u

/-- The sum of the three localized energies is bounded by the raw
localization operator norm. -/
theorem completedLocalizedReadingsToHaarL2_energy_le
    (x : X I mu b C rho delta hE) :
    let v := completedLocalizedReadingsToHaarL2 I mu b C rho delta hE
      hrho hpos n i j hK hKT psi hpsi x
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
      3 * ‖localizedReadingsToHaarL2 I mu b C rho delta hE
        hrho hpos n i j hK hKT psi hpsi‖ ^ 2 * ‖x‖ ^ 2 := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
      rw [completedLocalizedReadingsToHaarL2_coe,
        UniformSpace.Completion.norm_coe]
      let T := localizedReadingsToHaarL2 I mu b C rho delta hE
        hrho hpos n i j hK hKT psi hpsi
      let v := T u
      have h := T.le_opNorm u
      have h0 := mul_self_le_mul_self (norm_nonneg v.1)
        ((norm_fst_le v).trans h)
      have h1 := mul_self_le_mul_self (norm_nonneg v.2.1)
        (((norm_fst_le v.2).trans (norm_snd_le v)).trans h)
      have h2 := mul_self_le_mul_self (norm_nonneg v.2.2)
        (((norm_snd_le v.2).trans (norm_snd_le v)).trans h)
      change ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤ _
      nlinarith

/-- Every full-chart point admits a single compact buffer and cutoff which
work for all completed intrinsic elements and all ordered basis directions. -/
theorem exists_boundary_localization
    {z : E} (hz : z ∈ (extChartAt I (C.centres n)).target) :
    ∃ (K : Set E) (psi : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I (C.centres n)).target)
      (hpsi : ContDiff ℝ ∞ psi),
      HasCompactSupport psi ∧ psi =ᶠ[nhds z] 1 ∧
      tsupport psi ∩ range I ⊆ K ∧
      tsupport psi ∩ interior (range I) ⊆ interior K ∧
      ∀ (i j : Fin 2) (x : X I mu b C rho delta hE),
        let v := completedLocalizedReadingsToHaarL2 I mu b C rho delta hE
          hrho hpos n i j hK hKT psi hpsi x
        v ∈ WeakDerivativeLimits.weakSecondLpGraph
            (mu.restrict K) (interior K) (b i) (b j) ∧
          ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
            3 * ‖localizedReadingsToHaarL2 I mu b C rho delta hE
              hrho hpos n i j hK hKT psi hpsi‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨K, psi, hK, hKT, hpsi, hcs, hone, hs, hsi⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I (C.centres n) hz
  refine ⟨K, psi, hK, hKT, hpsi, hcs, hone, hs, hsi, fun i j x ↦ ?_⟩
  exact ⟨completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph
      I mu b C rho delta hE hrho hpos n i j hK hKT psi hpsi x,
    completedLocalizedReadingsToHaarL2_energy_le
      I mu b C rho delta hE hrho hpos n i j hK hKT psi hpsi x⟩

end SteklovLean.RiemannianFullChartWeakLocalization

section AxiomCheck

#print axioms SteklovLean.RiemannianFullChartWeakLocalization.localizedReadingsToHaarL2
#print axioms SteklovLean.RiemannianFullChartWeakLocalization.localizedReadingsToHaarL2_mem_weakSecondLpGraph
#print axioms SteklovLean.RiemannianFullChartWeakLocalization.completedLocalizedReadingsToHaarL2_mem_weakSecondLpGraph
#print axioms SteklovLean.RiemannianFullChartWeakLocalization.exists_boundary_localization

end AxiomCheck
