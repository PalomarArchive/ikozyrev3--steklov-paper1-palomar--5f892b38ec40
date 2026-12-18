module

public import SteklovLean.RiemannianFullChartWeakLocalization
public import SteklovLean.WeakCutoffDomainExtension
public import SteklovLean.RestrictedL2ZeroExtension

@[expose] public section

/-!
# Extending localized full-chart weak functions inside the model

The artificial compact chart edge is removed by a cutoff and isometric zero
extension. The weak test domain is the interior of the model range. No weak
identity across the physical boundary, trace, or smooth density is assumed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartWeakDomainExtension

open GenuineWeakW22 InvariantWeakW22
open BoundaryInteriorAtlas WeakDeriv RiemannianFullChartWeakLocalization RestrictedL2ZeroExtension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

/-- The localized restricted L² classes satisfy both weak identities for
every test supported in the model interior, even outside the original chart. -/
theorem localizedReadings_weak_on_model
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (u : Raw I μ b C rho δ hE) :
    localizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ u ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior (range I)) (b i) (b j) := by
  let v := localizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ u
  let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z)
  let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
  let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
  have hu := InvariantWeakW22T.data I μ b u.1
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have hraw (i j : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict K)
      f (g i) (s i j) (b i) (b j) (interior K) := by
    have H := ((hu.weak_reading n i j).restrict hKU).restrict_measure hK.measurableSet interior_subset
    apply H.congr_on
    · intro z hz
      exact ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
        (CompactChartL2Transport.testDomain_subset_chartU I (C.fullAtlas I) n (hKU hz))
    · exact fun _ _ ↦ rfl
    · exact fun _ _ ↦ rfl
  let Q := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2
    I μ b C rho δ hE hrho hpos n i j hK hKT u
  have hQ := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos n i j hK hKT u
  have hmem : MemLp f 2 (μ.restrict K) ∧
      (∀ k, MemLp (g k) 2 (μ.restrict K)) ∧
      ∀ k l, MemLp (s k l) 2 (μ.restrict K) := by
    refine ⟨(Lp.memLp Q.1).ae_eq (hQ.mono (fun _ hz ↦ hz.1)), ?_, ?_⟩
    · intro k
      let R := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n k k hK hKT u
      have hR := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
        I μ b C rho δ hE hrho hpos n k k hK hKT u
      exact (Lp.memLp R.2.1).ae_eq (hR.mono (fun _ hz ↦ hz.2.1))
    · intro k l
      let R := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n k l hK hKT u
      have hR := RiemannianFullChartWeakRestriction.chartReadingsToHaarL2_coe_ae
        I μ b C rho δ hE hrho hpos n k l hK hKT u
      exact (Lp.memLp R.2.2).ae_eq (hR.mono (fun _ hz ↦ hz.2.2))
  have H := WeakCutoffDomainExtension.weakSecond_mul_on_of_support (hraw i j).1 (hraw j i).1.1
    hmem.1 (hmem.2.1 i) (hmem.2.1 j) (hmem.2.2 i j) hψ hs
  have heq := localizedReadingsToHaarL2_coe_ae I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ u
  refine ⟨⟨H.1.1.congr_ae_on
    (heq.mono (fun _ hz _ ↦ hz.1.symm)) (heq.mono (fun _ hz _ ↦ hz.2.1.symm)),
    H.1.2.congr_ae_on (heq.mono (fun _ hz _ ↦ hz.2.1.symm))
      (heq.mono (fun _ hz _ ↦ hz.2.2.symm))⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L, (Lp.memLp v.2.2).restrict L⟩

/-- The larger test domain is valid for every completed compatible weak
element, by its actual weak representative. -/
theorem completedLocalizedReadings_weak_on_model
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (x : X I μ b C rho δ hE) :
    completedLocalizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph (μ.restrict K) (interior (range I)) (b i) (b j) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact (WeakDerivativeLimits.isClosed_weakSecondLpGraph
        (μ.restrict K) (interior (range I)) (b i) (b j)).preimage
          (completedLocalizedReadingsToHaarL2 I μ b C rho δ hE
            hrho hpos n i j hK hKT ψ hψ).continuous
  | ih u =>
      rw [completedLocalizedReadingsToHaarL2_coe]
      exact localizedReadings_weak_on_model I μ b C rho δ hE
        hrho hpos n i j hK hKT ψ hψ hs u

/-- The localized three-slot jet, extended by zero as L² classes on the
whole ambient model space. Its weak derivatives will be tested only inside
the model range. -/
def extendedReadingsToHaarL2 :
    X I μ b C rho δ hE →L[ℝ]
      (Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  let Z := (zeroExtension μ hK.measurableSet).toContinuousLinearMap
  (Z.prodMap (Z.prodMap Z)).comp
    (completedLocalizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ)

/-- Extension removes the artificial chart edge while preserving the
genuine first and second weak derivatives everywhere in the model interior. -/
theorem extendedReadings_weak_on_model
    (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (x : X I μ b C rho δ hE) :
    extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph μ (interior (range I)) (b i) (b j) := by
  exact zeroExtension_weakSecond μ hK.measurableSet
    (completedLocalizedReadings_weak_on_model I μ b C rho δ hE hrho hpos
      n i j hK hKT ψ hψ hs x)

/-- The extended scalar is precisely the cutoff times the actual global
scalar projection, with zero extension outside the compact buffer. -/
theorem extendedReadings_value_ae
    (x : X I μ b C rho δ hE) :
    ((extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x).1 : E → ℝ)
      =ᵐ[μ] K.indicator (fun z ↦ ψ z *
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          RiemannianCompatibleWeakToW12.valueToW02
            I μ b C rho δ hE hrho hpos x)
            ((extChartAt I (C.centres n)).symm z)) :=
  zeroExtension_coe_ae μ hK.measurableSet _
    (completedLocalizedReadingsToHaarL2_value_ae I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x)

/-- On each genuine weak representative, all three extended slots are the
actual zero-extended Leibniz expressions. This identifies the first slots for
different ordered pairs with the same original gradient coefficients. -/
theorem extendedReadings_coe_ae
    (u : Raw I μ b C rho δ hE) :
    let v := extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ
      (u : X I μ b C rho δ hE)
    let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    ∀ᵐ z ∂μ,
      v.1 z = K.indicator (fun z ↦ ψ z * f z) z ∧
      v.2.1 z = K.indicator (fun z ↦ ψ z * g i z + f z * fderiv ℝ ψ z (b i)) z ∧
      v.2.2 z = K.indicator (fun z ↦ ψ z * s i j z + g i z * fderiv ℝ ψ z (b j) +
        g j z * fderiv ℝ ψ z (b i) + f z * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) z (b j)) z := by
  let w := localizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ u
  have hw := localizedReadingsToHaarL2_coe_ae I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ u
  dsimp only
  simp only [extendedReadingsToHaarL2, ContinuousLinearMap.comp_apply,
    completedLocalizedReadingsToHaarL2_coe]
  filter_upwards [zeroExtension_coe_ae μ hK.measurableSet w.1 (hw.mono (fun _ hz ↦ hz.1)),
    zeroExtension_coe_ae μ hK.measurableSet w.2.1 (hw.mono (fun _ hz ↦ hz.2.1)),
    zeroExtension_coe_ae μ hK.measurableSet w.2.2 (hw.mono (fun _ hz ↦ hz.2.2))] with z hz0 hz1 hz2
  exact ⟨hz0, hz1, hz2⟩

/-- Zero extension preserves each slot norm, and hence their total energy,
exactly. In particular no new geometric estimate is an input. -/
theorem extendedReadings_energy_eq
    (x : X I μ b C rho δ hE) :
    let v := extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
    let w := completedLocalizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 = ‖w.1‖ ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 := by
  let w := completedLocalizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
  change ‖zeroExtension μ hK.measurableSet w.1‖ ^ 2 +
    ‖zeroExtension μ hK.measurableSet w.2.1‖ ^ 2 + ‖zeroExtension μ hK.measurableSet w.2.2‖ ^ 2 =
      ‖w.1‖ ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2
  rw [norm_zeroExtension, norm_zeroExtension, norm_zeroExtension]

/-- All extended local L² energies are bounded uniformly in the original
global compatible graph norm, with the already constructed cutoff constant. -/
theorem extendedReadings_energy_le
    (x : X I μ b C rho δ hE) :
    let v := extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
    ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
      3 * ‖localizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2 * ‖x‖ ^ 2 := by
  exact (extendedReadings_energy_eq I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x).trans_le
    (completedLocalizedReadingsToHaarL2_energy_le I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x)

/-- All extended slots vanish outside the closed model range, a.e. for the
ambient Haar measure. Their nonzero boundary traces are not evaluated here. -/
theorem extendedReadings_zero_ae_outside_model
    (x : X I μ b C rho δ hE) :
    let v := extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
    ∀ᵐ z ∂μ, z ∉ range I → v.1 z = 0 ∧ v.2.1 z = 0 ∧ v.2.2 z = 0 := by
  let w := completedLocalizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
  filter_upwards [zeroExtension_coe_ae μ hK.measurableSet w.1 Filter.EventuallyEq.rfl,
    zeroExtension_coe_ae μ hK.measurableSet w.2.1 Filter.EventuallyEq.rfl,
    zeroExtension_coe_ae μ hK.measurableSet w.2.2 Filter.EventuallyEq.rfl] with z hz0 hz1 hz2 hz
  have hzK : z ∉ K := fun hzK ↦ hz (extChartAt_target_subset_range (C.centres n) (hKT hzK))
  exact ⟨hz0.trans (indicator_of_notMem hzK _), hz1.trans (indicator_of_notMem hzK _),
    hz2.trans (indicator_of_notMem hzK _)⟩

/-- A point of the full chart supplies one cutoff and buffer whose extended
jets work for every weak element on the whole model interior. This constructor
has no input local energy bound, extension, trace or smooth approximation. -/
theorem exists_boundary_domain_extension {z : E} (hz : z ∈ (extChartAt I (C.centres n)).target) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt I (C.centres n)).target) (hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧ tsupport ψ ∩ range I ⊆ K ∧
      tsupport ψ ∩ interior (range I) ⊆ interior K ∧
      ∀ (i j : Fin 2)
        (x : X I μ b C rho δ hE),
        let v := extendedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x
        v ∈ WeakDerivativeLimits.weakSecondLpGraph μ (interior (range I)) (b i) (b j) ∧
        ‖v.1‖ ^ 2 + ‖v.2.1‖ ^ 2 + ‖v.2.2‖ ^ 2 ≤
          3 * ‖localizedReadingsToHaarL2 I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs, hsi⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff I (C.centres n) hz
  refine ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs, hsi, fun i j x ↦ ?_⟩
  exact ⟨extendedReadings_weak_on_model I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ hsi x,
    extendedReadings_energy_le I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x⟩

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.localizedReadings_weak_on_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedReadings_weak_on_model

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.completedLocalizedReadings_weak_on_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completedLocalizedReadings_weak_on_model

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadingsToHaarL2

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_weak_on_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_weak_on_model

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_value_ae

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_coe_ae

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_energy_eq

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_energy_le

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.extendedReadings_zero_ae_outside_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extendedReadings_zero_ae_outside_model

/-- info: 'SteklovLean.RiemannianFullChartWeakDomainExtension.exists_boundary_domain_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_boundary_domain_extension

end SteklovLean.RiemannianFullChartWeakDomainExtension
