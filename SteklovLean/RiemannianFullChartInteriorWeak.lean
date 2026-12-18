module

public import SteklovLean.RiemannianFullChartWeakDomainExtension

@[expose] public section

/-!
# Intrinsic full-space weak jets for an interior cutoff

When the cutoff support lies strictly inside the compact chart buffer, the
localized intrinsic scalar and its first two weak coordinate derivatives
satisfy their identities on the whole model vector space.  This is the
immersion-free counterpart of the whole-space input used by the frozen
Fourier elliptic estimate.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFullChartInteriorWeak

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open RiemannianFullChartWeakRestriction RiemannianFullChartWeakLocalization
open RiemannianFullChartWeakDomainExtension RestrictedL2ZeroExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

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
  (rho : M → ℝ) (delta : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) (i j : Fin 2) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho delta hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion
  (Raw I μ b C rho delta hE)

/-- For a genuine intrinsic weak carrier, strict interior support upgrades
the localized derivative identities from the chart buffer to all test
functions on the model vector space. -/
theorem localized_weak_univ (hs : tsupport ψ ⊆ interior K)
    (u : Raw I μ b C rho delta hE) :
    localizedReadingsToHaarL2 I μ b C rho delta hE hrho hpos
        n i j hK hKT ψ hψ u ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (μ.restrict K) univ (b i) (b j) := by
  let v := localizedReadingsToHaarL2 I μ b C rho delta hE hrho hpos
    n i j hK hKT ψ hψ u
  let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
    ((extChartAt I (C.centres n)).symm z)
  let g := gradientCoeffChartReading I
    (InvariantWeakW22T.raw I μ b u.1) n
  let s := rawSecondChartReading I
    (InvariantWeakW22T.raw I μ b u.1) n
  have hu := InvariantWeakW22T.data I μ b u.1
  have hKU := FullChartWeakRestriction.interior_subset_testDomain I C n hKT
  have hraw (k l : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 (μ.restrict K)
      f (g k) (s k l) (b k) (b l) (interior K) := by
    have H := ((hu.weak_reading n k l).restrict hKU).restrict_measure
      hK.measurableSet interior_subset
    apply H.congr_on
    · intro z hz
      exact ClosableManifold.chartRep_eq_of_mem I (C.centres n) _
        (CompactChartL2Transport.testDomain_subset_chartU I
          (C.fullAtlas I) n (hKU hz))
    · exact fun _ _ ↦ rfl
    · exact fun _ _ ↦ rfl
  let Q := chartReadingsToHaarL2 I μ b C rho delta hE hrho hpos
    n i j hK hKT u
  have hQ := chartReadingsToHaarL2_coe_ae I μ b C rho delta hE
    hrho hpos n i j hK hKT u
  have hmem : MemLp f 2 (μ.restrict K) ∧
      (∀ k, MemLp (g k) 2 (μ.restrict K)) ∧
      ∀ k l, MemLp (s k l) 2 (μ.restrict K) := by
    refine ⟨(Lp.memLp Q.1).ae_eq (hQ.mono (fun _ hz ↦ hz.1)), ?_, ?_⟩
    · intro k
      let R := chartReadingsToHaarL2 I μ b C rho delta hE hrho hpos
        n k k hK hKT u
      have hR := chartReadingsToHaarL2_coe_ae I μ b C rho delta hE
        hrho hpos n k k hK hKT u
      exact (Lp.memLp R.2.1).ae_eq (hR.mono (fun _ hz ↦ hz.2.1))
    · intro k l
      let R := chartReadingsToHaarL2 I μ b C rho delta hE hrho hpos
        n k l hK hKT u
      have hR := chartReadingsToHaarL2_coe_ae I μ b C rho delta hE
        hrho hpos n k l hK hKT u
      exact (Lp.memLp R.2.2).ae_eq (hR.mono (fun _ hz ↦ hz.2.2))
  have H := WeakCutoffDomainExtension.weakSecond_mul_on_of_support
    (hraw i j).1 (hraw j i).1.1 hmem.1 (hmem.2.1 i) (hmem.2.1 j)
      (hmem.2.2 i j) hψ
      (show tsupport ψ ∩ univ ⊆ interior K from inter_subset_left.trans hs)
  have heq := localizedReadingsToHaarL2_coe_ae I μ b C rho delta hE
    hrho hpos n i j hK hKT ψ hψ u
  refine ⟨⟨H.1.1.congr_ae_on
    (heq.mono (fun _ hz _ ↦ hz.1.symm))
    (heq.mono (fun _ hz _ ↦ hz.2.1.symm)),
    H.1.2.congr_ae_on
      (heq.mono (fun _ hz _ ↦ hz.2.1.symm))
      (heq.mono (fun _ hz _ ↦ hz.2.2.symm))⟩, ?_⟩
  intro L _ _
  exact ⟨(Lp.memLp v.1).restrict L, (Lp.memLp v.2.1).restrict L,
    (Lp.memLp v.2.2).restrict L⟩

/-- Closedness passes the whole-space weak identities to every point of
the completed intrinsic carrier. -/
theorem completedLocalized_weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho delta hE) :
    completedLocalizedReadingsToHaarL2 I μ b C rho delta hE hrho hpos
        n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph
        (μ.restrict K) univ (b i) (b j) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
      exact (WeakDerivativeLimits.isClosed_weakSecondLpGraph
        (μ.restrict K) univ (b i) (b j)).preimage
          (completedLocalizedReadingsToHaarL2 I μ b C rho delta hE
            hrho hpos n i j hK hKT ψ hψ).continuous
  | ih u =>
      rw [completedLocalizedReadingsToHaarL2_coe]
      exact localized_weak_univ I μ b C rho delta hE hrho hpos
        n i j hK hKT ψ hψ hs u

/-- Zero extension of the intrinsic localized jet is a genuine global
weak second-order jet.  This is the exact whole-space input consumed by the
frozen Fourier estimate. -/
theorem extended_weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho delta hE) :
    extendedReadingsToHaarL2 I μ b C rho delta hE hrho hpos
        n i j hK hKT ψ hψ x ∈
      WeakDerivativeLimits.weakSecondLpGraph μ univ (b i) (b j) := by
  exact zeroExtension_weakSecond μ hK.measurableSet
    (completedLocalized_weak_univ I μ b C rho delta hE hrho hpos
      n i j hK hKT ψ hψ hs x)

end SteklovLean.RiemannianFullChartInteriorWeak

/-- info: 'SteklovLean.RiemannianFullChartInteriorWeak.localized_weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorWeak.localized_weak_univ

/-- info: 'SteklovLean.RiemannianFullChartInteriorWeak.completedLocalized_weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorWeak.completedLocalized_weak_univ

/-- info: 'SteklovLean.RiemannianFullChartInteriorWeak.extended_weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorWeak.extended_weak_univ
