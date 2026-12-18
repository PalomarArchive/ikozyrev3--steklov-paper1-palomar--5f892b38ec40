module

public import SteklovLean.RiemannianWeakW22CarrierAssembly
public import SteklovLean.LocalWeakSecondCutoff
public import SteklovLean.WeakLocalMeasureRestriction

@[expose] public section

/-!
# Transport from a neighbourhood weak carrier to an arbitrary interior chart

The weak carrier produced by the intrinsic Poisson argument is assembled from
compact physical neighbourhoods, rather than from a preselected full atlas.
This module localizes one of those source charts inside its actual open test
domain and transports its ordered weak second derivatives to any target chart.
It is deliberately independent of global weighted membership.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianNeighborhoodCarrierTransport

open GenuineWeakW22 InvariantWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (A : WeakW22Atlas (M := M) I) (n : ℕ) (c : M)
  (u : WeakW22Raw I A)

/-- A physical neighbourhood patch becomes an ordinary Euclidean
neighbourhood in source coordinates at every interior point.  Consequently
the coordinate lies in the actual weak test domain, not merely in the model
patch. -/
theorem mem_testDomain_of_patch_mem_nhds {p : M}
    (hN : A.patch n ∈ 𝓝 p) (hp : p ∈ I.interior M) :
    extChartAt I (A.centres n) p ∈ WeakW22Atlas.testDomain I A n := by
  have hpA : p ∈ A.patch n := mem_of_mem_nhds hN
  have hps : p ∈ (extChartAt I (A.centres n)).source := A.patch_subset_source n hpA
  have hyint : extChartAt I (A.centres n) p ∈ interior (range I) :=
    ((mem_chartU_iff_isInteriorPoint I (A.centres n) p hps).mpr hp).2
  rw [WeakW22Atlas.testDomain, mem_interior_iff_mem_nhds]
  exact extChartAt_image_nhds_mem_nhds_of_mem_interior_range hps hyint hN

/-- Neighbourhood patches cover every target interior chart by source
overlaps whose inverse coordinates lie in their genuine weak test domains. -/
theorem exists_source_testDomain
    (hcover : ∀ p : M, ∃ n, A.patch n ∈ 𝓝 p) {z : E} (hz : z ∈ chartU I c) :
    ∃ n : ℕ,
      z ∈ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target ∧
      ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z ∈
        WeakW22Atlas.testDomain I A n := by
  let p := (extChartAt I c).symm z
  have hpc : p ∈ (extChartAt I c).source := (extChartAt I c).map_target hz.1
  have hpint : p ∈ I.interior M :=
    (mem_chartU_iff_isInteriorPoint I c p hpc).mp (by
      simpa only [p, (extChartAt I c).right_inv hz.1] using hz)
  obtain ⟨n, hn⟩ := hcover p
  have hpA : p ∈ A.patch n := mem_of_mem_nhds hn
  have hps : p ∈ (extChartAt I (A.centres n)).source := A.patch_subset_source n hpA
  refine ⟨n, ?_, ?_⟩
  · change z ∈ (extChartAt I c).target ∧
      (extChartAt I c).symm z ∈ (extChartAt I (A.centres n)).source
    exact ⟨hz.1, hps⟩
  · have ht := mem_testDomain_of_patch_mem_nhds I A n hn hpint
    change extChartAt I (A.centres n) ((extChartAt I c).symm z) ∈
      WeakW22Atlas.testDomain I A n
    exact ht

/-- Open target coordinates on which one source neighbourhood both overlaps
the target chart and lies in its genuine weak test domain. -/
def targetDomain : Set E :=
  let T := (extChartAt I (A.centres n)).symm.trans (extChartAt I c)
  interior T.target ∩ interior (range I) ∩ T.symm ⁻¹' WeakW22Atlas.testDomain I A n

/-- The target domain attached to a neighbourhood carrier patch is open. -/
theorem isOpen_targetDomain : IsOpen (targetDomain I A n c) := by
  let T := (extChartAt I (A.centres n)).symm.trans (extChartAt I c)
  have hcont : ContinuousOn T.symm (interior T.target ∩ interior (range I)) := by
    have H := (contDiffOn_ext_coord_change (I := I) (n := (∞ : WithTop ℕ∞))
      (A.centres n) c).continuousOn
    have HT : ContinuousOn T.symm T.target := by
      have H' : ContinuousOn
          ((extChartAt I (A.centres n) : M → E) ∘ ((extChartAt I c).symm : E → M))
          T.target := by
        simpa only [T, ext_coord_change_source_eq_target] using H
      exact H'.congr (fun _ _ ↦ rfl)
    exact HT.mono (inter_subset_left.trans interior_subset)
  exact hcont.isOpen_inter_preimage (isOpen_interior.inter isOpen_interior)
    (WeakW22Atlas.isOpen_testDomain I A n)

/-- The open target domains of all neighbourhood patches cover every
interior coordinate point. -/
theorem cover_target
    (hcover : ∀ p : M, ∃ n, A.patch n ∈ 𝓝 p) :
    chartU I c ⊆ ⋃ n : ℕ, targetDomain I A n c := by
  intro z hz
  obtain ⟨n, hzT, hzD⟩ := exists_source_testDomain I A c hcover hz
  apply mem_iUnion.mpr
  refine ⟨n, ⟨?_, hz.2⟩, hzD⟩
  have hi := mem_interior_ext_coord_change_source_of_mem_interior_range
    (A.centres n) c (by
      simpa only [ext_coord_change_source_eq_target] using hzT) hz.2
  simpa only [ext_coord_change_source_eq_target] using hi

/-- Membership in a target transport domain remembers membership of the
underlying physical point in the source carrier patch. -/
theorem physical_mem_patch_of_mem_targetDomain {z : E}
    (hz : z ∈ targetDomain I A n c) :
    (extChartAt I c).symm z ∈ A.patch n := by
  let T := (extChartAt I (A.centres n)).symm.trans (extChartAt I c)
  have hzT : z ∈ T.target := interior_subset hz.1.1
  have hyD : T.symm z ∈ WeakW22Atlas.testDomain I A n := hz.2
  have hyM : T.symm z ∈ WeakW22Atlas.modelPatch I A n :=
    WeakW22Atlas.testDomain_subset_modelPatch I A n hyD
  obtain ⟨q, hq, hqy⟩ := hyM
  have hqs : q ∈ (extChartAt I (A.centres n)).source := A.patch_subset_source n hq
  have hps : (extChartAt I c).symm z ∈ (extChartAt I (A.centres n)).source := hzT.2
  have heq : extChartAt I (A.centres n) q =
      extChartAt I (A.centres n) ((extChartAt I c).symm z) := by
    rw [hqy]
    rfl
  have hqp : q = (extChartAt I c).symm z :=
    (extChartAt I (A.centres n)).injOn hqs hps heq
  rwa [← hqp]

/-- The original scalar localized by a multiplier supported in the actual
source test domain. -/
def scalar (ψ : E → ℝ) (p : M) : ℝ :=
  ChartPush.chartPush I (A.centres n) ψ p * u.fn p

/-- Localized first source-chart coefficient. -/
def sourceFirst (ψ : E → ℝ) (i : Fin 2) : E → ℝ :=
  LocalWeakSecondCutoff.first ψ (chartRep I (A.centres n) u.fn)
    (gradientCoeffChartReading I u n i) (b i)

/-- Localized ordered second source-chart coefficient. -/
def sourceSecond (ψ : E → ℝ) (i j : Fin 2) : E → ℝ :=
  LocalWeakSecondCutoff.second ψ (chartRep I (A.centres n) u.fn)
    (gradientCoeffChartReading I u n i) (gradientCoeffChartReading I u n j)
    (rawSecondChartReading I u n i j) (b i) (b j)

/-- A local weak graph becomes a global compactly supported graph after
cutting off inside its own open test domain. -/
theorem global_jet
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ WeakW22Atlas.testDomain I A n) :
    (∀ i j, HasWeakSecondLineDerivAt μ
      (chartRep I (A.centres n) (scalar I A n u ψ))
      (sourceFirst I b A n u ψ i) (sourceSecond I b A n u ψ i j) (b i) (b j)) ∧
    MemLp (chartRep I (A.centres n) (scalar I A n u ψ)) 2 μ ∧
    (∀ i, MemLp (sourceFirst I b A n u ψ i) 2 μ) ∧
    (∀ i j, MemLp (sourceSecond I b A n u ψ i j) 2 μ) := by
  have Hw (j : Fin 2) : HasWeakLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn) (gradientCoeffChartReading I u n j)
      (b j) (WeakW22Atlas.testDomain I A n) := by
    refine ⟨(hweak j j).1.1, ?_⟩
    intro K hK hKU
    exact ⟨((hweak j j).2 K hK hKU).1, ((hweak j j).2 K hK hKU).2.1⟩
  have HG (i j : Fin 2) := LocalWeakSecondCutoff.global_jet
    (WeakW22Atlas.isOpen_testDomain I A n) (hweak i j) (Hw j) hψ hψc hs
  have he : chartRep I (A.centres n) (scalar I A n u ψ) =
      fun z ↦ ψ z * chartRep I (A.centres n) u.fn z :=
    chartRep_chartPush_mul I (A.centres n) ψ _
  refine ⟨?_, ?_, fun i ↦ (HG i 0).2.2.1, fun i j ↦ (HG i j).2.2.2⟩
  · intro i j
    rw [he]
    exact (HG i j).1
  · rw [he]
    exact (HG 0 0).2.1

/-- Localization retains the original scalar wherever the source cutoff is one. -/
theorem scalar_eq_of_one (ψ : E → ℝ) {p : M}
    (hp : p ∈ (extChartAt I (A.centres n)).source)
    (hψ : ψ (extChartAt I (A.centres n) p) = 1) :
    scalar I A n u ψ p = u.fn p := by
  have hp' : p ∈ (chartAt H (A.centres n)).source := by
    simpa only [extChartAt_source] using hp
  simp only [scalar, ChartPush.chartPush_eq_of_mem I (A.centres n) ψ hp', hψ, one_mul]

/-- Inverse-Jacobian reading of the source first coefficients in the target chart. -/
def firstReading (i : Fin 2) (z : E) : ℝ :=
  basisCovector b (fun k ↦ gradientCoeffChartReading I u n k
    (((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z))
    (extCoordChangeFirst (I := I) (A.centres n) c z (b i))

/-- The true raw second-chain reading in the target chart. -/
def secondReading (i j : Fin 2) (z : E) : ℝ :=
  rawSecondChain (extCoordChangeFirst (I := I) (A.centres n) c z)
    (extCoordChangeSecond (I := I) (A.centres n) c z)
    (basisCovector b (fun k ↦ gradientCoeffChartReading I u n k
      (((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z)))
    (basisBilinear b (fun k l ↦ rawSecondChartReading I u n k l
      (((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm z))) (b i) (b j)

/-- The source weak graph transports across a compact target overlap whenever
the inverse image of that compact lies in the source test domain. -/
theorem weak_second_on_compact
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target)
    (hKint : K ⊆ interior (range I))
    (hKsource : ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm '' K ⊆
      WeakW22Atlas.testDomain I A n) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2
      (μ.restrict ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target)
      (chartRep I c u.fn) (firstReading I b A n c u i)
      (secondReading I b A n c u i j) (b i) (b j) K := by
  let T := (extChartAt I (A.centres n)).symm.trans (extChartAt I c)
  obtain ⟨hL, _⟩ :=
    isCompact_inverse_image_ext_coord_change_subset_interior_source
      (I := I) c (A.centres n) hK hKT hKint
  obtain ⟨ψ, hψ, hψc, hs, hone, _⟩ :=
    exists_contDiff_cutoff_one_on_compact_subset_open hL
      (WeakW22Atlas.isOpen_testDomain I A n) hKsource
  let q := scalar I A n u ψ
  let g := sourceFirst I b A n u ψ
  let h := sourceSecond I b A n u ψ
  obtain ⟨hw, hf, hg, hh⟩ := global_jet I μ b A n u hweak ψ hψ hψc hs
  have Hchain := rawSecondChain_second_family_of_source (I := I) μ b c (A.centres n) q
    hw hf hg hh hK hKT hKint i j
  have hnear (z : E) (hz : z ∈ K) : ψ =ᶠ[𝓝 (T.symm z)] 1 :=
    eventually_nhdsSet_iff_forall.mp hone _ ⟨z, hz, rfl⟩
  have hfirst (z : E) (hz : z ∈ K) (k : Fin 2) : g k (T.symm z) =
      gradientCoeffChartReading I u n k (T.symm z) :=
    LocalWeakSecondCutoff.first_eq_of_eventually_one _ _ _ (hnear z hz)
  have hsecond (z : E) (hz : z ∈ K) (k l : Fin 2) : h k l (T.symm z) =
      rawSecondChartReading I u n k l (T.symm z) :=
    LocalWeakSecondCutoff.second_eq_of_eventually_one _ _ _ _ _ _ (hnear z hz)
  apply Hchain.congr_on
  · intro z hz
    have hzt : z ∈ (extChartAt I c).target := ext_coord_change_target_subset c
      (A.centres n) (hKT hz)
    have hzu : z ∈ chartU I c := ⟨hzt, hKint hz⟩
    rw [chartRep_eq_of_mem I c q hzu, chartRep_eq_of_mem I c _ hzu]
    apply scalar_eq_of_one I A n u ψ
    · exact (hKT hz).2
    · exact (hnear z hz).eq_of_nhds
  · intro z hz
    change basisCovector b (fun k ↦ g k (T.symm z)) _ = _
    simp only [firstReading, hfirst z hz]
    rfl
  · intro z hz
    change rawSecondChain _ _ (basisCovector b (fun k ↦ g k (T.symm z)))
      (basisBilinear b (fun k l ↦ h k l (T.symm z))) _ _ = _
    simp only [secondReading, hfirst z hz, hsecond z hz]
    rfl

/-- The same transported compact weak graph is valid for the original Haar
measure; restricting the measure to the overlap only removed irrelevant tests. -/
theorem weak_second_on_compact_haar
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n))
    {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).target)
    (hKint : K ⊆ interior (range I))
    (hKsource : ((extChartAt I (A.centres n)).symm.trans (extChartAt I c)).symm '' K ⊆
      WeakW22Atlas.testDomain I A n) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c u.fn)
      (firstReading I b A n c u i) (secondReading I b A n c u i j) (b i) (b j) K :=
  WeakLocalMeasureRestriction.weakSecond
    (measurableSet_ext_coord_change_target (I := I) c (A.centres n)) hKT
    (weak_second_on_compact I μ b A n c u hweak hK hKT hKint hKsource i j)

/-- One source patch supplies its transformed weak graph on the whole open
target domain attached to that patch. -/
theorem weak_second_on_targetDomain
    (hweak : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n)) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (chartRep I c u.fn)
      (firstReading I b A n c u i) (secondReading I b A n c u i j)
      (b i) (b j) (targetDomain I A n c) := by
  apply WeakLocalMeasureRestriction.weakSecond_of_compacts
  intro K hK hKU
  apply weak_second_on_compact_haar I μ b A n c u hweak hK
  · intro z hz
    exact interior_subset (hKU hz).1.1
  · intro z hz
    exact (hKU hz).1.2
  · rintro _ ⟨z, hz, rfl⟩
    exact (hKU hz).2

end SteklovLean.RiemannianNeighborhoodCarrierTransport

section AxiomCheck

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTransport.mem_testDomain_of_patch_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTransport.mem_testDomain_of_patch_mem_nhds

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTransport.global_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTransport.global_jet

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTransport.cover_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTransport.cover_target

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTransport.weak_second_on_compact_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTransport.weak_second_on_compact_haar

/-- info: 'SteklovLean.RiemannianNeighborhoodCarrierTransport.weak_second_on_targetDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNeighborhoodCarrierTransport.weak_second_on_targetDomain

end AxiomCheck
