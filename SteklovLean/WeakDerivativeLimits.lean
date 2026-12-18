module

public import SteklovLean.HalfSpaceGreenDensityTransfer
public import SteklovLean.InvariantWeakW22

@[expose] public section

/-!
# Compact-local L² limits preserve weak derivatives

Only the compact support of a smooth test and its derivative is used in the
limit passage. Thus global unweighted L² bounds are unnecessary. The limit
functions' compact-local L² membership is explicit; construction of these limits
from a global invariant graph Cauchy sequence remains a separate step.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace SteklovLean.WeakDerivativeLimits

open WeakDeriv EuclideanClosable HalfSpaceGreenDensityTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Convergence in L² on every compact subset of the displayed test domain.
Membership of the limits and approximants is kept in the consuming theorems. -/
def TendstoLocallyL2 (U : Set E) (f : ℕ → E → ℝ) (f₀ : E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - f₀ x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)

/-- A weak first derivative survives compact-local L² convergence of both
slots, with the same measure, direction, and test domain. -/
theorem weakLine_of_tendstoLocallyL2 {U : Set E} {v : E}
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ}
    (H : ∀ n, HasWeakLineDerivAtOnLocallyL2 μ (f n) (g n) v U)
    (hmem : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f₀ 2 (μ.restrict K) ∧ MemLp g₀ 2 (μ.restrict K))
    (hf : TendstoLocallyL2 μ U f f₀) (hg : TendstoLocallyL2 μ U g g₀) :
    HasWeakLineDerivAtOnLocallyL2 μ f₀ g₀ v U := by
  refine ⟨?_, hmem⟩
  intro φ hφ hφc hφU
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hKU : K ⊆ U := hφU
  have hφmem : MemLp φ 2 (μ.restrict K) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) hφc).restrict K
  have hdφmem : MemLp (fun x ↦ fderiv ℝ φ x v) 2 (μ.restrict K) :=
    ((contDiff_fderiv_apply hφ v).continuous.memLp_of_hasCompactSupport (μ := μ)
      (hasCompactSupport_fderiv_apply hφc v)).restrict K
  have hre : ∀ (q ψ : E → ℝ), tsupport ψ ⊆ K →
      (∫ x, q x * ψ x ∂μ.restrict K) = ∫ x, q x * ψ x ∂μ := by
    intro q ψ hψK
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψK h)), mul_zero]
  have hleft := integral_mul_tendsto hdφmem
    (fun n ↦ ((H n).2 K hK hKU).1) (hmem K hK hKU).1 (hf K hK hKU)
  have hright := integral_mul_tendsto hφmem
    (fun n ↦ ((H n).2 K hK hKU).2) (hmem K hK hKU).2 (hg K hK hKU)
  simp_rw [hre _ _ (tsupport_fderiv_apply_subset v)] at hleft
  simp_rw [hre _ _ Subset.rfl] at hright
  exact tendsto_nhds_unique hleft
    (hright.neg.congr (fun n ↦ ((H n).1 φ hφ hφc hφU).symm))

/-- Ordered second weak derivatives survive simultaneous compact-local L²
convergence. Both first-order weak identities pass to the limit separately. -/
theorem weakSecond_of_tendstoLocallyL2 {U : Set E} {v w : E}
    {f g h : ℕ → E → ℝ} {f₀ g₀ h₀ : E → ℝ}
    (H : ∀ n, HasWeakSecondLineDerivAtOnLocallyL2 μ (f n) (g n) (h n) v w U)
    (hmem : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f₀ 2 (μ.restrict K) ∧ MemLp g₀ 2 (μ.restrict K) ∧ MemLp h₀ 2 (μ.restrict K))
    (hf : TendstoLocallyL2 μ U f f₀) (hg : TendstoLocallyL2 μ U g g₀)
    (hh : TendstoLocallyL2 μ U h h₀) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ f₀ g₀ h₀ v w U := by
  have hfg := weakLine_of_tendstoLocallyL2 μ
    (fun n ↦ ⟨(H n).1.1, fun K hK hKU ↦
      ⟨((H n).2 K hK hKU).1, ((H n).2 K hK hKU).2.1⟩⟩)
    (fun K hK hKU ↦ ⟨(hmem K hK hKU).1, (hmem K hK hKU).2.1⟩) hf hg
  have hgh := weakLine_of_tendstoLocallyL2 μ
    (fun n ↦ ⟨(H n).1.2, fun K hK hKU ↦ ((H n).2 K hK hKU).2⟩)
    (fun K hK hKU ↦ (hmem K hK hKU).2) hg hh
  exact ⟨⟨hfg.1, hgh.1⟩, hmem⟩

omit [NormedSpace ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- Convergence of actual L² classes supplies compact-local convergence of
their representatives. The restriction estimate uses finite L² norms before
applying ENNReal.toReal. -/
theorem tendstoLocallyL2_of_tendsto_Lp (U : Set E)
    {f : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ} (hf : Tendsto f atTop (𝓝 f₀)) :
    TendstoLocallyL2 μ U (fun n ↦ (f n : E → ℝ)) (f₀ : E → ℝ) := by
  have hglobal : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f n x - f₀ x) 2 μ).toReal) atTop (𝓝 0) := by
    have h := tendsto_iff_dist_tendsto_zero.mp hf
    simp only [Lp.dist_def] at h
    exact h
  intro K _ _
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ hglobal
  intro n
  apply ENNReal.toReal_mono ((Lp.memLp (f n)).sub (Lp.memLp f₀)).eLpNorm_ne_top
  exact eLpNorm_restrict_le _ _ _ _

/-- The first weak derivative relation is a closed graph in the product of
two model L² spaces, with the same explicit test domain. -/
theorem isClosed_weakLineLpGraph (U : Set E) (v : E) :
    IsClosed {q : Lp ℝ 2 μ × Lp ℝ 2 μ |
      HasWeakLineDerivAtOnLocallyL2 μ q.1 q.2 v U} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq hlim
  apply weakLine_of_tendstoLocallyL2 μ hq
    (fun K _ _ ↦ ⟨(Lp.memLp q₀.1).restrict K, (Lp.memLp q₀.2).restrict K⟩)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U ((continuous_fst.tendsto q₀).comp hlim)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U ((continuous_snd.tendsto q₀).comp hlim)

/-- Ordered second derivatives form a closed graph of three model L²
classes. This does not identify the global weighted manifold graph. -/
def weakSecondLpGraph (U : Set E) (v w : E) :
    Set (Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  {q | HasWeakSecondLineDerivAtOnLocallyL2 μ q.1 q.2.1 q.2.2 v w U}

theorem isClosed_weakSecondLpGraph (U : Set E) (v w : E) :
    IsClosed (weakSecondLpGraph μ U v w) := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq hlim
  apply weakSecond_of_tendstoLocallyL2 μ hq
    (fun K _ _ ↦ ⟨(Lp.memLp q₀.1).restrict K, (Lp.memLp q₀.2.1).restrict K,
      (Lp.memLp q₀.2.2).restrict K⟩)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U ((continuous_fst.tendsto q₀).comp hlim)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U
      (((continuous_fst.comp continuous_snd).tendsto q₀).comp hlim)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U
      (((continuous_snd.comp continuous_snd).tendsto q₀).comp hlim)

/-- The model L² second-derivative graph is complete as a closed subset of
the product of three complete L² spaces. -/
instance completeSpace_weakSecondLpGraph (U : Set E) (v w : E) :
    CompleteSpace ↥(weakSecondLpGraph μ U v w) :=
  (isClosed_weakSecondLpGraph μ U v w).completeSpace_coe

/-- A Cauchy sequence of model L² weak second-derivative triples has an
actual weak derivative triple as its limit; no candidate limit is an input. -/
theorem exists_weakSecondLp_limit_of_cauchy (U : Set E) (v w : E)
    {q : ℕ → Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ}
    (hq : ∀ n, q n ∈ weakSecondLpGraph μ U v w) (hC : CauchySeq q) :
    ∃ q₀, q₀ ∈ weakSecondLpGraph μ U v w ∧ Tendsto q atTop (𝓝 q₀) := by
  obtain ⟨q₀, hlim⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨q₀, (isClosed_weakSecondLpGraph μ U v w).mem_of_tendsto hlim
    (Eventually.of_forall hq), hlim⟩

section Manifold

open Bundle Manifold ClosableManifold GenuineWeakW22 InvariantWeakW22
open scoped Manifold

variable [FiniteDimensional ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

omit [T2Space M] [IsFiniteMeasureOnCompacts μ] in
/-- Direct consumer for the invariant carrier: the full weak-reading field
survives compact-local convergence of its actual scalar, first, and second
chart readings. The geometric construction of those limits is still required. -/
theorem invariant_weak_reading_of_tendstoLocallyL2
    {rho : M → ℝ} {δ : ℝ} {hE : Module.finrank ℝ E = 2}
    {A : WeakW22Atlas (M := M) I} {u : ℕ → WeakW22Raw I A} {u₀ : WeakW22Raw I A}
    (hu : ∀ k, InvariantWeakW22Data I μ b rho δ hE A (u k))
    (hmem : ∀ n i j (K : Set E), IsCompact K → K ⊆ WeakW22Atlas.testDomain I A n →
      MemLp (chartRep I (A.centres n) u₀.fn) 2 (μ.restrict K) ∧
      MemLp (gradientCoeffChartReading I u₀ n i) 2 (μ.restrict K) ∧
      MemLp (rawSecondChartReading I u₀ n i j) 2 (μ.restrict K))
    (hf : ∀ n, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ chartRep I (A.centres n) (u k).fn) (chartRep I (A.centres n) u₀.fn))
    (hg : ∀ n i, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ gradientCoeffChartReading I (u k) n i) (gradientCoeffChartReading I u₀ n i))
    (hh : ∀ n i j, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
      (fun k ↦ rawSecondChartReading I (u k) n i j) (rawSecondChartReading I u₀ n i j)) :
    ∀ n i j, HasWeakSecondLineDerivAtOnLocallyL2 μ
      (chartRep I (A.centres n) u₀.fn) (gradientCoeffChartReading I u₀ n i)
      (rawSecondChartReading I u₀ n i j) (b i) (b j) (WeakW22Atlas.testDomain I A n) := by
  intro n i j
  exact weakSecond_of_tendstoLocallyL2 μ (fun k ↦ (hu k).weak_reading n i j)
    (hmem n i j) (hf n) (hg n i) (hh n i j)

end Manifold

/-- info: 'SteklovLean.WeakDerivativeLimits.TendstoLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TendstoLocallyL2
/-- info: 'SteklovLean.WeakDerivativeLimits.weakLine_of_tendstoLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakLine_of_tendstoLocallyL2
/-- info: 'SteklovLean.WeakDerivativeLimits.weakSecond_of_tendstoLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakSecond_of_tendstoLocallyL2
/-- info: 'SteklovLean.WeakDerivativeLimits.tendstoLocallyL2_of_tendsto_Lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendstoLocallyL2_of_tendsto_Lp
/-- info: 'SteklovLean.WeakDerivativeLimits.isClosed_weakLineLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_weakLineLpGraph
/-- info: 'SteklovLean.WeakDerivativeLimits.weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weakSecondLpGraph
/-- info: 'SteklovLean.WeakDerivativeLimits.isClosed_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_weakSecondLpGraph
/-- info: 'SteklovLean.WeakDerivativeLimits.completeSpace_weakSecondLpGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completeSpace_weakSecondLpGraph
/-- info: 'SteklovLean.WeakDerivativeLimits.exists_weakSecondLp_limit_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_weakSecondLp_limit_of_cauchy
/-- info: 'SteklovLean.WeakDerivativeLimits.invariant_weak_reading_of_tendstoLocallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invariant_weak_reading_of_tendstoLocallyL2

end SteklovLean.WeakDerivativeLimits
