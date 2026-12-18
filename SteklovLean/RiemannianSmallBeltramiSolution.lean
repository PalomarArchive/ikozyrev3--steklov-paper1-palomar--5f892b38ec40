module

public import SteklovLean.FrozenSmallBeltrami
public import SteklovLean.BeltramiL2Resolvent
public import SteklovLean.BeltramiDistributionCompatibility
public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.BeltramiLocalH1Potential
public import SteklovLean.RiemannianBeltramiCoefficient
public import SteklovLean.BasisPairJacobian
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv
namespace SteklovLean.RiemannianSmallBeltramiSolution
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)


/-- Exact invertible coordinate change with frozen normalizer B in the original
basis, followed by the standard real-pair/complex identification. -/
def normalizer (x : E)
    (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0) : E ≃L[ℝ] ℂ :=
  ((b.equivFunL.trans
    (ConjugateMetricMatrix.boundaryNormalizerLinearEquiv
      (RiemannianHarmonicConformalChart.coefficient I b c x) h00).toContinuousLinearEquiv).trans
    (Basis.finTwoProd ℝ).equivFunL.symm).trans Complex.equivRealProdCLM.symm

/-- The actual normalizer acts on actual original basis coordinates. -/
theorem normalizer_coordinates (x : E)
    (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0) (y : E) :
    (normalizer I b c x h00 y).re = b.repr y 0 ∧
    (normalizer I b c x h00 y).im =
      -RiemannianHarmonicConformalChart.coefficient I b c x 1 0 * b.repr y 0 +
        RiemannianHarmonicConformalChart.coefficient I b c x 0 0 * b.repr y 1 := by
  have hpair (v : Fin 2 → ℝ) : (Basis.finTwoProd ℝ).equivFunL.symm v = (v 0,v 1) := by
    apply (Basis.finTwoProd ℝ).equivFunL.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change v = (Basis.finTwoProd ℝ).equivFun (v 0,v 1)
    ext i
    fin_cases i <;> rfl
  simp [normalizer, hpair, ConjugateMetricMatrix.boundaryNormalizerLinearEquiv,
    Matrix.toLin'_apply, ConjugateMetricMatrix.boundaryNormalizer,
    ConjugateMetricMatrix.conjugateRows]
  constructor <;> rfl


/-- Every original metric and selected point supply a genuine normalized
coefficient and unique L2 solution with ANY chosen contraction q in (0,1).
This does not assert small derivative norms or noncriticality. -/
theorem exists_small_solution {x : E} (hx : x ∈ ClosableManifold.chartU I c)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0)
      (m : ℂ → ℂ),
      ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      tsupport m ⊆ normalizer I b c x h00 '' ClosableManifold.chartU I c ∧
      m =ᶠ[𝓝 (normalizer I b c x h00 x)]
        (fun z ↦ DetOneBeltrami.mu
          (FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c)
            x ((normalizer I b c x h00).symm z))) ∧
      (∀ z, ‖m z‖ ≤ q) ∧ ∃ hm2 : MemLp m 2 (volume : Measure ℂ),
      ∃ h : PlaneL2,
        ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h z))) ∧
        ‖h‖ ≤ ‖hm2.toLp m‖ / (1-q) ∧
        (∀ᵐ z ∂(volume : Measure ℂ), z ∉ tsupport m → h z = 0) ∧
        Integrable (h : ℂ → ℂ) (volume : Measure ℂ) ∧
        ∀ h' : PlaneL2,
          ((h' : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z * (1 + beurling h' z))) → h'=h := by
  let A := RiemannianHarmonicConformalChart.coefficient I b c
  have hp : (A x).PosDef := RiemannianChartFlux.flux_posDef I b c _ (by
    simpa only [extChartAt_source] using
      (extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx))
  have h00 : A x 0 0 ≠ 0 := hp.diag_pos.ne'
  obtain ⟨ν,hν,hνc,hνU,he,hbound⟩ := FrozenSmallBeltrami.exists_small_extension
    (ClosableManifold.isOpen_chartU I c) hx
    (RiemannianHarmonicConformalChart.coefficient_smooth I b c)
    (RiemannianChartFlux.fluxCoeff_symm I b c _ 1 0)
    (RiemannianChartFlux.det_fluxMatrix I b c _ (by
      simpa only [extChartAt_source] using
        (extChartAt I c).map_target (ClosableManifold.chartU_subset_target I c hx)))
    hp.diag_pos hq0
  let L := normalizer I b c x h00
  let m : ℂ → ℂ := ν ∘ L.symm
  have hm : ContDiff ℝ ∞ m := hν.comp L.symm.contDiff
  have hmc : HasCompactSupport m := hνc.comp_isClosedEmbedding L.symm.toHomeomorph.isClosedEmbedding
  have hmU : tsupport m ⊆ L '' ClosableManifold.chartU I c := by
    intro z hz
    exact ⟨L.symm z,hνU (tsupport_comp_subset_preimage ν L.symm.continuous hz),
      L.apply_symm_apply z⟩
  have heq : m =ᶠ[𝓝 (L x)] (fun z ↦ DetOneBeltrami.mu
      (FrozenSmallBeltrami.normalized A x (L.symm z))) :=
    he.comp_tendsto (by
      simpa only [L.symm_apply_apply] using
        (L.symm.continuous.continuousAt (x := L x)).tendsto)
  have hmTop : MemLp m ⊤ (volume : Measure ℂ) :=
    hm.continuous.memLp_top_of_hasCompactSupport hmc volume
  have hm2 : MemLp m 2 (volume : Measure ℂ) := hm.continuous.memLp_of_hasCompactSupport hmc
  obtain ⟨h,he,hestimate,hunique⟩ := existsUnique_normalized_solution m hmTop hm2
    hq0.le hq1 (fun z ↦ hbound (L.symm z))
  have hL1 := normalized_solution_integrable m hmc h he
  exact ⟨h00,m,hm,hmc,hmU,heq,(fun z ↦ hbound (L.symm z)),hm2,h,he,hestimate,
    hL1.1,hL1.2,hunique⟩
end SteklovLean.RiemannianSmallBeltramiSolution
/-- info: 'SteklovLean.RiemannianSmallBeltramiSolution.normalizer_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmallBeltramiSolution.normalizer_coordinates
/-- info: 'SteklovLean.RiemannianSmallBeltramiSolution.exists_small_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmallBeltramiSolution.exists_small_solution
