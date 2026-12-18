module

public import SteklovLean.WeakCorrectedHessianTransition
public import SteklovLean.RiemannianChartHessian

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.RiemannianWeakCorrectedHessianTransition
open WeakDeriv ClosableManifold CovariantHessianTransition
open WeakCorrectedHessianTransition WeakCotangentTransition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Pointwise intrinsic Levi--Civita specialization on an honest interior overlap. -/
theorem corrected_basisBilinear_riemannian_transform
    (b : Module.Basis (Fin 2) ℝ E)
    (x x' : M) {z : E}
    (hz : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source)
    (hzint : z ∈ interior (range I))
    (g g' : Fin 2 → ℝ) (h h' : Fin 2 → Fin 2 → ℝ)
    (h1 : ∀ i, g' i = basisCovector b g (extCoordChangeFirst (I := I) x' x z (b i)))
    (h2 : ∀ i j, h' i j = rawSecondChain
      (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
      (basisCovector b g) (basisBilinear b h) (b i) (b j)) :
    correctedChartHessian (basisCovector b g') (basisBilinear b h')
        (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x ((extChartAt I x).symm z)) =
      pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
        (correctedChartHessian (basisCovector b g) (basisBilinear b h)
          (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x' ((extChartAt I x).symm z))) := by
  exact corrected_basisBilinear_transform b _ _ _ _ g g' h h' h1 h2
    (by
      exact InducedLeviChristoffelTransition.chartChristoffel_transform
        (RiemannianLeviCivita.connection (M := M) I) x' x hz hzint)

/-- Weak uniqueness supplies both raw chain equalities; the intrinsic Christoffel law then upgrades
them to equality of corrected bilinear forms almost everywhere on the compact interior piece.
The `Hchain` witnesses are genuine weak derivative witnesses for the displayed raw chain
representatives, not an assumed corrected-Hessian equality. -/
theorem corrected_basisBilinear_riemannian_eq_ae_of_weak_unique
    (mu : Measure E) [IsFiniteMeasureOnCompacts mu]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x q)
      (g' i) (h' i j) (b i) (b j) K)
    (Hchain : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2
      (mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target)
      (chartRep I x q)
      (fun z ↦ basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)))
      (fun z ↦ rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j)) (b i) (b j) K) :
    ∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        correctedChartHessian
            (basisCovector b (fun i ↦ g' i z))
            (basisBilinear b (fun i j ↦ h' i j z))
            (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x ((extChartAt I x).symm z)) =
          pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
            (correctedChartHessian
              (basisCovector b (fun i ↦ g i
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (basisBilinear b (fun i j ↦ h i j
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x' ((extChartAt I x).symm z))) := by
  have hu : ∀ i j,
      (∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
        z ∈ interior K → g' i z =
          basisCovector b (fun k ↦ g k
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
            (extCoordChangeFirst (I := I) x' x z (b i))) ∧
      (∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
        z ∈ interior K → h' i j z = rawSecondChain
          (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
          (basisCovector b (fun k ↦ g k
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
          (basisBilinear b (fun k l ↦ h k l
            (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
          (b i) (b j)) := by
    intro i j
    exact (Htarget i j).unique_on_interior_restrict_measure (Hchain i j)
      (measurableSet_ext_coord_change_target (I := I) x x') hKoverlap
  have hfirst : ∀ᵐ z ∂(mu.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target), ∀ i,
      z ∈ interior K → g' i z = basisCovector b (fun k ↦ g k
        (((extChartAt I x').symm.trans (extChartAt I x)).symm z))
        (extCoordChangeFirst (I := I) x' x z (b i)) := by
    exact ae_all_iff.2 (fun i ↦ (hu i 0).1)
  have hsecond : ∀ᵐ z ∂(mu.restrict
      ((extChartAt I x').symm.trans (extChartAt I x)).target), ∀ i j,
      z ∈ interior K → h' i j z = rawSecondChain
        (extCoordChangeFirst (I := I) x' x z) (extCoordChangeSecond (I := I) x' x z)
        (basisCovector b (fun k ↦ g k
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun k l ↦ h k l
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (b i) (b j) := by
    exact ae_all_iff.2 (fun i ↦ ae_all_iff.2 (fun j ↦ (hu i j).2))
  filter_upwards [hfirst, hsecond] with z hz1 hz2 hzK
  have hzTarget := hKoverlap (interior_subset hzK)
  have hzSource : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    change z ∈ ((extChartAt I x').symm.trans (extChartAt I x)).symm.source
    simpa only [PartialEquiv.symm_source] using hzTarget
  have hz : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzSource
      (hKint (interior_subset hzK))
  exact corrected_basisBilinear_riemannian_transform b x x' hz
    (hKint (interior_subset hzK)) _ _ _ _ (fun i ↦ hz1 i hzK) (fun i j ↦ hz2 i j hzK)

/-- End-to-end weak second-order overlap law.  Genuine source weak `H²` data construct the raw
second-chain witnesses; weak uniqueness compares them with independently selected target
representatives, and the intrinsic Levi--Civita Christoffel law cancels the inhomogeneous
coordinate term.  No chain witness or Christoffel transformation is assumed by the caller. -/
theorem corrected_basisBilinear_riemannian_eq_ae_of_source
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hweak : ∀ i j, HasWeakSecondLineDerivAt mu (chartRep I x' q)
      (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x q)
      (g' i) (h' i j) (b i) (b j) K) :
    ∀ᵐ z ∂(mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target),
      z ∈ interior K →
        correctedChartHessian
            (basisCovector b (fun i ↦ g' i z))
            (basisBilinear b (fun i j ↦ h' i j z))
            (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x ((extChartAt I x).symm z)) =
          pullbackBilinear (extCoordChangeFirst (I := I) x' x z)
            (correctedChartHessian
              (basisCovector b (fun i ↦ g i
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (basisBilinear b (fun i j ↦ h i j
                (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
              (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x' ((extChartAt I x).symm z))) := by
  have Hchain := rawSecondChain_second_family_of_source
    (I := I) mu b x x' q hweak hf hg hh hK hKoverlap hKint
  exact corrected_basisBilinear_riemannian_eq_ae_of_weak_unique
    mu b x x' q g g' h h' hKoverlap hKint Htarget Hchain



/-- Intrinsic tensor obtained by wrapping the Christoffel-corrected weak chart
readings for the installed Riemannian metric. -/
def localCorrectedHessianFromChart (b : Module.Basis (Fin 2) ℝ E)
    (centre : M) (first : Fin 2 → E → ℝ)
    (second : Fin 2 → Fin 2 → E → ℝ) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  GenuineWeakW22.chartCovariant2 I centre p
    (correctedChartHessian
      (WeakCotangentTransition.basisCovector b (fun i ↦ first i (extChartAt I centre p)))
      (basisBilinear b
        (fun i j ↦ second i j (extChartAt I centre p)))
      (InducedLeviChristoffelTransition.chartChristoffel
        (RiemannianLeviCivita.connection (M := M) I) centre p))

/-- A bilinear coordinate transition gives equality of the corresponding
intrinsic tangent-fibre tensors. -/
theorem chartCovariant2_eq_of_coordChange (x x' : M) {y : E}
    (hy : y ∈ interior ((extChartAt I x').symm.trans (extChartAt I x)).source)
    (B B' : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : B' = pullbackBilinear (extCoordChangeFirst (I := I) x x' y) B) :
    GenuineWeakW22.chartCovariant2 I x' ((extChartAt I x').symm y) B' =
      GenuineWeakW22.chartCovariant2 I x ((extChartAt I x').symm y) B := by
  let p := (extChartAt I x').symm y
  have hyS := interior_subset hy
  have hpx : p ∈ (extChartAt I x).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    exact hyS.2
  have hpx' : p ∈ (extChartAt I x').source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hyS
    exact (extChartAt I x').map_target hyS.1
  have hA : extCoordChangeFirst (I := I) x x' y = tangentCoordChange I x' x p :=
    InducedLeviChristoffelTransition.extCoordChangeFirst_eq_tangentCoordChange x x' hy
  have hcomp (V : TangentSpace I p) :
      extCoordChangeFirst (I := I) x x' y
          (((tangentCoordChange I p x' p).comp
            (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) V) =
        (((tangentCoordChange I p x p).comp
          (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) V) := by
    rw [hA]
    exact tangentCoordChange_comp (I := I) (w := p) (x := x') (y := x) (z := p)
      (v := (ImmersionPullbackMetric.tangentModelEquiv (I := I) p) V)
      ⟨⟨mem_extChartAt_source p, hpx'⟩, hpx⟩
  apply ContinuousLinearMap.ext
  intro V
  apply ContinuousLinearMap.ext
  intro W
  change B'
      (((tangentCoordChange I p x' p).comp
        (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) V)
      (((tangentCoordChange I p x' p).comp
        (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) W) =
    B (((tangentCoordChange I p x p).comp
        (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) V)
      (((tangentCoordChange I p x p).comp
        (ImmersionPullbackMetric.tangentModelEquiv (I := I) p).toContinuousLinearMap) W)
  rw [hB, pullbackBilinear_apply, hcomp V, hcomp W]

/-- The coordinate a.e. transition theorem, wrapped as equality of intrinsic
Riemannian Hessian tensors. -/
theorem localCorrectedHessianFromChart_eq_ae_of_source
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (b : Module.Basis (Fin 2) ℝ E) (x x' : M) (q : M → ℝ)
    (g g' : Fin 2 → E → ℝ) (h h' : Fin 2 → Fin 2 → E → ℝ)
    {K : Set E} (hK : IsCompact K)
    (hKoverlap : K ⊆ ((extChartAt I x').symm.trans (extChartAt I x)).target)
    (hKint : K ⊆ interior (range I))
    (hweak : ∀ i j, HasWeakSecondLineDerivAt mu (chartRep I x' q)
      (g i) (h i j) (b i) (b j))
    (hf : MemLp (chartRep I x' q) 2 mu)
    (hg : ∀ i, MemLp (g i) 2 mu) (hh : ∀ i j, MemLp (h i j) 2 mu)
    (Htarget : ∀ i j, HasWeakSecondLineDerivAtOnLocallyL2 mu (chartRep I x q)
      (g' i) (h' i j) (b i) (b j) K) :
    ∀ᵐ z ∂mu.restrict ((extChartAt I x').symm.trans (extChartAt I x)).target,
      z ∈ interior K →
        localCorrectedHessianFromChart (I := I) b x g' h' ((extChartAt I x).symm z) =
          localCorrectedHessianFromChart (I := I) b x' g h ((extChartAt I x).symm z) := by
  have hcoord := corrected_basisBilinear_riemannian_eq_ae_of_source
    mu b x x' q g g' h h' hK hKoverlap hKint hweak hf hg hh Htarget
  filter_upwards [hcoord,
    ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) x x')] with z hzEq hzT
  intro hzK
  have hzint : z ∈ interior (range I) := hKint (interior_subset hzK)
  have hzInv : z ∈ ((extChartAt I x).symm.trans (extChartAt I x')).source := by
    simpa only [ext_coord_change_source_eq_target (I := I) x' x] using hzT
  have hzInvInt : z ∈ interior ((extChartAt I x).symm.trans (extChartAt I x')).source :=
    mem_interior_ext_coord_change_source_of_mem_interior_range x' x hzInv hzint
  have hwrap := chartCovariant2_eq_of_coordChange (I := I) x' x hzInvInt
      (correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g i
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (basisBilinear b (fun i j ↦ h i j
          (((extChartAt I x').symm.trans (extChartAt I x)).symm z)))
        (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x'
          ((extChartAt I x).symm z)))
      (correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g' i z))
        (basisBilinear b (fun i j ↦ h' i j z))
        (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) x
          ((extChartAt I x).symm z))) (hzEq hzK)
  have hzx : z ∈ (extChartAt I x).target := ext_coord_change_target_subset x x' hzT
  have hrev :
      ((extChartAt I x').symm.trans (extChartAt I x)).symm z =
        extChartAt I x' ((extChartAt I x).symm z) := rfl
  rw [hrev] at hwrap
  simpa only [localCorrectedHessianFromChart,
    (extChartAt I x).right_inv hzx] using hwrap

end SteklovLean.RiemannianWeakCorrectedHessianTransition

/-- info: 'SteklovLean.RiemannianWeakCorrectedHessianTransition.corrected_basisBilinear_riemannian_eq_ae_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakCorrectedHessianTransition.corrected_basisBilinear_riemannian_eq_ae_of_source
