module

public import SteklovLean.FullChartPoissonCarrierCauchy
public import SteklovLean.FullChartGlobalSmoothTrace
public import SteklovLean.FullChartBoundaryLineLocalization

@[expose] public section

/-!
# Physical value trace of the finite geometric Poisson carriers

The finite carrier sums used in the Poisson lifting argument are genuine smooth scalars.  This
file identifies their already constructed global value trace with their literal boundary
restriction.  It is the bridge needed before passing the Fourier truncation limit through the
bounded global trace operator.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonFiniteTrace

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartAffineWeakJet HalfSpaceW22Extension
open FullChartBoundaryPartition FullChartH32PoissonApproximation
open FullChartH32PoissonPlateauPush FullChartPoissonCarrierCauchy
open FullChartPoissonCarrierCoordinateJet
open FullChartGlobalBoundaryMeasure FullChartGlobalL2Traces
open FullChartGlobalSmoothTrace FiniteCircleSobolevSynthesis
open FullChartCompactBoundaryCompatibility
open BoundaryCircle BoundaryRealL2
open ProductCollarH32PoissonApproximation
open FullChartBoundaryLineLocalization BoundaryLinePeriodization
open FullChartBoundaryParameter

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The canonical real `L²` synthesis of the truncated datum is represented by the literal
finite Poisson boundary function. -/
theorem circleSynthesis_poissonTrunc_ae_localFinitePoissonBoundaryField
    {a : ℝ} (ha : 0 < a) (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N) :
        AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      localFinitePoissonBoundaryField ha g N i := by
  have he := (localFinitePoissonBoundaryLp_eq_complexify_synthesis ha g N i).symm
  have hc :
      (complexify (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (poissonTrunc (g i) N)) : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
      fun θ ↦ ((circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (poissonTrunc (g i) N) : AddCircle (2 * Real.pi) → ℝ) θ : ℂ) := by
    simpa [complexify] using ContinuousLinearMap.coeFn_compLpL
      (@RCLike.ofRealCLM ℂ _)
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N))
  have hp :
      (localFinitePoissonBoundaryLp ha g N i : AddCircle (2 * Real.pi) → ℂ) =ᵐ[CircleMeasure]
        fun θ ↦ (localFinitePoissonBoundaryField ha g N i θ : ℂ) := by
    unfold localFinitePoissonBoundaryLp
    rw [ContinuousMap.coe_toLp]
    exact ContinuousMap.coeFn_toAEEqFun _ _
  rw [he] at hc
  filter_upwards [hc, hp] with θ hcθ hpθ
  exact Complex.ofReal_injective (hcθ.symm.trans hpθ)

/-- The physical plateau read in the chart line and then on the common circle. -/
def plateauCircleFunction (scale : ℝ) (i : Fin r) : AddCircle (2 * Real.pi) → ℝ :=
  fun θ ↦ lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
    (parameter scale θ)

/-- The circle plateau is an actual `L∞` multiplier, with its bound inherited from the physical
cutoff `0 ≤ Rᵢ ≤ 1`. -/
theorem plateauCircleFunction_memLp_top (scale : ℝ) (i : Fin r) :
    MemLp (plateauCircleFunction e C P Q R scale i) ⊤ CircleMeasure := by
  have hsource : tsupport (R.cutoff i) ⊆
      (chartAt (EuclideanHalfSpace 2) (C.centres (P i).chartIndex)).source :=
    fun p hp ↦ by
      simpa only [extChartAt_source] using
        (P i).core_subset_source ((P i).region_subset_core (R.support_region i hp))
  have hsmooth := contDiff_lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
    (R.cutoff i) (P i).modelPoint_mem_frontier (R.compact_support i) hsource
      (R.cutoff i).contMDiff
  apply MemLp.of_bound
    (hsmooth.continuous.measurable.comp (parameter_measurable scale)).aestronglyMeasurable 1
  filter_upwards [] with θ
  rw [Real.norm_eq_abs]
  change |lineWeight e (P i).modelPoint (C.centres (P i).chartIndex)
    (R.cutoff i) (parameter scale θ)| ≤ 1
  have hb := lineWeight_bounds e (P i).modelPoint (C.centres (P i).chartIndex)
    (R.cutoff i) (R.bounds i) (parameter scale θ)
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- Multiplication by the fixed physical plateau as a bounded operator on real circle `L²`. -/
def plateauCircleMultiplier (scale : ℝ) (i : Fin r) : CircleL2 →L[ℝ] CircleL2 :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL CircleMeasure ⊤ 2 2
    ((plateauCircleFunction_memLp_top e C P Q R scale i).toLp
      (plateauCircleFunction e C P Q R scale i))

/-- The multiplier has the expected pointwise representative. -/
theorem plateauCircleMultiplier_coe_ae (scale : ℝ) (i : Fin r) (v : CircleL2) :
    (plateauCircleMultiplier e C P Q R scale i v : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[CircleMeasure] fun θ ↦ plateauCircleFunction e C P Q R scale i θ * v θ := by
  let hψ := plateauCircleFunction_memLp_top e C P Q R scale i
  have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (hψ.toLp (plateauCircleFunction e C P Q R scale i)) v (r := 2)
  filter_upwards [he, hψ.coeFn_toLp] with θ heθ hψθ
  exact heθ.trans (by rw [hψθ]; rfl)

/-- In the true line coordinate, the plateau leaves the original partition weight unchanged. -/
theorem lineWeight_plateau_mul_weight (i : Fin r) (t : ℝ) :
    lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i) t *
        FullChartBoundaryLocalizationSystem.weight e C P Q i t =
      FullChartBoundaryLocalizationSystem.weight e C P Q i t := by
  unfold FullChartBoundaryLocalizationSystem.weight
  by_cases ht : t ∈ parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex)
  · rw [lineWeight_apply e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i) ht,
      lineWeight_apply e (P i).modelPoint (C.centres (P i).chartIndex) (Q.weights i) ht]
    exact R.mul_weight i _
  · simp only [lineWeight, indicator_of_notMem ht, zero_mul]

/-- On localized physical `H³/²` data, insertion of the plateau is exactly the identity in circle
`L²`; this is the partition-of-unity compatibility needed by the Poisson lift. -/
theorem plateauCircleMultiplier_localData
    (hboundary : IsCompact ((I e).boundary M)) {scale : ℝ}
    (A : FullChartPhysicalSobolevSpace.Localization e C F hboundary P Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) (i : Fin r) :
    plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)) =
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) := by
  apply Lp.ext
  let q : M → ℝ := A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  have hread := A.local_reading (by norm_num : (0 : ℝ) ≤ 3 / 2) v q .rfl i
  filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i
    (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)), hread] with θ hmul hreadθ
  rw [hmul, hreadθ]
  change
    lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i)
          (parameter scale θ) *
        (FullChartBoundaryLocalizationSystem.weight e C P Q i (parameter scale θ) *
          q (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
            (parameter scale θ))) = _
  rw [← mul_assoc, lineWeight_plateau_mul_weight e C P Q R i]

/-- Fourier truncation still converges after the fixed physical plateau is inserted. -/
theorem tendsto_plateauCircleMultiplier_poissonTrunc
    (scale : ℝ) (g : Data r (3 / 2)) (i : Fin r) :
    Tendsto (fun N ↦ plateauCircleMultiplier e C P Q R scale i
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N))) atTop
      (𝓝 (plateauCircleMultiplier e C P Q R scale i
        (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (g i)))) := by
  exact (plateauCircleMultiplier e C P Q R scale i).continuous.continuousAt.tendsto.comp
    ((circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)).continuous.continuousAt.tendsto.comp
      (tendsto_poissonTrunc (g i)))

/-- A line representative of the plateau-modified finite Poisson boundary value. -/
def finitePoissonBoundaryLine {a : ℝ} (ha : 0 < a) (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ)
    (i : Fin r) : ℝ → ℝ :=
  fun t ↦ lineWeight e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i) t *
    localFinitePoissonBoundaryField ha g N i
      (BoundaryInverseParameter.angleParameter scale t)

/-- The plateau multiplier of the truncated synthesis is the periodization of the explicit line
representative used to return the field to the physical boundary. -/
theorem plateauCircleMultiplier_poissonTrunc_coe_ae
    {a : ℝ} (ha : 0 < a) {scale : ℝ} (hscale : 0 < scale)
    (g : Data r (3 / 2)) (N : ℕ) (i : Fin r) :
    (plateauCircleMultiplier e C P Q R scale i
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (poissonTrunc (g i) N)) : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
      finitePoissonBoundaryLine e C P Q R ha scale g N i ∘ parameter scale := by
  filter_upwards [plateauCircleMultiplier_coe_ae e C P Q R scale i
      (circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2) (poissonTrunc (g i) N)),
    circleSynthesis_poissonTrunc_ae_localFinitePoissonBoundaryField ha g N i]
      with θ hmul htrunc
  rw [hmul, htrunc]
  unfold plateauCircleFunction finitePoissonBoundaryLine
  simp only [Function.comp_apply, BoundaryInverseParameter.angleParameter_parameter hscale]


/-- The literal scalar represented by a finite carrier sum. -/
def finitePoissonScalar (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) : M → ℝ :=
  ∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i

set_option maxHeartbeats 10000000 in
/-- The compatible finite carrier sum has exactly the displayed literal scalar representative. -/
theorem raw_poissonCarrierSum_fn
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
      (poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N).1).fn =
        finitePoissonScalar e C P Q R a ha scale g N := by
  intro metric instMetric instContinuous
  have hsum_fn (s : Finset (Fin r)) (p : M) :
      (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
        ((∑ i ∈ s, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos
          P Q R (ha i) scale g N i).1)).fn p =
        ∑ i ∈ s, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        change
          (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
              (weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos P Q R
                (ha i) scale g N i).1).fn p +
            (InvariantWeakW22T.raw (I e) μ (halfSpaceBasis e)
              ((∑ x ∈ s, weakSurfacePlateauPoisson e μ C F rho δ hE hrho hpos
                P Q R (ha x) scale g N x).1)).fn p =
          surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i p +
            ∑ x ∈ s, surfacePlateauLocalPoisson e C P Q R (ha x) scale g N x p
        rw [ih]
        rfl
  funext p
  simpa only [poissonCarrierSum, finitePoissonScalar, Finset.sum_apply] using
    hsum_fn Finset.univ p

/-- Every literal finite Poisson sum is a globally `C²` scalar. -/
theorem finitePoissonScalar_contMDiff
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    ContMDiff (I e) 𝓘(ℝ, ℝ) 2 (finitePoissonScalar e C P Q R a ha scale g N) := by
  unfold finitePoissonScalar
  have h := ContMDiff.sum (t := Finset.univ)
    (fun i _ ↦ surfacePlateauLocalPoisson_contMDiff e C P Q R (ha i) scale g N i)
  have heq : (∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i) =
      fun x ↦ ∑ i, surfacePlateauLocalPoisson e C P Q R (ha i) scale g N i x := by
    funext x
    exact Finset.sum_apply x Finset.univ _
  rw [heq]
  exact h

set_option maxHeartbeats 10000000 in
/-- Any global value trace with the canonical patch readings returns the literal boundary values
of a finite Poisson carrier sum. -/
theorem globalValueTrace_poissonCarrierSum_ae
    (hboundary : IsCompact ((I e).boundary M))
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ℝ) (g : Data r (3 / 2)) (N : ℕ) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ (V Ntr : Domain e μ C F rho δ hE →L[ℝ] BoundaryL2 e C F hboundary),
      Reads e μ C F rho δ hE hrho hpos hboundary V Ntr →
      (V (poissonCarrierSum e μ C F rho δ hE hrho hpos
        P Q R a ha scale g N) : M → ℝ) =ᵐ[boundaryMeasure e C F hboundary]
          finitePoissonScalar e C P Q R a ha scale g N := by
  intro metric instMetric instContinuous V Ntr hreads
  let u := poissonCarrierSum e μ C F rho δ hE hrho hpos P Q R a ha scale g N
  have hx :
      ((show Lp ℝ 2 (MS.mu0 (I e) μ (halfSpaceBasis e) rho δ) from
        CompatibleWeakLaplacian.completedValueToW02 (I e) μ (halfSpaceBasis e)
          C F rho δ hE (u : Domain e μ C F rho δ hE)) : M → ℝ)
        =ᵐ[MS.mu0 (I e) μ (halfSpaceBasis e) rho δ]
          finitePoissonScalar e C P Q R a ha scale g N :=
    (CompatibleWeakLaplacian.completedValueToW02_coe_ae
      (I e) μ (halfSpaceBasis e) C F rho δ hE u).trans
        (.of_eq (raw_poissonCarrierSum_fn e μ C F rho δ hE hrho hpos
          P Q R a ha scale g N))
  exact value_ae_of_C2 e μ C F rho δ hE hrho hpos hboundary
    (u : Domain e μ C F rho δ hE) (finitePoissonScalar e C P Q R a ha scale g N)
      hx (finitePoissonScalar_contMDiff e C P Q R a ha scale g N) V Ntr hreads

end SteklovLean.FullChartPoissonFiniteTrace

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.circleSynthesis_poissonTrunc_ae_localFinitePoissonBoundaryField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.circleSynthesis_poissonTrunc_ae_localFinitePoissonBoundaryField

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleFunction

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleFunction_memLp_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleFunction_memLp_top

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_coe_ae

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.lineWeight_plateau_mul_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.lineWeight_plateau_mul_weight

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_localData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_localData

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.tendsto_plateauCircleMultiplier_poissonTrunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.tendsto_plateauCircleMultiplier_poissonTrunc

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.finitePoissonBoundaryLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.finitePoissonBoundaryLine

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_poissonTrunc_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.plateauCircleMultiplier_poissonTrunc_coe_ae

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.finitePoissonScalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.finitePoissonScalar

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.raw_poissonCarrierSum_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.raw_poissonCarrierSum_fn

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.finitePoissonScalar_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.finitePoissonScalar_contMDiff

/-- info: 'SteklovLean.FullChartPoissonFiniteTrace.globalValueTrace_poissonCarrierSum_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonFiniteTrace.globalValueTrace_poissonCarrierSum_ae

end AxiomCheck
