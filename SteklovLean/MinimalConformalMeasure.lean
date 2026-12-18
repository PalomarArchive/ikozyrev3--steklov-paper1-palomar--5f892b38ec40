module

public import SteklovLean.BasisPairJacobian
public import SteklovLean.LocalHaarJacobian
public import SteklovLean.MinimalConformalChart

@[expose] public section

/-! # Actual measure transport for the constructed minimal conformal chart

The original minimal immersion constructs the map. Its true derivative matrix
provides the density, and the arbitrary original basis and Haar normalization
are retained. This supplies change of variables, integrability and a.e. transport;
transport of weak derivatives and the weak PDE remains a subsequent step.
-/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.MinimalConformalMeasure
open ImmersionCoordinates ImmersionPullbackMetric ClosableManifold
open MinimalCoordinateChartFlux MinimalConjugateMetric AffineHaarWeakTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M] in
/-- The Haar comparison Jacobian equals the original geometric derivative
matrix whenever its columns read the true derivative of the map. -/
theorem jacobian_eq_derivativeMatrix (a : Fin 3) (v : E → ℝ)
    (e : OpenPartialHomeomorph E (ℝ × ℝ)) (x : E)
    (hcols : ∀ j : Fin 2, fderiv ℝ e x (b j) =
      (derivativeMatrix F b c a v x 0 j, derivativeMatrix F b c a v x 1 j)) :
    LocalHaarJacobian.jacobian (BasisPairJacobian.toPair b) e x =
      (derivativeMatrix F b c a v x).det := by
  rw [LocalHaarJacobian.jacobian, BasisPairJacobian.det_comp_symm,
    hcols 0, hcols 1, Matrix.det_fin_two]

/-- Original C2 minimal geometry constructs the conformal change and all
measure laws with its actual positive Jacobian. No ready-made coordinate map,
unit Haar normalization, scalar regularity or asymptotics are assumed. -/
theorem exists_local_measure_change (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ x, e x = (chartRep I c (F.immersionCoordinate a) x, v x)) ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ x ∈ e.source,
        (e x).1 = F.immersionCoordinate a ((extChartAt I c).symm x) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (derivativeMatrix F b c a v x 0 j, derivativeMatrix F b c a v x 1 j)) ∧
        0 < (derivativeMatrix F b c a v x).det ∧
        (derivativeMatrix F b c a v x).det⁻¹ •
          (derivativeMatrix F b c a v x * fluxMatrix F b c ((extChartAt I c).symm x) *
            (derivativeMatrix F b c a v x).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Measure.map e ((μ.restrict e.source).withDensity
        (fun x ↦ ENNReal.ofReal (derivativeMatrix F b c a v x).det)) =
          haarFactor μ volume (BasisPairJacobian.toPair b) • volume.restrict e.target ∧
      (∀ g : (ℝ × ℝ) → ℝ,
        (haarFactor μ volume (BasisPairJacobian.toPair b)).toReal *
          (∫ y in e.target, g y) =
            ∫ x in e.source, (derivativeMatrix F b c a v x).det * g (e x) ∂μ) ∧
      (∀ g : (ℝ × ℝ) → ℝ, IntegrableOn g e.target volume ↔
        IntegrableOn (fun x ↦ (derivativeMatrix F b c a v x).det * g (e x)) e.source μ) ∧
      (∀ P : (ℝ × ℝ) → Prop, (∀ᵐ y ∂volume.restrict e.target, P y) ↔
        ∀ᵐ x ∂μ.restrict e.source, P (e x)) ∧
      (∀ P : E → Prop, (∀ᵐ x ∂μ.restrict e.source, P x) ↔
        ∀ᵐ y ∂volume.restrict e.target, P (e.symm y)) := by
  obtain ⟨a, v, e, hze, hsub, hread, hce, hci, hp⟩ :=
    MinimalConformalChart.exists_local_conformal_change F b c hE hminimal hz
  let L := BasisPairJacobian.toPair b
  have he : DifferentiableOn ℝ e e.source := hce.differentiableOn (by norm_num)
  have hj (x : E) (hx : x ∈ e.source) : LocalHaarJacobian.jacobian L e x =
      (derivativeMatrix F b c a v x).det :=
    jacobian_eq_derivativeMatrix F b c a v e x (hp x hx).2.2.1
  have hpos (x : E) (hx : x ∈ e.source) : 0 < LocalHaarJacobian.jacobian L e x := by
    rw [hj x hx]
    exact (hp x hx).2.2.2.1
  have habs (x : E) (hx : x ∈ e.source) : |LocalHaarJacobian.jacobian L e x| =
      (derivativeMatrix F b c a v x).det := by
    rw [abs_of_pos (hpos x hx), hj x hx]
  have hne (x : E) (hx : x ∈ e.source) : LocalHaarJacobian.jacobian L e x ≠ 0 :=
    (hpos x hx).ne'
  refine ⟨a, v, e, hze, hsub, hread, hce, hci, hp, ?_, ?_, ?_,
    LocalHaarJacobian.ae_target_iff μ volume L e he hne,
    LocalHaarJacobian.ae_source_iff μ volume L e he hne⟩
  · have hd : (μ.restrict e.source).withDensity
        (fun x ↦ ENNReal.ofReal |LocalHaarJacobian.jacobian L e x|) =
        (μ.restrict e.source).withDensity
          (fun x ↦ ENNReal.ofReal (derivativeMatrix F b c a v x).det) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
      rw [habs x hx]
    rw [← hd]
    exact LocalHaarJacobian.map_jacobian μ volume L e he
  · intro g
    exact (LocalHaarJacobian.integral_target μ volume L e he g).trans
      (setIntegral_congr_fun e.open_source.measurableSet (fun x hx ↦ by
        rw [habs x hx, smul_eq_mul]))
  · intro g
    refine (LocalHaarJacobian.integrableOn_target_iff μ volume L e he g).trans ?_
    apply integrable_congr
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    rw [habs x hx, smul_eq_mul]

end SteklovLean.MinimalConformalMeasure

/-- info: 'SteklovLean.MinimalConformalMeasure.jacobian_eq_derivativeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMeasure.jacobian_eq_derivativeMatrix

/-- info: 'SteklovLean.MinimalConformalMeasure.exists_local_measure_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.MinimalConformalMeasure.exists_local_measure_change
