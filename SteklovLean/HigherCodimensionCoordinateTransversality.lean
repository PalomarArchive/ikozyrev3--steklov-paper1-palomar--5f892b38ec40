module

public import SteklovLean.HigherCodimensionCoordinateIsotropy
public import SteklovLean.ConformalZeroPrincipalBounded
public import SteklovLean.ConformalSmoothBoundaryL2
public import SteklovLean.ConformalCauchyUniqueness
public import SteklovLean.BoundaryEnergyMatchingData

@[expose] public section

/-!
# Transversality of higher-codimension coordinate data

This is the literal conformal-paper version of the energy argument already
formalized in the weighted track.  The boundary value and conormal maps take
values in the genuine physical `L²` space.  Zero asymptotic principal part
gives a bounded harmonic difference, so compactified Green positivity applies.
The abstract matching-data lemma then forces a coordinate boundary value to
vanish; proved Cauchy uniqueness forces the coordinate function itself to
vanish.  Consequently `V ∩ q(K) = {0}` for every ambient dimension.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionCoordinateTransversality

open BoundaryEnergyMatchingData
open ConformalArticleAsymptoticExtraction
open ConformalBoundedAsymptoticSurjectivity
open ConformalBoundaryMeasure
open ConformalCauchyUniqueness
open ConformalGlobalAdmissibleSpace
open ConformalHarmonicBoundaryPairing
open ConformalHarmonicSelection
open ConformalPhysicalInteractionMap
open ConformalSmoothBoundaryData
open ConformalSmoothBoundaryL2
open ConformalSmoothHarmonicSpace
open ConformalSmoothNormalTrace
open ConformalVariableOrderAsymptoticData
open ConformalZeroPrincipalBounded
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateBoundaryRelation
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Physical boundary values of literal admissible harmonic fields. -/
def boundaryValueMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ]
      Lp ℝ 2 (ConformalBoundaryMeasure.measure
        (metricAtOne G.metric) (boundaryCompact G)) :=
  (toL2 (metricAtOne G.metric) (boundaryCompact G)).comp
    (boundaryTrace order R p G.metric)

/-- Physical boundary conormals of literal admissible harmonic fields. -/
def boundaryNormalMap
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ]
      Lp ℝ 2 (ConformalBoundaryMeasure.measure
        (metricAtOne G.metric) (boundaryCompact G)) :=
  (toL2 (metricAtOne G.metric) (boundaryCompact G)).comp
    (normalTrace order R p G.metric)

/-- The explicit asymptotic symplectic form equals the antisymmetric physical
`L²` boundary pairing. -/
theorem omega_eq_boundary_inner
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (horder : ∀ l, 1 ≤ order l)
    (u v : HarmonicSpace order G) :
    omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) =
      inner ℝ (boundaryValueMap order G u) (boundaryNormalMap order G v) -
        inner ℝ (boundaryValueMap order G v) (boundaryNormalMap order G u) := by
  let ν := ConformalBoundaryMeasure.measure
    (metricAtOne G.metric) (boundaryCompact G)
  have huv := pairing_eq_integral (metricAtOne G.metric) (boundaryCompact G)
    (boundaryTrace order R p G.metric u) (normalTrace order R p G.metric v)
  have hvu := pairing_eq_integral (metricAtOne G.metric) (boundaryCompact G)
    (boundaryTrace order R p G.metric v) (normalTrace order R p G.metric u)
  have hmem : ∀ᵐ q ∂ν, q ∈ (𝓡∂ 2).boundary M :=
    ae_mem_boundary (metricAtOne G.metric) (boundaryCompact G)
  have huv' : inner ℝ (boundaryValueMap order G u) (boundaryNormalMap order G v) =
      ∫ q, u.1 q * normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q ∂ν := by
    change pairing (metricAtOne G.metric) (boundaryCompact G)
      (boundaryTrace order R p G.metric u)
        (normalTrace order R p G.metric v) = _
    rw [huv]
    apply integral_congr_ae
    filter_upwards [hmem] with q hq
    rw [zeroExtension_at_boundary
      (boundaryTrace order R p G.metric u).1 ⟨q, hq⟩,
      zeroExtension_at_boundary
        (normalTrace order R p G.metric v).1 ⟨q, hq⟩]
    rfl
  have hvu' : inner ℝ (boundaryValueMap order G v) (boundaryNormalMap order G u) =
      ∫ q, v.1 q * normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q ∂ν := by
    change pairing (metricAtOne G.metric) (boundaryCompact G)
      (boundaryTrace order R p G.metric v)
        (normalTrace order R p G.metric u) = _
    rw [hvu]
    apply integral_congr_ae
    filter_upwards [hmem] with q hq
    rw [zeroExtension_at_boundary
      (boundaryTrace order R p G.metric v).1 ⟨q, hq⟩,
      zeroExtension_at_boundary
        (normalTrace order R p G.metric u).1 ⟨q, hq⟩]
    rfl
  rw [huv', hvu']
  have hgreen := boundaryForm_eq_neg_omega order G horder u v
  change (∫ q, (v.1 q * normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q -
    u.1 q * normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q) ∂ν) =
      -omega J order (asymptoticDataMap order G u)
        (asymptoticDataMap order G v) at hgreen
  have hIntVU : Integrable (fun q ↦ v.1 q * normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q) ν := by
    have hvLp := memLp_zeroExtension (metricAtOne G.metric) (boundaryCompact G)
      (boundaryTrace order R p G.metric v)
    have huNLp := memLp_zeroExtension (metricAtOne G.metric) (boundaryCompact G)
      (normalTrace order R p G.metric u)
    exact (hvLp.integrable_mul huNLp).congr <| hmem.mono (fun q hq ↦ by
      change zeroExtension (boundaryTrace order R p G.metric v).1 q *
        zeroExtension (normalTrace order R p G.metric u).1 q = _
      rw [zeroExtension_at_boundary
        (boundaryTrace order R p G.metric v).1 ⟨q, hq⟩,
        zeroExtension_at_boundary
          (normalTrace order R p G.metric u).1 ⟨q, hq⟩]
      rfl)
  have hIntUV : Integrable (fun q ↦ u.1 q * normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) G.metric v.1 q) ν := by
    have huLp := memLp_zeroExtension (metricAtOne G.metric) (boundaryCompact G)
      (boundaryTrace order R p G.metric u)
    have hvNLp := memLp_zeroExtension (metricAtOne G.metric) (boundaryCompact G)
      (normalTrace order R p G.metric v)
    exact (huLp.integrable_mul hvNLp).congr <| hmem.mono (fun q hq ↦ by
      change zeroExtension (boundaryTrace order R p G.metric u).1 q *
        zeroExtension (normalTrace order R p G.metric v).1 q = _
      rw [zeroExtension_at_boundary
        (boundaryTrace order R p G.metric u).1 ⟨q, hq⟩,
        zeroExtension_at_boundary
          (normalTrace order R p G.metric v).1 ⟨q, hq⟩]
      rfl)
  rw [integral_sub hIntVU hIntUV] at hgreen
  linarith

/-- A zero full asymptotic datum has nonnegative physical boundary energy. -/
theorem boundary_inner_nonneg_of_asymptoticDataMap_eq_zero
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (u : HarmonicSpace order G) (hu : asymptoticDataMap order G u = 0) :
    0 ≤ inner ℝ (boundaryValueMap order G u) (boundaryNormalMap order G u) := by
  have hc : principalCoefficientMap order G u = 0 := by
    have := congrArg Prod.fst hu
    simpa using this
  have henergy := boundary_energy_nonneg_of_principalCoefficientMap_eq_zero
    order G hcomponent u hc
  let ν := ConformalBoundaryMeasure.measure
    (metricAtOne G.metric) (boundaryCompact G)
  have hpair := pairing_eq_integral (metricAtOne G.metric) (boundaryCompact G)
    (boundaryTrace order R p G.metric u) (normalTrace order R p G.metric u)
  have hmem : ∀ᵐ q ∂ν, q ∈ (𝓡∂ 2).boundary M :=
    ae_mem_boundary (metricAtOne G.metric) (boundaryCompact G)
  have heq : inner ℝ (boundaryValueMap order G u) (boundaryNormalMap order G u) =
      ∫ q, normalDerivativeRaw (𝓡∂ 2)
        (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q * u.1 q ∂ν := by
    change pairing (metricAtOne G.metric) (boundaryCompact G)
      (boundaryTrace order R p G.metric u)
        (normalTrace order R p G.metric u) = _
    rw [hpair]
    apply integral_congr_ae
    filter_upwards [hmem] with q hq
    rw [zeroExtension_at_boundary
      (boundaryTrace order R p G.metric u).1 ⟨q, hq⟩,
      zeroExtension_at_boundary
        (normalTrace order R p G.metric u).1 ⟨q, hq⟩]
    change u.1 q * normalDerivativeRaw (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) G.metric u.1 q = _
    ring
  rwa [heq]

/-- The asymptotic image `q(K)` of the literal zero-boundary kernel. -/
def KernelDataSpace
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ (Data J order) :=
  LinearMap.range ((asymptoticDataMap order G).comp
    (kernelToHarmonic order G))

/-- The physical boundary conormal of every admissible ambient coordinate is
the negative of its physical boundary value in the faithful `L²` carrier. -/
theorem coordinate_boundaryNormalMap_eq_neg
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (a : AdmissibleDirections F order G) :
    boundaryNormalMap order G (coordinate F order G a) =
      -boundaryValueMap order G (coordinate F order G a) := by
  change (toL2 (metricAtOne G.metric) (boundaryCompact G))
    (normalTrace order R p G.metric (coordinate F order G a)) =
      -(toL2 (metricAtOne G.metric) (boundaryCompact G))
        (boundaryTrace order R p G.metric (coordinate F order G a))
  rw [← map_neg]
  apply congrArg (toL2 (metricAtOne G.metric) (boundaryCompact G))
  apply Subtype.ext
  funext q
  exact normalDerivativeRaw_linearCoordinate_eq_neg
    F G.metric hmetric hfree hout a.1 q.1 q.2

/-- Faithfulness of physical boundary `L²` and proved global Cauchy uniqueness
turn vanishing coordinate boundary values into the zero coordinate field. -/
theorem coordinate_eq_zero_of_boundaryValueMap_eq_zero
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (a : AdmissibleDirections F order G)
    (hvalue : boundaryValueMap order G (coordinate F order G a) = 0) :
    coordinate F order G a = 0 := by
  let L := coordinate F order G a
  have htrace : boundaryTrace order R p G.metric L = 0 :=
    (toL2_injective (metricAtOne G.metric) (boundaryCompact G)) <| by
      simpa [boundaryValueMap, L] using hvalue
  have hLnormal := coordinate_boundaryNormalMap_eq_neg
    F order G hmetric hfree hout a
  have hnormal : normalTrace order R p G.metric L = 0 := by
    apply (toL2_injective (metricAtOne G.metric) (boundaryCompact G))
    rw [map_zero]
    exact hLnormal.trans (neg_eq_zero.mpr hvalue)
  have hz := ConformalCauchyUniqueness.harmonic_eq_zero hcomponent G.metric
    ⟨L.1, L.property.2⟩
    (congrArg Subtype.val htrace) (congrArg Subtype.val hnormal)
  have hzfun : L.1 = 0 := congrArg
    (fun w : smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric) ↦ w.1) hz
  apply Subtype.ext
  exact hzfun

/-- On admissible coordinate directions, vanishing full asymptotic data is
equivalent to the coordinate function itself vanishing. -/
theorem coordinate_asymptoticData_eq_zero_iff
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l)
    (a : AdmissibleDirections F order G) :
    asymptoticDataMap order G (coordinate F order G a) = 0 ↔
      coordinate F order G a = 0 := by
  constructor
  · intro hdata
    let L := coordinate F order G a
    have hmatch := BoundaryEnergyMatchingData.value_eq_zero
      (boundaryValueMap order G) (boundaryNormalMap order G)
      (asymptoticDataMap order G) (omega J order)
      (omega_isAlt J order)
      (omega_eq_boundary_inner order G horder)
      (boundary_inner_nonneg_of_asymptoticDataMap_eq_zero order G hcomponent)
      (0 : HarmonicSpace order G) L
    have hvalue : boundaryValueMap order G L = 0 := hmatch
      (by simp) (coordinate_boundaryNormalMap_eq_neg
        F order G hmetric hfree hout a) (by simpa [L] using hdata.symm)
    exact coordinate_eq_zero_of_boundaryValueMap_eq_zero
      F order G hmetric hfree hout hcomponent a hvalue
  · intro hzero
    rw [hzero, map_zero]

/-- Exact kernel identity behind the article's definition
`k = dim X - dim X₀`. -/
theorem coordinateDataMap_ker_eq_vanishingDirections
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l) :
    LinearMap.ker ((asymptoticDataMap order G).comp
      (coordinate F order G)) = VanishingDirections F order G := by
  ext a
  simp only [LinearMap.mem_ker]
  exact coordinate_asymptoticData_eq_zero_iff
    F order G hmetric hfree hout hcomponent horder a

/-- The literal coordinate-data space has exactly the article's dimension
`k = dim X - dim X₀`. -/
theorem finrank_coordinateDataSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l) :
    Module.finrank ℝ (CoordinateDataSpace F order G) =
      Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) := by
  have hr := LinearMap.finrank_range_add_finrank_ker
    ((asymptoticDataMap order G).comp (coordinate F order G))
  rw [coordinateDataMap_ker_eq_vanishingDirections
    F order G hmetric hfree hout hcomponent horder] at hr
  change Module.finrank ℝ (CoordinateDataSpace F order G) +
      Module.finrank ℝ (VanishingDirections F order G) =
        Module.finrank ℝ (AdmissibleDirections F order G) at hr
  omega

/-- Literal article transversality: coordinate data meet the asymptotic data
of the zero-boundary kernel only at zero. -/
theorem coordinateDataSpace_disjoint_kernelDataSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (hmetric : metricAtOne G.metric = pullbackContMDiffRiemannianMetric F)
    (hfree : ∀ q, q ∈ (𝓡∂ 2).boundary M →
      IntrinsicExteriorFreeBoundaryPointData F q)
    (hout : ∀ q (hq : q ∈ (𝓡∂ 2).boundary M),
      (hfree q hq).outwardConormal =
        HigherCodimensionImmersionChartConormal.conormal F
          (FullChartAffineWeakJet.halfSpaceBasis
            (ContinuousLinearEquiv.refl ℝ Model2)) q q)
    (hcomponent : ∀ q : M,
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (horder : ∀ l, 1 ≤ order l) :
    Disjoint (KernelDataSpace order G) (CoordinateDataSpace F order G) := by
  rw [Submodule.disjoint_def]
  intro z hzK hzV
  obtain ⟨u, rfl⟩ := hzK
  obtain ⟨a, ha⟩ := hzV
  let L := coordinate F order G a
  let U := kernelToHarmonic order G u
  have hdata : asymptoticDataMap order G U = asymptoticDataMap order G L := by
    exact ha.symm
  have hmatch := BoundaryEnergyMatchingData.value_eq_zero
    (boundaryValueMap order G) (boundaryNormalMap order G)
    (asymptoticDataMap order G) (omega J order)
    (omega_isAlt J order)
    (omega_eq_boundary_inner order G horder)
    (boundary_inner_nonneg_of_asymptoticDataMap_eq_zero order G hcomponent)
    U L
  have hUzero : boundaryValueMap order G U = 0 := by
    have ht : boundaryTrace order R p G.metric U = 0 := by
      apply Subtype.ext
      funext q
      have hut : boundaryRestriction (𝓡∂ 2) u.1 = 0 :=
        LinearMap.mem_ker.mp u.property.2
      exact congrFun hut q
    change (toL2 (metricAtOne G.metric) (boundaryCompact G))
      (boundaryTrace order R p G.metric U) = 0
    rw [ht, map_zero]
  have hLnormal : boundaryNormalMap order G L = -boundaryValueMap order G L :=
    coordinate_boundaryNormalMap_eq_neg F order G hmetric hfree hout a
  have hLvalue : boundaryValueMap order G L = 0 :=
    hmatch hUzero hLnormal hdata
  have hLzero : L = 0 := coordinate_eq_zero_of_boundaryValueMap_eq_zero
    F order G hmetric hfree hout hcomponent a hLvalue
  change asymptoticDataMap order G U = 0
  rw [hdata, hLzero, map_zero]

end SteklovLean.HigherCodimensionCoordinateTransversality

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateTransversality.coordinateDataSpace_disjoint_kernelDataSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateTransversality.coordinateDataSpace_disjoint_kernelDataSpace
