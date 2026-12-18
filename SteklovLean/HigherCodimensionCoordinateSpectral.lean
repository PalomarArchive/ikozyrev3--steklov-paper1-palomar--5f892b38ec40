module

public import SteklovLean.HigherCodimensionCoordinateNormalization
public import SteklovLean.ConformalCountingInequalities

@[expose] public section

/-!
# Spectral realization of higher-codimension coordinates

This file attaches the literal coordinate-compatible Lagrangian
normalizations to the already constructed physical self-adjoint Steklov
operator.  The geometric conormal equation is transported through the smooth
core of that operator, so every admissible ambient coordinate is a genuine
`-1` eigenfunction.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionCoordinateSpectral

open ConformalArticleAsymptoticExtraction
open ConformalBoundedAsymptoticSurjectivity
open ConformalBoundaryMeasure
open ConformalHarmonicSelection
open ConformalKreinClassification
open ConformalLagrangianDictionary
open ConformalNormalizationFamily
open ConformalPhysicalInteractionMap
open ConformalPhysicalGram
open ConformalPhysicalLagrangianNormalization
open ConformalSmoothBoundaryData
open ConformalSmoothBoundaryL2
open ConformalSmoothHarmonicSpace
open ConformalSmoothNormalTrace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateBoundaryRelation
open HigherCodimensionCoordinateNormalization
open HigherCodimensionCoordinateTransversality
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry
open PMapSpectral

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- Physical boundary traces of all literal admissible ambient coordinates. -/
def CoordinateBoundarySpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ
      (Lp ℝ 2 (ConformalBoundaryMeasure.measure
        (metricAtOne G.metric) (boundaryCompact G))) :=
  LinearMap.range ((boundaryValueMap order G).comp (coordinate F order G))

/-- A nonempty end family gives a positive coefficient half-dimension. -/
theorem euclideanCoefficients_finrank_pos [Nonempty J] (order : J → ℕ) :
    0 < Module.finrank ℝ (EuclideanCoefficients J order) := by
  simp only [finrank_euclideanSpace]
  let l : J := Classical.choice (inferInstance : Nonempty J)
  let i : ModeIndex J order := ⟨l, ⟨0, by omega⟩⟩
  letI : Nonempty (ModeIndex J order) := ⟨i⟩
  exact Fintype.card_pos

/-- The kernel of the physical coordinate trace is exactly `X₀`. -/
theorem coordinateBoundaryMap_ker_eq_vanishingDirections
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
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M) :
    LinearMap.ker ((boundaryValueMap order G).comp (coordinate F order G)) =
      VanishingDirections F order G := by
  ext a
  simp only [LinearMap.mem_ker]
  constructor
  · exact coordinate_eq_zero_of_boundaryValueMap_eq_zero
      F order G hmetric hfree hout hcomponent a
  · intro h
    change boundaryValueMap order G (coordinate F order G a) = 0
    rw [show coordinate F order G a = 0 from h, map_zero]

/-- The physical coordinate-trace space has the article's exact rank `k`. -/
theorem finrank_coordinateBoundarySpace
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
      ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M) :
    Module.finrank ℝ (CoordinateBoundarySpace F order G) =
      Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) := by
  have hr := LinearMap.finrank_range_add_finrank_ker
    ((boundaryValueMap order G).comp (coordinate F order G))
  rw [coordinateBoundaryMap_ker_eq_vanishingDirections
    F order G hmetric hfree hout hcomponent] at hr
  change Module.finrank ℝ (CoordinateBoundarySpace F order G) +
      Module.finrank ℝ (VanishingDirections F order G) =
        Module.finrank ℝ (AdmissibleDirections F order G) at hr
  omega

/-- Every admitted ambient coordinate is a genuine `-1` eigenfunction of
the physical closed realization selected by a compatible normalization. -/
theorem coordinate_mem_neg_one_eigenspace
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
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀)
    (a : AdmissibleDirections F order G) :
    boundaryValueMap order G (coordinate F order G a) ∈
      (ConformalPhysicalSpectralRealization.operator p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
        D M₀ hM₀).eigenspace (-1) := by
  let u := coordinate F order G a
  let f := boundaryTrace order R p G.metric u
  let ι := toL2 (metricAtOne G.metric) (boundaryCompact G)
  let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
    G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
    G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) D M₀ hM₀
  have hdata : euclideanDataMap order G u ∈
      normalization (euclideanInteractionMap order G D) M₀ := by
    apply hcompat
    exact LinearMap.mem_range_self
      ((euclideanDataMap order G).comp (coordinate F order G)) a
  have hnormal := normalized_extension_normal_eq_smoothAction
    order G horder hcomponent D M₀ f u rfl hdata
  have hrobin := coordinate_boundaryNormalMap_eq_neg
    F order G hmetric hfree hout a
  have hsmooth : ι (ConformalPhysicalSpectralRealization.smoothAction p R
      G.standing G.chart_smooth G.chart_inverse_smooth G.metric G.factor
      G.conformal G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
      D M₀ f) = -ι f := by
    calc
      _ = ι (normalTrace order R p G.metric u) :=
        congrArg ι hnormal.symm
      _ = -ι f := by
        simpa only [u, f, ι, boundaryValueMap, boundaryNormalMap,
          LinearMap.comp_apply] using hrobin
  have hfmem := ConformalPhysicalSpectralRealization.smooth_mem_domain p R
    G.standing G.chart_smooth G.chart_inverse_smooth G.metric G.factor
    G.conformal G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
    D M₀ hM₀ f
  refine ⟨hfmem, ?_⟩
  have haction := ConformalPhysicalSpectralRealization.smooth_action p R
    G.standing G.chart_smooth G.chart_inverse_smooth G.metric G.factor
    G.conformal G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
    D M₀ hM₀ f
  change Op.S ⟨ι f, hfmem⟩ = (-1 : ℝ) • ι f
  rw [haction, hsmooth]
  simp

/-- The entire physical coordinate-trace range lies in the `-1`
eigenspace. -/
theorem coordinateBoundarySpace_le_neg_one_eigenspace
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
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀) :
    CoordinateBoundarySpace F order G ≤
      (ConformalPhysicalSpectralRealization.operator p R G.standing
        G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
        G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
        D M₀ hM₀).eigenspace (-1) := by
  rintro _ ⟨a, rfl⟩
  exact coordinate_mem_neg_one_eigenspace F order G hmetric hfree hout
    hcomponent horder D M₀ hM₀ hcompat a

/-- The genuine `-1` eigenspace has multiplicity at least
`k = dim X - dim X₀`.  Finite-dimensionality is derived from the compact
resolvent: when `k > 0`, the coordinate inclusion first proves that `-1` is an
actual eigenvalue and hence cannot coincide with the resolvent shift. -/
theorem coordinate_rank_le_neg_one_eigenspace_finrank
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
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀) :
    Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) ≤
      Module.finrank ℝ
        ((ConformalPhysicalSpectralRealization.operator p R G.standing
          G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
          G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
          D M₀ hM₀).eigenspace (-1)) := by
  let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
    G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
    G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) D M₀ hM₀
  let k := Module.finrank ℝ (AdmissibleDirections F order G) -
    Module.finrank ℝ (VanishingDirections F order G)
  have hdim : Module.finrank ℝ (CoordinateBoundarySpace F order G) = k :=
    finrank_coordinateBoundarySpace F order G hmetric hfree hout hcomponent
  have hle : CoordinateBoundarySpace F order G ≤ Op.eigenspace (-1) :=
    coordinateBoundarySpace_le_neg_one_eigenspace F order G hmetric hfree
      hout hcomponent horder D M₀ hM₀ hcompat
  letI : FiniteDimensional ℝ (CoordinateBoundarySpace F order G) :=
    LinearMap.finiteDimensional_range
      ((boundaryValueMap order G).comp (coordinate F order G))
  change k ≤ Module.finrank ℝ (Op.eigenspace (-1))
  by_cases hk : k = 0
  · rw [hk]
    exact Nat.zero_le _
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hspacepos : 0 < Module.finrank ℝ
        (CoordinateBoundarySpace F order G) := by
      rw [hdim]
      exact hkpos
    letI : Nontrivial (CoordinateBoundarySpace F order G) :=
      Module.finrank_pos_iff.mp hspacepos
    have hspace_ne : CoordinateBoundarySpace F order G ≠ ⊥ :=
      Submodule.nontrivial_iff_ne_bot.mp inferInstance
    have heig_ne : Op.eigenspace (-1) ≠ ⊥ := by
      obtain ⟨f, hf, hf0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hspace_ne
      exact (Submodule.ne_bot_iff (Op.eigenspace (-1))).mpr ⟨f, hle hf, hf0⟩
    have heig : Op.IsEigenvalue (-1) :=
      Op.isEigenvalue_iff_eigenspace_ne_bot.mpr heig_ne
    have hshift : (-1 : ℝ) + Op.lam ≠ 0 := Op.add_lam_ne_zero heig
    letI : FiniteDimensional ℝ (Op.eigenspace (-1)) :=
      Op.finiteDimensional_eigenspace hshift
    rw [← hdim]
    exact Submodule.finrank_mono hle

/-- If the admitted coordinate rank fills the coefficient space, then the
complete negative spectrum of the genuine physical realization is exactly
`{-1}`, with multiplicity `N`. -/
theorem negative_spectrum_eq_singleton_of_full_coordinate_rank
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
    (D : CorrectedModes order G)
    (M₀ : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)
    (hM₀ : M₀.IsSymmetric)
    (hcompat : EuclideanCoordinateDataSpace F order G ≤
      normalization (euclideanInteractionMap order G D) M₀)
    (hfull : Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) =
      Module.finrank ℝ (EuclideanCoefficients J order))
    (hN : 0 < Module.finrank ℝ (EuclideanCoefficients J order)) :
    let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth hcomponent G.factor_pos (boundaryCompact G)
      D M₀ hM₀
    {s : ℝ | s ∈ PMapRealSpectrum.spectrum Op.S ∧ s < 0} = {-1} ∧
      Module.finrank ℝ (Op.eigenspace (-1)) =
        Module.finrank ℝ (EuclideanCoefficients J order) := by
  let Op := ConformalPhysicalSpectralRealization.operator p R G.standing
    G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
    G.factor_smooth hcomponent G.factor_pos (boundaryCompact G) D M₀ hM₀
  have hcoord0 := coordinate_rank_le_neg_one_eigenspace_finrank
    F order G hmetric hfree hout hcomponent horder D M₀ hM₀ hcompat
  have hcoord : Module.finrank ℝ (EuclideanCoefficients J order) ≤
      Module.finrank ℝ (Op.eigenspace (-1)) := by
    rw [← hfull]
    exact hcoord0
  have h := ConformalCountingInequalities.negative_spectrum_eq_singleton
    (ConformalPhysicalWeakDtN.operator p R G.standing G.chart_smooth
      G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
      hcomponent G.factor_pos (boundaryCompact G))
    (ConformalPhysicalWeakDtN.formBddBelow_zero p R G.standing
      G.chart_smooth G.chart_inverse_smooth G.metric G.factor G.conformal
      G.factor_smooth hcomponent G.factor_pos (boundaryCompact G))
    (psi G.metric (boundaryCompact G) D) M₀ hM₀ hN hcoord
  rcases h with ⟨hspec, hdim⟩
  constructor
  · exact hspec
  · exact hdim

/-- The literal coordinate-data space is Lagrangian exactly when its article
rank `k` fills the `N`-dimensional coefficient half-space. -/
theorem euclideanCoordinateDataSpace_isLagrangian_iff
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
    IsLagrangian ConformalLagrangianDictionary.omega
        (EuclideanCoordinateDataSpace F order G) ↔
      Module.finrank ℝ (AdmissibleDirections F order G) -
          Module.finrank ℝ (VanishingDirections F order G) =
        Fintype.card (ModeIndex J order) := by
  have hV := euclideanCoordinateDataSpace_isotropic
    F order G hmetric hfree hout horder
  have hVdim := finrank_euclideanCoordinateDataSpace
    F order G hmetric hfree hout hcomponent horder
  constructor
  · intro hL
    have hd := hL.two_mul_finrank omega_isSymplectic
    simp only [Module.finrank_prod, finrank_euclideanSpace] at hd
    rw [hVdim] at hd
    omega
  · intro hfull
    apply SteklovLean.Paper1Input.isLagrangian_of_isotropic_of_two_mul_finrank
      omega_isSymplectic hV
    simp only [Module.finrank_prod, finrank_euclideanSpace]
    rw [hVdim, hfull]
    omega

/-- At full coordinate rank, `V` itself is the unique Lagrangian complement
of the physical kernel graph that contains all coordinate data. -/
theorem unique_coordinate_normalization_of_full_rank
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
    (D : CorrectedModes order G)
    [DecidableEq (ModeIndex J order)]
    (hfull : Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) =
      Fintype.card (ModeIndex J order)) :
    IsCompl (euclideanInteractionMap order G D).graph
        (EuclideanCoordinateDataSpace F order G) ∧
      IsLagrangian ConformalLagrangianDictionary.omega
        (EuclideanCoordinateDataSpace F order G) ∧
      ∀ L : Submodule ℝ
          (EuclideanCoefficients J order × EuclideanCoefficients J order),
        IsCompl (euclideanInteractionMap order G D).graph L →
        IsLagrangian ConformalLagrangianDictionary.omega L →
        EuclideanCoordinateDataSpace F order G ≤ L →
        L = EuclideanCoordinateDataSpace F order G := by
  have hV := euclideanCoordinateDataSpace_isotropic
    F order G hmetric hfree hout horder
  have htrans0 := euclideanCoordinateDataSpace_disjoint_kernelDataSpace
    F order G hmetric hfree hout hcomponent horder
  have hgraph := euclideanKernelDataSpace_eq_graph order G D <|
    (exists_interactionMap_with_kernel_graph order p R G hcomponent).choose_spec.1
  have htrans : Disjoint (euclideanInteractionMap order G D).graph
      (EuclideanCoordinateDataSpace F order G) := by
    rw [← hgraph]
    exact htrans0
  have hQ := euclideanInteractionMap_symmetric order G D horder
  apply unique_normalization_of_full_dimension
    (euclideanInteractionMap order G D) hQ
      (EuclideanCoordinateDataSpace F order G) hV htrans
  rw [finrank_euclideanCoordinateDataSpace
    F order G hmetric hfree hout hcomponent horder, hfull]

/-- Since at most `n` independent ambient coordinates exist, `V` cannot be
Lagrangian once the coefficient half-dimension `N` exceeds `n`. -/
theorem euclideanCoordinateDataSpace_not_lagrangian_of_ambient_lt_modeCount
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
    (hlarge : n < Fintype.card (ModeIndex J order)) :
    ¬ IsLagrangian ConformalLagrangianDictionary.omega
      (EuclideanCoordinateDataSpace F order G) := by
  intro hL
  have hk := (euclideanCoordinateDataSpace_isLagrangian_iff
    F order G hmetric hfree hout hcomponent horder).mp hL
  have hdim := finrank_coordinateFunctionSpace F order G
  have hle := finrank_coordinateFunctionSpace_le_ambient F order G
  rw [hdim, hk] at hle
  omega

end SteklovLean.HigherCodimensionCoordinateSpectral

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.coordinate_mem_neg_one_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.coordinate_mem_neg_one_eigenspace

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.coordinate_rank_le_neg_one_eigenspace_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.coordinate_rank_le_neg_one_eigenspace_finrank

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.negative_spectrum_eq_singleton_of_full_coordinate_rank

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.euclideanCoordinateDataSpace_isLagrangian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.euclideanCoordinateDataSpace_isLagrangian_iff

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.unique_coordinate_normalization_of_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.unique_coordinate_normalization_of_full_rank

/-- info: 'SteklovLean.HigherCodimensionCoordinateSpectral.euclideanCoordinateDataSpace_not_lagrangian_of_ambient_lt_modeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateSpectral.euclideanCoordinateDataSpace_not_lagrangian_of_ambient_lt_modeCount
