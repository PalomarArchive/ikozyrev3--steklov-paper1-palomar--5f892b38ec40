module

public import SteklovLean.HigherCodimensionCoordinateTransversality
public import SteklovLean.ConformalPhysicalLagrangianNormalization
public import SteklovLean.ConformalNormalizationFamily

@[expose] public section

/-!
# Lagrangian normalizations containing higher-codimension coordinates

The article's coefficient blocks are flattened into their canonical Euclidean
carrier.  This file transports the proved coordinate isotropy, dimension and
transversality to that carrier, identifies the physical kernel data with the
graph of the genuine interaction map, and invokes the general symmetric
extension theorem.  The resulting affine family is the one asserted in the
higher-codimension proposition.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Bundle InnerProductSpace Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionCoordinateNormalization

open ConformalArticleAsymptoticExtraction
open ConformalKernelIsotropy
open ConformalLagrangianDictionary
open ConformalNormalizationFamily
open ConformalPhysicalInteractionMap
open ConformalPhysicalLagrangianNormalization
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open HigherCodimensionAdmissibleCoordinates
open HigherCodimensionCoordinateIsotropy
open HigherCodimensionCoordinateTransversality
open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionIntrinsicExteriorFreeBoundaryGeometry

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The literal coordinate-data subspace in the Euclidean coefficient
presentation used by the matrix and spectral APIs. -/
def EuclideanCoordinateDataSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ
      (EuclideanCoefficients J order × EuclideanCoefficients J order) :=
  LinearMap.range ((euclideanDataMap order G).comp (coordinate F order G))

/-- The physical zero-boundary kernel data in the same Euclidean carrier. -/
def EuclideanKernelDataSpace
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ
      (EuclideanCoefficients J order × EuclideanCoefficients J order) :=
  LinearMap.range ((euclideanDataMap order G).comp (kernelToHarmonic order G))

/-- Flattening loses no full asymptotic data. -/
theorem euclideanDataMap_eq_zero_iff
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) :
    euclideanDataMap order G u = 0 ↔ asymptoticDataMap order G u = 0 := by
  constructor
  · intro h
    apply Prod.ext
    · apply (coefficientLinearEquiv J order).symm.injective
      exact congrArg Prod.fst h
    · apply (coefficientLinearEquiv J order).symm.injective
      exact congrArg Prod.snd h
  · intro h
    apply Prod.ext
    · have hf := congrArg Prod.fst h
      change principalCoefficientMap order G u = 0 at hf
      change (coefficientLinearEquiv J order).symm
        (principalCoefficientMap order G u) = 0
      rw [hf, map_zero]
    · have hs := congrArg Prod.snd h
      change regularCoefficientMap order G u = 0 at hs
      change (coefficientLinearEquiv J order).symm
        (regularCoefficientMap order G u) = 0
      rw [hs, map_zero]

/-- Equality after Euclidean flattening is equivalent to equality of the
literal endwise data. -/
theorem euclideanDataMap_injective_on_values
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) {u v : HarmonicSpace order G}
    (h : euclideanDataMap order G u = euclideanDataMap order G v) :
    asymptoticDataMap order G u = asymptoticDataMap order G v := by
  apply Prod.ext
  · apply (coefficientLinearEquiv J order).symm.injective
    exact congrArg Prod.fst h
  · apply (coefficientLinearEquiv J order).symm.injective
    exact congrArg Prod.snd h

/-- Exact article dimension after canonical Euclidean flattening. -/
theorem finrank_euclideanCoordinateDataSpace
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
    Module.finrank ℝ (EuclideanCoordinateDataSpace F order G) =
      Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) := by
  have hker : LinearMap.ker ((euclideanDataMap order G).comp
      (coordinate F order G)) = VanishingDirections F order G := by
    ext a
    change euclideanDataMap order G (coordinate F order G a) = 0 ↔
      coordinate F order G a = 0
    rw [euclideanDataMap_eq_zero_iff]
    exact coordinate_asymptoticData_eq_zero_iff
      F order G hmetric hfree hout hcomponent horder a
  have hr := LinearMap.finrank_range_add_finrank_ker
    ((euclideanDataMap order G).comp (coordinate F order G))
  rw [hker] at hr
  change Module.finrank ℝ (EuclideanCoordinateDataSpace F order G) +
      Module.finrank ℝ (VanishingDirections F order G) =
        Module.finrank ℝ (AdmissibleDirections F order G) at hr
  omega

/-- Coordinate data remain isotropic after canonical Euclidean flattening. -/
theorem euclideanCoordinateDataSpace_isotropic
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
    (horder : ∀ l, 1 ≤ order l) :
    IsIsotropic ConformalLagrangianDictionary.omega
      (EuclideanCoordinateDataSpace F order G) := by
  rw [IsIsotropic]
  rintro _ ⟨a, rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨b, rfl⟩
  have hraw := coordinateData_omega_eq_zero
    F order G hmetric hfree hout horder b a
  rw [ConformalVariableOrderAsymptoticData.omega_apply,
    pairing_eq_inner order, pairing_eq_inner order] at hraw
  exact hraw

/-- Euclidean coordinate data are transverse to Euclidean physical kernel
data. -/
theorem euclideanCoordinateDataSpace_disjoint_kernelDataSpace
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
    Disjoint (EuclideanKernelDataSpace order G)
      (EuclideanCoordinateDataSpace F order G) := by
  rw [Submodule.disjoint_def]
  intro z hzK hzV
  obtain ⟨u, rfl⟩ := hzK
  obtain ⟨a, ha⟩ := hzV
  let U := kernelToHarmonic order G u
  let L := coordinate F order G a
  have heuc : euclideanDataMap order G U = euclideanDataMap order G L := ha.symm
  have hraw := euclideanDataMap_injective_on_values order G heuc
  have hdisj := coordinateDataSpace_disjoint_kernelDataSpace
    F order G hmetric hfree hout hcomponent horder
  have hrawzero : asymptoticDataMap order G U = 0 := by
    apply Submodule.disjoint_def.mp hdisj
    · exact ⟨u, rfl⟩
    · exact ⟨a, hraw.symm⟩
  have hUzero : euclideanDataMap order G U = 0 :=
    (euclideanDataMap_eq_zero_iff order G U).mpr hrawzero
  exact hUzero

/-- The Euclidean data of one corrected mode are `(c,Qc)`. -/
theorem euclideanDataMap_mode
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (c : EuclideanCoefficients J order) :
    euclideanDataMap order G
        (kernelToHarmonic order G
          (correctedModeMap order G D (coefficientLinearEquiv J order c))) =
      (c, euclideanInteractionMap order G D c) := by
  have h := asymptoticDataMap_mode order G D
    (coefficientLinearEquiv J order c)
  apply Prod.ext
  · change (coefficientLinearEquiv J order).symm
      (asymptoticDataMap order G
        (kernelToHarmonic order G
          (correctedModeMap order G D (coefficientLinearEquiv J order c)))).1 = c
    rw [h]
    exact (coefficientLinearEquiv J order).symm_apply_apply c
  · change (coefficientLinearEquiv J order).symm
      (asymptoticDataMap order G
        (kernelToHarmonic order G
          (correctedModeMap order G D (coefficientLinearEquiv J order c)))).2 =
        euclideanInteractionMap order G D c
    rw [h]
    rfl

/-- Bijectivity of physical principal coefficients identifies the Euclidean
kernel-data space with the genuine interaction graph. -/
theorem euclideanKernelDataSpace_eq_graph
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (D : CorrectedModes order G)
    (hbij : Function.Bijective (kernelPrincipalCoefficientMap order G)) :
    EuclideanKernelDataSpace order G =
      (euclideanInteractionMap order G D).graph := by
  have hsurj := modes_surjective_of_coefficient_bijective order G D hbij
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, rfl⟩ := hsurj u
    let ce := (coefficientLinearEquiv J order).symm c
    have hm := euclideanDataMap_mode order G D ce
    change euclideanDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D c)) ∈
        (euclideanInteractionMap order G D).graph
    simpa only [ce, LinearEquiv.apply_symm_apply] using hm ▸
      (show (ce, euclideanInteractionMap order G D ce) ∈
        (euclideanInteractionMap order G D).graph from rfl)
  · intro hz
    change z.2 = euclideanInteractionMap order G D z.1 at hz
    refine ⟨correctedModeMap order G D
      (coefficientLinearEquiv J order z.1), ?_⟩
    change euclideanDataMap order G
      (kernelToHarmonic order G (correctedModeMap order G D
        (coefficientLinearEquiv J order z.1))) = z
    rw [euclideanDataMap_mode order G D]
    exact Prod.ext rfl hz.symm

/-- The complete nonempty affine family of Lagrangian complements containing
the literal higher-codimension coordinate data, with the article's exact
dimension and unique matrix parametrization. -/
theorem exists_coordinate_normalization_affineFamily
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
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
    [DecidableEq (ModeIndex J order)] :
    ∃ (D : CorrectedModes order G)
      (A : AffineSubspace ℝ
        (Matrix (ModeIndex J order) (ModeIndex J order) ℝ)),
      Function.Bijective (kernelPrincipalCoefficientMap order G) ∧
      EuclideanKernelDataSpace order G =
        (euclideanInteractionMap order G D).graph ∧
      (A : Set (Matrix (ModeIndex J order) (ModeIndex J order) ℝ)).Nonempty ∧
      (∀ M₀, M₀ ∈ A ↔ M₀.IsSymm ∧
        EuclideanCoordinateDataSpace F order G ≤
          normalization (euclideanInteractionMap order G D)
            M₀.toEuclideanLin) ∧
      Module.finrank ℝ A.direction =
        (Fintype.card (ModeIndex J order) -
          (Module.finrank ℝ (AdmissibleDirections F order G) -
            Module.finrank ℝ (VanishingDirections F order G))) *
        (Fintype.card (ModeIndex J order) -
          (Module.finrank ℝ (AdmissibleDirections F order G) -
            Module.finrank ℝ (VanishingDirections F order G)) + 1) / 2 ∧
      (∀ L : Submodule ℝ
          (EuclideanCoefficients J order × EuclideanCoefficients J order),
        (IsCompl (euclideanInteractionMap order G D).graph L ∧
          IsLagrangian ConformalLagrangianDictionary.omega L ∧
          EuclideanCoordinateDataSpace F order G ≤ L) ↔
        ∃! M₀ : Matrix (ModeIndex J order) (ModeIndex J order) ℝ,
          M₀ ∈ A ∧ L = normalization
            (euclideanInteractionMap order G D) M₀.toEuclideanLin) := by
  classical
  obtain ⟨D, hbij, _hdimK, _hrawGraph⟩ :=
    exists_interactionMap_with_kernel_graph order p R G hcomponent
  have hgraph := euclideanKernelDataSpace_eq_graph order G D hbij
  have hV := euclideanCoordinateDataSpace_isotropic
    F order G hmetric hfree hout horder
  have hdisj := euclideanCoordinateDataSpace_disjoint_kernelDataSpace
    F order G hmetric hfree hout hcomponent horder
  have htrans : Disjoint (euclideanInteractionMap order G D).graph
      (EuclideanCoordinateDataSpace F order G) := by
    rw [← hgraph]
    exact hdisj
  have hQ := euclideanInteractionMap_symmetric order G D horder
  obtain ⟨A, hA, hmem, hdim, hdict⟩ := normalization_affineFamily
    (euclideanInteractionMap order G D) hQ
      (EuclideanCoordinateDataSpace F order G) hV htrans
  have hVdim := finrank_euclideanCoordinateDataSpace
    F order G hmetric hfree hout hcomponent horder
  rw [hVdim] at hdim
  exact ⟨D, A, hbij, hgraph, hA, hmem, hdim, hdict⟩

end SteklovLean.HigherCodimensionCoordinateNormalization

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionCoordinateNormalization.euclideanCoordinateDataSpace_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNormalization.euclideanCoordinateDataSpace_isotropic

/-- info: 'SteklovLean.HigherCodimensionCoordinateNormalization.euclideanKernelDataSpace_eq_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNormalization.euclideanKernelDataSpace_eq_graph

/-- info: 'SteklovLean.HigherCodimensionCoordinateNormalization.exists_coordinate_normalization_affineFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionCoordinateNormalization.exists_coordinate_normalization_affineFamily
