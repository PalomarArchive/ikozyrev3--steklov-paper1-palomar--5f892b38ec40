module

public import SteklovLean.ConformalSmoothBoundaryL2
public import SteklovLean.ConformalArticleHarmonicStructure
public import SteklovLean.ConformalKreinMatrix
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

/-! # Physical Gram matrix and onto transpose of the constructed conormal modes

The mode map lands in L2 for the original intrinsic boundary length. Its
injectivity follows from geometric Cauchy uniqueness and the faithful smooth
boundary embedding. Every mode belongs to the actual smooth boundary core.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold

namespace SteklovLean.ConformalPhysicalGram
open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2 ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData ConformalPhysicalConormalDecomposition
open FinitePunctureConformalHarmonicity ConformalKreinClassification
open FinitePunctureStandingGeometry FinitePunctureConformalMetricOverlap

variable {M J : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  {order : J → ℕ} {R : J → ℝ} {p : J → OpenPartialHomeomorph M ℂ}

variable (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
  (hb : IsCompact ((𝓡∂ 2).boundary M))
  (D : ConformalGlobalCorrectedModes.Data order R p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))

/-- The actual physical mode map, using Euclidean coefficient coordinates. -/
def psi : EuclideanCoefficients J order →L[ℝ]
    Lp ℝ 2 (ConformalBoundaryMeasure.measure (metricAtOne g) hb) :=
  ((toL2 (metricAtOne g) hb).comp ((normalModes g D).comp
    (coefficientLinearEquiv J order).toLinearMap)).toContinuousLinearMap

theorem psi_apply (a : EuclideanCoefficients J order) :
    psi g hb D a = toL2 (metricAtOne g) hb (normalModes g D (coefficientLinearEquiv J order a)) := rfl

theorem psi_injective
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hR : ∀ l, 0 < R l) : Function.Injective (psi g hb D) :=
  (toL2_injective (metricAtOne g) hb).comp
    ((ConformalPhysicalConormalIndependence.normalModes_injective hcomponent g D hR).comp
      (coefficientLinearEquiv J order).injective)

theorem range_psi_le : LinearMap.range (psi g hb D).toLinearMap ≤
    LinearMap.range (toL2 (metricAtOne g) hb) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨normalModes g D (coefficientLinearEquiv J order a), rfl⟩

/-- The article's finite Gram matrix for its individual physical conormals. -/
def gram : Matrix (ModeIndex J order) (ModeIndex J order) ℝ :=
  Matrix.gram ℝ (fun i ↦ toL2 (metricAtOne g) hb (normalModes g D (coefficientUnit J order i)))

theorem gram_entry (i j : ModeIndex J order) :
    gram g hb D i j = ∫ q,
      zeroExtension (normalModes g D (coefficientUnit J order i)).1 q *
      zeroExtension (normalModes g D (coefficientUnit J order j)).1 q
      ∂ConformalBoundaryMeasure.measure (metricAtOne g) hb :=
  pairing_eq_integral (metricAtOne g) hb _ _

theorem gram_posDef
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hR : ∀ l, 0 < R l) : (gram g hb D).PosDef := by
  apply Matrix.posDef_gram_of_linearIndependent
  exact (ConformalPhysicalConormalIndependence.normalModeFamily_linearIndependent
    hcomponent g D hR).map' (toL2 (metricAtOne g) hb)
      (LinearMap.ker_eq_bot.mpr (toL2_injective (metricAtOne g) hb))

theorem gram_det_ne_zero [DecidableEq (ModeIndex J order)]
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hR : ∀ l, 0 < R l) : (gram g hb D).det ≠ 0 :=
  (gram_posDef g hb D hcomponent hR).det_pos.ne'

/-- The transpose is onto already on smooth physical boundary data. -/
theorem transpose_surjective
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hR : ∀ l, 0 < R l) :
    Function.Surjective (coreTranspose (toL2 (metricAtOne g) hb) (psi g hb D)) :=
  coreTranspose_surjective _ _ (psi_injective g hb D hcomponent hR) (range_psi_le g hb D)

/-- Flattening preserves every labelled individual principal mode. -/
theorem coefficientLinearEquiv_basis (i : ModeIndex J order) :
    coefficientLinearEquiv J order (EuclideanSpace.basisFun (ModeIndex J order) ℝ i) =
      coefficientUnit J order i := by
  classical
  rcases i with ⟨l, m⟩
  ext k n
  change (EuclideanSpace.basisFun (ModeIndex J order) ℝ ⟨l, m⟩) ⟨k, n⟩ =
    coefficientUnit J order ⟨l, m⟩ k n
  by_cases hkl : k = l
  · subst k
    by_cases hnm : n = m
    · subst n
      simp [coefficientUnit, EuclideanSpace.basisFun_apply]
    · simp [coefficientUnit, EuclideanSpace.basisFun_apply, hnm]
  · simp [coefficientUnit, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, hkl, Ne.symm hkl]

/-- Each transpose coordinate is exactly the physical integral in the article. -/
theorem transpose_coordinate (f : smoothBoundaryData (M := M)) (i : ModeIndex J order) :
    coreTranspose (toL2 (metricAtOne g) hb) (psi g hb D) f i =
      ∫ q, zeroExtension f.1 q * zeroExtension (normalModes g D (coefficientUnit J order i)).1 q
        ∂ConformalBoundaryMeasure.measure (metricAtOne g) hb := by
  rw [coreTranspose_coordinate, psi_apply, coefficientLinearEquiv_basis]
  exact pairing_eq_integral (metricAtOne g) hb _ _

/-- Applying the transpose to mode j gives column j of the physical Gram matrix. -/
theorem transpose_mode (i j : ModeIndex J order) :
    coreTranspose (toL2 (metricAtOne g) hb) (psi g hb D)
      (normalModes g D (coefficientUnit J order j)) i = gram g hb D i j := by
  rw [transpose_coordinate, gram_entry]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ ↦ mul_comm _ _)

/-- The existing Krein algebra now classifies symmetric physical smooth
finite-rank corrections, with the genuine boundary pairing and transpose. -/
theorem symmetric_correction_iff_matrix [DecidableEq (ModeIndex J order)]
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hR : ∀ l, 0 < R l)
    (G : smoothBoundaryData (M := M) →ₗ[ℝ] EuclideanCoefficients J order) :
    (∀ f h, pairing (metricAtOne g) hb
        (normalModes g D (coefficientLinearEquiv J order (G f))) h =
      pairing (metricAtOne g) hb f
        (normalModes g D (coefficientLinearEquiv J order (G h)))) ↔
      ∃! A : Matrix (ModeIndex J order) (ModeIndex J order) ℝ, A.IsSymm ∧
        G = A.toEuclideanLin.comp (coreTranspose (toL2 (metricAtOne g) hb) (psi g hb D)) :=
  symmetric_iff_existsUnique_matrix _ _ (psi_injective g hb D hcomponent hR)
    (range_psi_le g hb D) G

/-- Construct all Gram/transpose data from the article's smooth geometry.
The compactness of the physical boundary follows from its closedness and
the compact core; neither a mode packet nor L2 injectivity is an input. -/
theorem exists_geometric_gram
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (Metric.ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ Metric.ball (0 : ℂ) (R l) \ {0} → 0 < μ l z) :
    ∃ hb : IsCompact ((𝓡∂ 2).boundary M),
      ∃ D : ConformalGlobalCorrectedModes.Data order R p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)),
        Function.Injective (psi g hb D) ∧ (gram g hb D).PosDef ∧
        Function.Surjective (coreTranspose (toL2 (metricAtOne g) hb) (psi g hb D)) := by
  have hb : IsCompact ((𝓡∂ 2).boundary M) := geom.core_compact.of_isClosed_subset
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) geom.boundary_subset_core
  obtain ⟨D⟩ := ConformalArticleCorrectedModes.exists_correctedModes
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  exact ⟨hb, D, psi_injective g hb D hcomponent geom.radius_pos,
    gram_posDef g hb D hcomponent geom.radius_pos,
    transpose_surjective g hb D hcomponent geom.radius_pos⟩

end SteklovLean.ConformalPhysicalGram

/-- info: 'SteklovLean.ConformalPhysicalGram.gram_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalGram.gram_posDef

/-- info: 'SteklovLean.ConformalPhysicalGram.transpose_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalGram.transpose_surjective

/-- info: 'SteklovLean.ConformalPhysicalGram.transpose_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalGram.transpose_coordinate

/-- info: 'SteklovLean.ConformalPhysicalGram.exists_geometric_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalGram.exists_geometric_gram

/-- info: 'SteklovLean.ConformalPhysicalGram.symmetric_correction_iff_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalGram.symmetric_correction_iff_matrix
