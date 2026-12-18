module

public import SteklovLean.ConformalArticleDirichletLift

@[expose] public section

/-! # The literal harmonic decomposition

Combine the constructed bounded lift and corrected modes with geometric
zero-coefficient uniqueness. The decomposition holds for every literal
admissible harmonic field.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Bundle Manifold Metric Set Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalArticleHarmonicDecomposition

open ConformalSmoothBoundaryExtension ConformalSmoothHarmonicSpace
open ConformalGlobalAdmissibleSpace
open ConformalVariableOrderAsymptoticData ConformalVariableOrderPunctureAdmissibility
open ConformalFilledContinuousPunctureBound ConformalPaperF1
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalHarmonicity FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding
open RiemannianCoordinateLaplacian

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Equal physical traces and equal principal coefficients determine the
literal admissible harmonic function uniquely. -/
theorem eq_of_boundary_of_coefficients
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    {u v : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)}
    (hb : EqOn (u : M → ℝ) (v : M → ℝ) ((𝓡∂ 2).boundary M))
    (hc : harmonicCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u =
      harmonicCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) v) : u = v := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    letI : IsEmpty J := hJ
    have hcore : geom.core = univ := by
      simpa using congrArg (fun s : Set M ↦ sᶜ) geom.outside_core_eq
    letI : CompactSpace M := ⟨hcore ▸ geom.core_compact⟩
    apply Subtype.ext
    exact ConformalDirichletModelTransport.eq_of_boundary
      (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
      ConformalDirichletModelTransport.trans_refl_eq.symm (metricAtOne g) hcomponent
      u.property.2 v.property.2 hb
  | inr hJ =>
    letI : Nonempty J := hJ
    let S := smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
    let T := boundaryRestriction (𝓡∂ 2) (M := M)
    let k : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g) :=
      ⟨(u : M → ℝ) - (v : M → ℝ), by
        change _ ∈ paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g) ∧ T _ = 0
        refine ⟨(paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g)).sub_mem
          u.property v.property, ?_⟩
        apply (boundaryRestriction_eq_zero_iff (𝓡∂ 2) _).mpr
        intro q hq
        exact sub_eq_zero.mpr (hb hq)⟩
    have hk : kernelCoefficientMap order R geom.radius_pos p S T k = 0 := by
      change harmonicCoefficientMap order R geom.radius_pos p S (u - v) = 0
      rw [map_sub, hc, sub_self]
    obtain ⟨w, _hw, huniq⟩ := ConformalArticleCorrectedModes.existsUnique_kernel_with_coefficients
      order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos 0
    have hk0 : k = 0 := (huniq k hk).trans (huniq 0 (map_zero _)).symm
    apply Subtype.ext
    exact sub_eq_zero.mp (congrArg Subtype.val hk0)

/-- Existence and uniqueness among all globally bounded smooth harmonic
functions on the original surface with the specified physical trace. -/
theorem existsUnique_bounded_solution
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (f : M → ℝ)
    (hf : IsSmoothBoundaryData (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) f) :
    ∃! u : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q = 0) ∧
      EqOn u f ((𝓡∂ 2).boundary M) ∧ (∃ C : ℝ, ∀ q, |u q| ≤ C) := by
  obtain ⟨u, hub, huc, huBound⟩ := ConformalArticleDirichletLift.exists_bounded_lift
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos f hf
  have hu := (mem_paperHarmonicSpace_iff (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  refine ⟨u.1, ⟨hu.1, hu.2.1, hub, huBound⟩, ?_⟩
  intro v hv
  have hvc := ConformalArticleDirichletLift.hasCoefficients_zero_of_bounded
    order R p v hv.2.2.2
  let vH : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g) :=
    ⟨v, (mem_paperHarmonicSpace_iff (𝓡∂ 2) order R p (metricAtOne g) v).mpr
      ⟨hv.1, hv.2.1, 0, hvc⟩⟩
  let coeff := harmonicCoefficientMap order R geom.radius_pos p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
  have huc0 : coeff u = 0 :=
    globalCoefficientMap_eq_of_hasCoefficients order R geom.radius_pos p _ 0 huc
  have hvc0 : coeff vH = 0 :=
    globalCoefficientMap_eq_of_hasCoefficients order R geom.radius_pos p _ 0 hvc
  have heq := eq_of_boundary_of_coefficients order p R geom hp hpInv hcomponent
    g μ hconformal hμ hμpos (u := vH) (v := u)
    (hv.2.2.1.trans hub.symm) (hvc0.trans huc0.symm)
  exact congrArg Subtype.val heq

/-- A single constructed family of corrected modes decomposes every
literal harmonic field into a bounded lift of its trace and its principal
modes. The coefficient vector is the existing canonical coefficient map. -/
theorem decomposition_with_modes
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (D : ConformalGlobalCorrectedModes.Data order R p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2))) :
      ∀ u : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
        ∃ v : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
          EqOn (v : M → ℝ) (u : M → ℝ) ((𝓡∂ 2).boundary M) ∧
          HasCoefficients order R (chartReadings p (v : M → ℝ)) 0 ∧
          (∃ C : ℝ, ∀ q, |(v : M → ℝ) q| ≤ C) ∧
          (u : M → ℝ) = (v : M → ℝ) + D.raw
            (harmonicCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u) := by
  intro u
  have hu := (mem_paperHarmonicSpace_iff (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  have hdata := ConformalDirichletModelTransport.isSmoothBoundaryData_of_contMDiff
    (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    ConformalDirichletModelTransport.trans_refl_eq.symm hu.1
  obtain ⟨v, hvb, hvc, hvBound⟩ := ConformalArticleDirichletLift.exists_bounded_lift
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos u.1 hdata
  let S := smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)
  let T := boundaryRestriction (𝓡∂ 2) (M := M)
  let coeff := harmonicCoefficientMap order R geom.radius_pos p S
  let c := coeff u
  let m : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g) :=
    zeroBoundaryToHarmonic order R p S T (D.modes c)
  have hmc : coeff m = c := D.kernelCoefficientMap_modes geom.radius_pos c
  have hvc0 : coeff v = 0 :=
    globalCoefficientMap_eq_of_hasCoefficients order R geom.radius_pos p _ 0 hvc
  have hmb : ∀ q ∈ (𝓡∂ 2).boundary M, (m : M → ℝ) q = 0 :=
    (boundaryRestriction_eq_zero_iff (𝓡∂ 2) (D.raw c)).mp (D.raw_trace c)
  have heq : u = v + m := eq_of_boundary_of_coefficients
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
    (by
      intro q hq
      change (u : M → ℝ) q = (v : M → ℝ) q + (m : M → ℝ) q
      rw [hmb q hq, add_zero]
      exact (hvb hq).symm)
    (by
      change coeff u = coeff (v + m)
      rw [map_add, hvc0, hmc, zero_add])
  exact ⟨v, hvb, hvc, hvBound, congrArg Subtype.val heq⟩

/-- A corrected mode family exists and decomposes every admissible harmonic field. -/
theorem exists_decomposition
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    : ∃ D : ConformalGlobalCorrectedModes.Data order R p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)),
      ∀ u : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
        ∃ v : paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne g),
          EqOn (v : M → ℝ) (u : M → ℝ) ((𝓡∂ 2).boundary M) ∧
          HasCoefficients order R (chartReadings p (v : M → ℝ)) 0 ∧
          (∃ C : ℝ, ∀ q, |(v : M → ℝ) q| ≤ C) ∧
          (u : M → ℝ) = (v : M → ℝ) + D.raw
            (harmonicCoefficientMap order R geom.radius_pos p
        (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) u) := by
  obtain ⟨D⟩ := ConformalArticleCorrectedModes.exists_correctedModes
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  exact ⟨D, decomposition_with_modes order p R geom hp hpInv hcomponent
    g μ hconformal hμ hμpos D⟩

end SteklovLean.ConformalArticleHarmonicDecomposition

/-- info: 'SteklovLean.ConformalArticleHarmonicDecomposition.eq_of_boundary_of_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicDecomposition.eq_of_boundary_of_coefficients

/-- info: 'SteklovLean.ConformalArticleHarmonicDecomposition.exists_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicDecomposition.exists_decomposition

/-- info: 'SteklovLean.ConformalArticleHarmonicDecomposition.existsUnique_bounded_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicDecomposition.existsUnique_bounded_solution

/-- info: 'SteklovLean.ConformalArticleHarmonicDecomposition.decomposition_with_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleHarmonicDecomposition.decomposition_with_modes
