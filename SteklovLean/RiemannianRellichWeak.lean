module

public import SteklovLean.RiemannianRellichUniformSmooth
public import SteklovLean.HalfSpaceConstantOutsideCompact
public import SteklovLean.HalfSpaceRellichCoordinates

@[expose] public section

/-! # Intrinsic Rellich for compact weak Green data
The constant is derived from the actual C¹ metric before any weak jet.
The full divergence source and the original first traces are retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Function MeasureTheory Filter
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRellichWeak
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceSmoothGreenWitness HalfSpaceProductGreen HalfSpaceRellichStress
open HalfSpaceWeakRellich HalfSpaceLocalFluxDivergence HalfSpaceRellichCoordinates
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryNormalizedCoefficient
open RiemannianBoundaryRellichCoefficient RiemannianRellichUniformSmooth
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e


local notation "μ" => volume.restrict upperHalfPlane

/-- The actual normalized coefficients are bounded without an immersion input. -/
theorem normalizedCoefficient_memLp_top (P : Patch I C) (i j : Fin 2) :
    MemLp (fun x ↦ normalizedCoefficient e C P x i j) ⊤ μ :=
  HalfSpaceConstantOutsideCompact.memLp_top (normalizedBuffer_compact e C P)
    (contDiffOn_normalizedCoefficient e C P i j).continuousOn
    (fun x hx hn ↦ congrFun (congrFun
      (normalizedCoefficient_eq_one_of_not_mem_normalizedBuffer e C P hx hn) i) j)

/-- All actual coefficient derivatives, including tangential derivatives,
are bounded for the full-source convergence. -/
theorem normalizedCoefficient_withinPartial_memLp_top
    (P : Patch I C) (i j r : Fin 2) :
    MemLp (withinPartial (fun x ↦ normalizedCoefficient e C P x i j) r) ⊤ μ :=
  HalfSpaceConstantOutsideCompact.withinPartial_memLp_top (normalizedBuffer_compact e C P)
    (contDiffOn_normalizedCoefficient e C P i j)
    (fun x hx hn ↦ congrFun (congrFun
      (normalizedCoefficient_eq_one_of_not_mem_normalizedBuffer e C P hx hn) i) j) r

/-- A uniform Rellich estimate for the true weak Green carrier. No smooth
approximation, limiting trace, source bound or weak estimate is assumed. -/
theorem exists_uniform_weak_estimate
    (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      (1 / 2 : ℝ) * (∫ t, G.firstTrace 1 t ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, G.firstTrace 0 t ^ 2) +
        C₁ * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
        ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H x ^ 2 ∂μ := by
  obtain ⟨C₀, hC₀, hs⟩ := exists_uniform_smooth_estimate e C P hcut herr hclose hsmall
  let A : Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
    fun i j x ↦ normalizedCoefficient e C P x i j
  have hA (i j) : MemLp (A i j) ⊤ μ := normalizedCoefficient_memLp_top e C P i j
  have hDA (i j) : MemLp (withinPartial (A i j) i) ⊤ μ :=
    normalizedCoefficient_withinPartial_memLp_top e C P i j i
  have hsmooth (v : CoordinatePlane → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
      (1 / 2 : ℝ) * (∫ t, smoothFirst v 1 (boundaryPoint t) ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, smoothFirst v 0 (boundaryPoint t) ^ 2) +
        (C₀ + 1) * ((∫ x, smoothFirst v 0 x ^ 2 ∂μ) + (∫ x, smoothFirst v 1 x ^ 2 ∂μ)) +
        1 * (∫ x, divergence A (smoothFirst v) (smoothSecond v) x ^ 2 ∂μ) := by
    let Q := smoothUpperGreenW22Data hv hc
    have hJ (i : Fin 2) : MemLp (smoothFirst v i) 2 μ := Q.first_memLp i
    let D := divergence A (smoothFirst v) (smoothSecond v)
    have hD : MemLp D 2 μ := divergence_memLp hA hDA Q.first_memLp Q.second_memLp
    have hpD : MemLp (D ∘ cle.symm) 2 (volume.restrict productUpperHalfPlane) :=
      hD.comp_measurePreserving measurePreserving_cle_symm_restrict_upper
    have hdiv : ∀ z ∈ productOpenUpperHalfPlane,
        ∑ i, rderiv (HalfSpaceDivergenceExpansion.flux
          (productCoefficient e C P) (v ∘ cle.symm) i) i z = (D ∘ cle.symm) z := by
      intro z hz
      exact divergence_comp_cle_symm (contDiffOn_normalizedCoefficient e C P) hv hz
    have hp := hs (v ∘ cle.symm) (D ∘ cle.symm)
      ((hv.of_le (by norm_num)).comp cle.symm.contDiff)
      (hc.comp_isClosedEmbedding cle.symm.toHomeomorph.isClosedEmbedding) hpD hdiv
    have hd (i : Fin 2) (z : ℝ × ℝ) :
        rderiv (v ∘ cle.symm) i z = smoothFirst v i (cle.symm z) :=
      rderiv_comp_cle_symm ((hv.differentiable (by simp)) _) i
    have hi (q : CoordinatePlane → ℝ) :
        (∫ z, q (cle.symm z) ∂(volume.restrict productUpperHalfPlane)) = ∫ x, q x ∂μ := by
      simpa only [productUpperHalfPlane, Measure.volume_eq_prod] using
        (integral_upper_eq_prod q).symm
    simp only [Function.comp_def] at hd hp
    simp only [hd, cle_symm_zero_snd] at hp
    rw [hi (fun x ↦ smoothFirst v 0 x ^ 2 + smoothFirst v 1 x ^ 2),
      hi (fun x ↦ smoothFirst v 0 x ^ 2 + D x ^ 2),
      integral_add (hJ 0).integrable_sq (hJ 1).integrable_sq,
      integral_add (hJ 0).integrable_sq hD.integrable_sq] at hp
    have ht : 0 ≤ ∫ x, smoothFirst v 1 x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    change _ ≤ _ + _ + 1 * (∫ x, D x ^ 2 ∂μ)
    nlinarith only [hp, ht]
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro f J H G K hK hz
  simpa only [one_mul] using
    boundary_estimate hA hDA (1 / 2) (3 / 2) (C₀ + 1) 1 hsmooth G hK hz

/-- Reverse intrinsic Rellich estimate for a genuine compact weak Green
carrier.  It bounds the normal trace by the tangential trace, bulk first
energy, and the actual divergence source. -/
theorem exists_uniform_weak_normal_estimate
    (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      (1 / 2 : ℝ) * (∫ t, G.firstTrace 0 t ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, G.firstTrace 1 t ^ 2) +
        C₁ * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
        ∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H x ^ 2 ∂μ := by
  obtain ⟨C₀, hC₀, hs⟩ :=
    exists_uniform_smooth_normal_estimate e C P hcut herr hclose hsmall
  let A : Fin 2 → Fin 2 → CoordinatePlane → ℝ :=
    fun i j x ↦ normalizedCoefficient e C P x i j
  have hA (i j) : MemLp (A i j) ⊤ μ := normalizedCoefficient_memLp_top e C P i j
  have hDA (i j) : MemLp (withinPartial (A i j) i) ⊤ μ :=
    normalizedCoefficient_withinPartial_memLp_top e C P i j i
  have hsmooth (v : CoordinatePlane → ℝ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
      (1 / 2 : ℝ) * (∫ t, smoothFirst v 0 (boundaryPoint t) ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, smoothFirst v 1 (boundaryPoint t) ^ 2) +
        (C₀ + 1) * ((∫ x, smoothFirst v 0 x ^ 2 ∂μ) + (∫ x, smoothFirst v 1 x ^ 2 ∂μ)) +
        1 * (∫ x, divergence A (smoothFirst v) (smoothSecond v) x ^ 2 ∂μ) := by
    let Q := smoothUpperGreenW22Data hv hc
    have hJ (i : Fin 2) : MemLp (smoothFirst v i) 2 μ := Q.first_memLp i
    let D := divergence A (smoothFirst v) (smoothSecond v)
    have hD : MemLp D 2 μ := divergence_memLp hA hDA Q.first_memLp Q.second_memLp
    have hpD : MemLp (D ∘ cle.symm) 2 (volume.restrict productUpperHalfPlane) :=
      hD.comp_measurePreserving measurePreserving_cle_symm_restrict_upper
    have hdiv : ∀ z ∈ productOpenUpperHalfPlane,
        ∑ i, rderiv (HalfSpaceDivergenceExpansion.flux
          (productCoefficient e C P) (v ∘ cle.symm) i) i z = (D ∘ cle.symm) z := by
      intro z hz
      exact divergence_comp_cle_symm (contDiffOn_normalizedCoefficient e C P) hv hz
    have hp := hs (v ∘ cle.symm) (D ∘ cle.symm)
      ((hv.of_le (by norm_num)).comp cle.symm.contDiff)
      (hc.comp_isClosedEmbedding cle.symm.toHomeomorph.isClosedEmbedding) hpD hdiv
    have hd (i : Fin 2) (z : ℝ × ℝ) :
        rderiv (v ∘ cle.symm) i z = smoothFirst v i (cle.symm z) :=
      rderiv_comp_cle_symm ((hv.differentiable (by simp)) _) i
    have hi (q : CoordinatePlane → ℝ) :
        (∫ z, q (cle.symm z) ∂(volume.restrict productUpperHalfPlane)) = ∫ x, q x ∂μ := by
      simpa only [productUpperHalfPlane, Measure.volume_eq_prod] using
        (integral_upper_eq_prod q).symm
    simp only [Function.comp_def] at hd hp
    simp only [hd, cle_symm_zero_snd] at hp
    rw [hi (fun x ↦ smoothFirst v 0 x ^ 2 + smoothFirst v 1 x ^ 2),
      hi (fun x ↦ smoothFirst v 0 x ^ 2 + D x ^ 2),
      integral_add (hJ 0).integrable_sq (hJ 1).integrable_sq,
      integral_add (hJ 0).integrable_sq hD.integrable_sq] at hp
    have ht : 0 ≤ ∫ x, smoothFirst v 1 x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    change _ ≤ _ + _ + 1 * (∫ x, D x ^ 2 ∂μ)
    nlinarith only [hp, ht]
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro f J H G K hK hz
  simpa only [one_mul] using
    boundary_normal_estimate hA hDA (1 / 2) (3 / 2) (C₀ + 1) 1 hsmooth G hK hz

/-- Source-free specialization of the reverse weak Rellich estimate.  Once
the localized Green divergence vanishes, only the tangential boundary energy
and the bulk first energy remain on the right. -/
theorem exists_uniform_weak_harmonic_normal_estimate
    (P : Patch I C)
    (hcut : ∀ z, P.cutoff z ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ z ∈ P.buffer, ∀ k l : Fin 2,
      ‖boundaryFluxMatrixAt e C P z k l - frozenBoundaryFluxMatrix e C P k l‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : CoordinatePlane → ℝ}
      {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ},
      (G : UpperGreenW22Data f J H) → ∀ {K : Set CoordinatePlane}, IsCompact K →
      (∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) →
      divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H
        =ᵐ[volume.restrict upperHalfPlane] (0 : CoordinatePlane → ℝ) →
      (1 / 2 : ℝ) * (∫ t, G.firstTrace 0 t ^ 2) ≤
        (3 / 2 : ℝ) * (∫ t, G.firstTrace 1 t ^ 2) +
        C₁ * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) := by
  obtain ⟨C₁, hC₁, hnormal⟩ :=
    exists_uniform_weak_normal_estimate e C P hcut herr hclose hsmall
  refine ⟨C₁, hC₁, ?_⟩
  intro f J H G K hK hz hdiv
  have h := hnormal G hK hz
  have hzero :
      (∫ x, divergence (fun i j x ↦ normalizedCoefficient e C P x i j) J H x ^ 2 ∂μ) = 0 := by
    rw [integral_congr_ae (hdiv.mono fun x hx ↦ congrArg (fun y : ℝ ↦ y ^ 2) hx)]
    simp
  rw [hzero, add_zero] at h
  exact h

end SteklovLean.RiemannianRellichWeak

/-- info: 'SteklovLean.RiemannianRellichWeak.exists_uniform_weak_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichWeak.exists_uniform_weak_estimate

/-- info: 'SteklovLean.RiemannianRellichWeak.exists_uniform_weak_normal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichWeak.exists_uniform_weak_normal_estimate

/-- info: 'SteklovLean.RiemannianRellichWeak.exists_uniform_weak_harmonic_normal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRellichWeak.exists_uniform_weak_harmonic_normal_estimate
