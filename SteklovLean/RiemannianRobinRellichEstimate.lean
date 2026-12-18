module

public import SteklovLean.RiemannianNormalizedRobinConormal
public import SteklovLean.BoundaryMatrixFirstMass
public import SteklovLean.RiemannianRellichSourceNorm
public import SteklovLean.OriginalRobinRellichSource

@[expose] public section

/-! # Intrinsic Rellich applied to the actual Robin cutoff witness
The source, both first masses and both boundary derivatives all belong to
the same genuine Green witness extracted from the existing `Controlled`.
No Hessian norm or weak Rellich estimate is required on the right.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators Matrix ENNReal
namespace SteklovLean.RiemannianRobinRellichEstimate
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceGreenMultiplier
open HalfSpaceLocalFluxDivergence AffineHaarWeakTransport
open RiemannianBoundaryFrozenNormalizer RiemannianBoundaryGreenTransport
open RiemannianNormalizedRobinConormal RiemannianRellichSourceNorm
open OriginalRobinRellichSource (Controlled)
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

/-- A bound for the first traces of the actual nested Green data. This
records a proved output, retaining the original scalar/first fields, ordered
second fields, support, value reading and corrected physical conormal. -/
def BoundaryFirstBound (P : Patch I C) (v : CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (u R : ℝ → ℝ)
    (χ a : CoordinatePlane → ℝ) (B : ℝ) : Prop :=
  ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
    let v₀ := fun x ↦ χ x * v x
    let J₀ := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
    let H₀ := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
      (coordinateAxis i) (coordinateAxis j)
    ∃ Q : UpperGreenW22Data (mulValue a v₀) (mulFirst a v₀ J₀) (mulSecond a v₀ J₀ H₀),
      tsupport (mulValue a v₀) ⊆ tsupport a ∧
      (∀ i, tsupport (mulFirst a v₀ J₀ i) ⊆ tsupport a) ∧
      (∀ i j, tsupport (mulSecond a v₀ J₀ H₀ i j) ⊆ tsupport a) ∧
      (Q.valueTrace =ᵐ[volume] fun t ↦ a (boundaryPoint t) * u t) ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        -(∑ j, physicalRow e C P j t * Q.firstTrace j t) = correctedDatum e C P a u R t) ∧
      (∀ i, MemLp (normalizedUpperFirst e C P (mulFirst a v₀ J₀) i) 2 μ) ∧
      MemLp (source e C P (mulFirst a v₀ J₀) (mulSecond a v₀ J₀ H₀)) 2 μ ∧
      (∫ t, normalizedFirstTrace e C P Q 0 t ^ 2) +
        (∫ t, normalizedFirstTrace e C P Q 1 t ^ 2) ≤ B

/-- Enlarge the numeric bound without changing any witness or trace. -/
theorem BoundaryFirstBound.mono (P : Patch I C) (v : CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (u R : ℝ → ℝ) (χ a : CoordinatePlane → ℝ)
    {B B' : ℝ} (h : BoundaryFirstBound e C P v J u R χ a B) (hB : B ≤ B') :
    BoundaryFirstBound e C P v J u R χ a B' := by
  obtain ⟨H, Q, hf, hJ, hH, hv, hflux, hm, hD, hb⟩ := h
  exact ⟨H, Q, hf, hJ, hH, hv, hflux, hm, hD, hb.trans hB⟩

/-- Constants are fixed by the geometry, the inner cutoff and its already
proved source constant, before the outer cutoff, fields, or boundary data.
The full source and Green witnesses are supplied by the existing construction. -/
theorem exists_uniform_estimate (P : Patch I C)
    (hcut : ∀ y, P.cutoff y ∈ Icc (0 : ℝ) 1) {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ y ∈ P.buffer, ∀ i j : Fin 2,
      ‖boundaryFluxMatrixAt e C P y i j - frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (frozenBoundaryFluxMatrix e C P) * err) ≤ 1 / 2)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hplateau : ∀ x ∈ tsupport a,
      P.cutoff ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ Cbulk : ℝ, 0 ≤ Cbulk ∧ ∀ (χ : CoordinatePlane → ℝ),
      (∀ x ∈ tsupport a, χ =ᶠ[𝓝 x] fun _ ↦ 1) →
      ∀ (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ) (u R : ℝ → ℝ),
      Controlled v J u R (physicalRow e C P) (outerCoefficient e C P χ) χ a C₀ →
      MemLp (correctedDatum e C P a u R) 2 volume ∧
      BoundaryFirstBound e C P v J u R χ a
        (64 * (datumFactor e C P * (∫ t, correctedDatum e C P a u R t ^ 2) +
          Cbulk * ((∫ x in tsupport a, v x ^ 2 ∂μ) + ∑ i, ∫ x in tsupport a, J i x ^ 2 ∂μ))) := by
  obtain ⟨C₁, hC₁, hRellich⟩ := RiemannianNormalizedRobinConormal.exists_uniform_estimate
    e C P hcut herr hclose hsmall
  obtain ⟨C₂, hC₂, hfirst⟩ := BoundaryMatrixFirstMass.exists_cutoff_bound_upper
    (frozenBoundaryFluxMatrix e C P) (frozenBoundaryFluxMatrix_zero_zero_pos e C P) a ha hac
  refine ⟨C₁ * C₂ + factor e C P * C₀,
    add_nonneg (mul_nonneg hC₁ hC₂) (mul_nonneg (factor_pos e C P).le hC₀), ?_⟩
  intro χ hχ v J u R hcontrolled
  obtain ⟨H, Q, hsf, hsJ, hsH, hvalue, hflux, hv, hJ, hD, hsource⟩ := hcontrolled
  have hχval : ∀ x ∈ tsupport a, χ x = 1 := fun x hx ↦ (hχ x hx).eq_of_nhds
  obtain ⟨hdatum, hboundary⟩ := hRellich a hac hplateau Q hsf hsJ hsH u R hflux
  obtain ⟨hfirstL, hfirstB⟩ := hfirst χ hχ v J hv hJ
  obtain ⟨hsourceL, hsourceB⟩ := cutoff_source_bound e C P χ a ha hχval hplateau
    _ _ _ hD hsource
  refine ⟨hdatum, H, Q, hsf, hsJ, hsH, hvalue, hflux, hfirstL, hsourceL, hboundary.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Fin.sum_univ_two] at hfirstB ⊢
  have hm := mul_le_mul_of_nonneg_left hfirstB hC₁
  change _ + _ + (∫ x, source e C P _ _ x ^ 2 ∂μ) ≤ _
  simp only [Fin.sum_univ_two, normalizedUpperFirst] at hsourceB hm ⊢
  nlinarith only [hm, hsourceB]

end SteklovLean.RiemannianRobinRellichEstimate

/-- info: 'SteklovLean.RiemannianRobinRellichEstimate.BoundaryFirstBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichEstimate.BoundaryFirstBound.mono

/-- info: 'SteklovLean.RiemannianRobinRellichEstimate.exists_uniform_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinRellichEstimate.exists_uniform_estimate
