module

public import SteklovLean.ConformalOriginalNormalDerivative
public import SteklovLean.ConformalOriginalNormalInverse

@[expose] public section

/-! Local one-sided Fermi form on the ORIGINAL manifold, including the
actual within-domain manifold derivative at the boundary seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSourceFermiWitness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor
open ConformalPhysicalNormalForm ConformalPhysicalOldSide
open ConformalOriginalNormalMap ConformalOriginalNormalDerivative
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

variable (z : E) (c : M)

/-- Extract source Fermi coordinates from a specified normal-form witness,
retaining the exact generating flow instead of choosing another one. -/
theorem from_normal_form
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I))
    (ε : ℝ) (A B C : Plane → ℝ) (hε : 0 < ε)
    (hA : EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (hC : EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (W : Set Plane) (β : Plane → Plane × Plane) (φ : OpenPartialHomeomorph Plane Plane)
    (R : ℝ) (a : Plane → ℝ)
    (h0W : (0,0) ∈ W) (hβ : ContDiffOn ℝ ∞ β W)
    (hinit : ∀ θ, (0,θ) ∈ W → β (0,θ) = initialPhase e z c θ)
    (hder : ∀ p ∈ W, HasDerivAt (fun s => (β (s,p.2)).1) (β p).2 p.1)
    (hφ : (φ : Plane → Plane) = fun p => (β p).1)
    (hφ0 : (0,0) ∈ φ.source) (hsub : φ.source ⊆ W)
    (hf : ContDiffOn ℝ ∞ φ φ.source) (hi : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hR : 0 < R) (ha : ContDiffOn ℝ ∞ a φ.source)
    (hapos : ∀ p ∈ φ.source, 0 < a p)
    (hform : ∀ p ∈ Ioo (-R) R ×ˢ Ioo (-R) R, ∀ v w : Plane,
      tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) =
        v.1*w.1 + a p*v.2*w.2) :
    ∃ (r : ℝ) (F : Plane → M) (G : M → Plane),
      (∀ p, F p = (extChartAt I c).symm (reflectedPoint b z (β p).1)) ∧
      0 < r ∧ ContDiffOn ℝ ∞ a (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ Ioo (-r) r ×ˢ Ioo (-r) r, 0 < a p) ∧
      ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      InjOn F (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∧
      (∀ θ ∈ Ioo (-r) r, F (0, θ) = physicalPoint e z c θ) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, F p ∈ (chartAt (EuclideanHalfSpace 2) c).source) ∧
      F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r) ∈ 𝓝 ((extChartAt I c).symm z) ∧
      ContMDiffOn I 𝓘(ℝ, Plane) ∞ G (F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r)) ∧
      (∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, G (F p) = p) ∧
      (∀ q ∈ F '' (Ioc (-r) 0 ×ˢ Ioo (-r) r), F (G q) = q) ∧
      ∀ p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r, ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p v)
          (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-r) 0 ×ˢ Ioo (-r) r) p w) =
          v.1*w.1 + a p*v.2*w.2 := by
  obtain ⟨δ, hδ, hδrect, hside⟩ := exists_source_target_rectangle e z c hz hboundary
    φ.open_source hφ0 (hβ.continuousOn.mono hsub)
    (fun θ hθ => hinit θ (hsub hθ)) (fun p hp => hder p (hsub hp)) hε
  have hv : 0 < (β (0,0)).2.1 := by
    rw [hinit 0 h0W]
    exact seamNormal_fst_pos e z c (zero_mem_parameterDomain e z c hz)
  have hseam : ∀ θ, (0,θ) ∈ φ.source → (β (0,θ)).1 = (0,θ) := by
    intro θ hθ
    rw [hinit θ (hsub hθ)]
    rfl
  obtain ⟨ρ, hρ, hρrect, hsign⟩ := NormalFlowSideEquivalence.exists_side_equivalence_rectangle
    φ.open_source hφ0 (hβ.continuousOn.mono hsub) hseam hv
    (fun p hp => (hder p (hsub hp)).fst) (by norm_num : (0 : ℝ) < 1)
  let r := min (min R δ) ρ
  have hr : 0 < r := lt_min (lt_min hR hδ) hρ
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hrρ : r ≤ ρ := min_le_right _ _
  have hbig : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ Ioo (-R) R ×ˢ Ioo (-R) R := by
    intro p hp
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hsmall : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ Ioo (-δ) δ ×ˢ Ioo (-δ) δ := by
    intro p hp
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hsrc : Ioo (-r) r ×ˢ Ioo (-r) r ⊆ φ.source := fun p hp => hδrect (hsmall hp)
  have hhalf : Ioc (-r) 0 ×ˢ Ioo (-r) r ⊆ Ioo (-r) r ×ˢ Ioo (-r) r := by
    intro p hp
    exact ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hr⟩, hp.2⟩
  have htarget : MapsTo (fun p => reflectedPoint b z (φ p))
      (Ioc (-r) 0 ×ˢ Ioo (-r) r) (extChartAt I c).target := by
    intro p hp
    have hh := hsmall (hhalf hp)
    have ht := (hside p.1 hh.1 p.2 hh.2 hp.1.2).2
    simpa only [hφ, Prod.eta] using ht
  refine ⟨r, sourceMap I b c z φ,
    ConformalOriginalNormalInverse.sourceInverse e z c φ,
    (fun p => by simp only [sourceMap, hφ]), hr, ha.mono hsrc,
    fun p hp => hapos p (hsrc hp),
    sourceMap_smooth I b c z φ htarget (hf.mono (hhalf.trans hsrc)),
    sourceMap_injOn I b c z φ htarget (φ.injOn.mono (hhalf.trans hsrc)), ?_,
    fun p hp => sourceMap_mem_source I b c z φ (htarget hp), ?_, ?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have hp : ((0, θ) : Plane) ∈ φ.source := hsrc ⟨⟨by linarith, hr⟩, hθ⟩
    have he : φ (0, θ) = (0, θ) := by
      rw [hφ]
      change (β (0, θ)).1 = (0, θ)
      rw [hinit θ (hsub hp)]
      rfl
    simp only [sourceMap, he, reflectedPoint, zero_smul, sub_zero, physicalPoint, linePoint]
  · apply ConformalPhysicalNeighborhood.normal_rectangle_image_mem_nhds e z c hz hboundary φ hr hsrc
    · intro p hp
      have hpρ : p ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ := by
        constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      simpa only [hφ, Prod.eta] using (hsign p.1 hpρ.1 p.2 hpρ.2).2
    · rw [hφ]
      exact hseam 0 hφ0
  · exact ConformalOriginalNormalInverse.sourceInverse_smooth_on_image e z c φ
      (hhalf.trans hsrc) htarget hi
  · intro p hp
    exact ConformalOriginalNormalInverse.sourceInverse_forward e z c φ
      (hsrc (hhalf hp)) (htarget hp)
  · rintro q ⟨p, hp, rfl⟩
    have he := ConformalOriginalNormalInverse.sourceInverse_forward e z c φ
      (hsrc (hhalf hp)) (htarget hp)
    change sourceMap I b c z φ
      (ConformalOriginalNormalInverse.sourceInverse e z c φ
        ((extChartAt I c).symm (reflectedPoint b z (φ p)))) = sourceMap I b c z φ p
    rw [he]
  · intro p hp v w
    have hh := hsmall (hhalf hp)
    have hold : φ p ∈ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
      simpa only [hφ, Prod.eta] using (hside p.1 hh.1 p.2 hh.2 hp.1.2).1
    rw [source_metric_pullback_old_rectangle I b c z φ r htarget hp
      ((hf.contDiffAt (φ.open_source.mem_nhds (hsrc (hhalf hp)))).differentiableAt (by simp))
      A B C (hA hold) (hB hold) (hC hold)]
    exact hform p (hbig (hhalf hp)) v w

end SteklovLean.ConformalSourceFermiWitness

/-- info: 'SteklovLean.ConformalSourceFermiWitness.from_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSourceFermiWitness.from_normal_form
