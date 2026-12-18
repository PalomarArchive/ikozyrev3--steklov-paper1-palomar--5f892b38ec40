module

public import SteklovLean.BeltramiPositiveClassicalScalar
public import SteklovLean.ComplexPlaneWeakMatrixTransport
public import SteklovLean.WeakC1GradientTests

@[expose] public section

/-! SAME C1 primitive representative satisfies the TRUE original variable matrix tests. -/
noncomputable section
open MeasureTheory Filter Set TemperedDistribution
open scoped SchwartzMap ContDiff BigOperators
namespace SteklovLean.BeltramiC1MatrixEquation
open BeltramiL2Resolvent BeltramiTemperedPrimitive BeltramiDistributionCompatibility
open ComplexPlaneWeakMatrixTransport

/-- Actual classical directional gradient slots of SAME scalar are the original
weak fields almost everywhere on the exact open cutoff plateau. -/
theorem gradient_eq (h : PlaneL2) (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2) {U : Set ℂ}
    (hU : IsOpen U) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)=Lp.toTemperedDistribution w)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hae : (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u) :
    ∀ i : Fin 2, BeltramiWeakMetricFlux.realField h i =ᵐ[volume.restrict U]
      (fun z ↦ fderiv ℝ u z (complexDirection i)) := by
  obtain ⟨h0,hI⟩ := TemperedLocalWeakScalar.potential_real_weak h χ w U hχ hw
  intro i
  fin_cases i
  · exact SmoothRepresentativeWeakGradient.identify hU hu.contDiffOn h0 (ae_restrict_of_ae hae)
  · exact SmoothRepresentativeWeakGradient.identify hU hu.contDiffOn hI (ae_restrict_of_ae hae)

/-- True compact-test matrix PDE for SAME classical scalar. The coefficient
is literal A; gradient replacement uses proved weak uniqueness only on U. -/
theorem weak_equation (m : ℂ → ℂ) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z)))
    (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2) {U : Set ℂ}
    (hU : IsOpen U) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)=Lp.toTemperedDistribution w)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hae : (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (hp : ∀ z ∈ U,(A z).PosDef) (hs : ∀ z ∈ U,A z 1 0=A z 0 1)
    (hd : ∀ z ∈ U,(A z).det=1) (hm : ∀ z ∈ U,m z=DetOneBeltrami.mu (A z)) :
    ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun z ↦ ∑ i : Fin 2,
        (∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j))*fderiv ℝ φ z (complexDirection i)) ∧
      (∫ z : ℂ,∑ i : Fin 2,
        (∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j))*fderiv ℝ φ z (complexDirection i))=0 := by
  have hg (i : Fin 2) : ∀ᵐ z ∂volume,z ∈ U →
      BeltramiWeakMetricFlux.realField h i z=fderiv ℝ u z (complexDirection i) :=
    (ae_restrict_iff' hU.measurableSet).mp (gradient_eq h χ w hU hχ hw hu hae i)
  have hG : ∀ᵐ z ∂volume,z ∈ U → ∀ i : Fin 2,
      BeltramiWeakMetricFlux.realField h i z=fderiv ℝ u z (complexDirection i) := by
    filter_upwards [hg 0,hg 1] with z h0 h1 hz i
    fin_cases i
    · exact h0 hz
    · exact h1 hz
  intro φ hφ hc ht
  let Φ : 𝓢(ℂ,ℝ) := hc.toSchwartzMap hφ
  have H := BeltramiWeakMetricFlux.weak_divergence m h he A U hp hs hd hm Φ hc ht
  have hi (i : Fin 2) : Integrable (fun z : ℂ ↦ BeltramiWeakMetricFlux.flux A h i z *
      fderiv ℝ φ z (complexDirection i)) := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using! H.1 i
  have hz : (∑ i : Fin 2,∫ z : ℂ,BeltramiWeakMetricFlux.flux A h i z *
      fderiv ℝ φ z (complexDirection i))=0 := by
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using! H.2
  have hsum : Integrable (fun z : ℂ ↦ ∑ i : Fin 2,BeltramiWeakMetricFlux.flux A h i z *
      fderiv ℝ φ z (complexDirection i)) := integrable_finsetSum _ (fun i _ ↦ hi i)
  have hzero : (∫ z : ℂ,∑ i : Fin 2,BeltramiWeakMetricFlux.flux A h i z *
      fderiv ℝ φ z (complexDirection i))=0 :=
    (integral_finsetSum _ (fun i _ ↦ hi i)).trans hz
  have heq : (fun z : ℂ ↦ ∑ i : Fin 2,BeltramiWeakMetricFlux.flux A h i z *
      fderiv ℝ φ z (complexDirection i)) =ᵐ[volume]
    (fun z : ℂ ↦ ∑ i : Fin 2,
      (∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j))*fderiv ℝ φ z (complexDirection i)) := by
    filter_upwards [hG] with z hz
    by_cases hzin : z ∈ U
    · simp only [BeltramiWeakMetricFlux.flux,hz hzin]
    · have hdφ : fderiv ℝ φ z=0 := fderiv_of_notMem_tsupport ℝ (fun hs ↦ hzin (ht hs))
      simp only [hdφ,zero_apply,mul_zero,Finset.sum_const_zero]
  exact ⟨hsum.congr heq,(integral_congr_ae heq).symm.trans hzero⟩
/-- Extend the actual SAME variable-matrix equation to compact C1 tests by
proved smooth test approximation and TRUE compact-local L2 flux control. -/
theorem weak_equation_c1 (m : ℂ → ℂ) (h : PlaneL2)
    (he : (h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z)))
    (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2) {U : Set ℂ}
    (hU : IsOpen U) (hχ : ∀ z ∈ U,χ z=1)
    (hw : smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)=Lp.toTemperedDistribution w)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hae : (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (ha : ∀ i j,ContinuousOn (fun z ↦ A z i j) U)
    (hp : ∀ z ∈ U,(A z).PosDef) (hs : ∀ z ∈ U,A z 1 0=A z 0 1)
    (hd : ∀ z ∈ U,(A z).det=1) (hm : ∀ z ∈ U,m z=DetOneBeltrami.mu (A z)) :
    ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun z ↦ ∑ i : Fin 2,
        (∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j))*fderiv ℝ φ z (complexDirection i)) ∧
      (∫ z : ℂ,∑ i : Fin 2,
        (∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j))*fderiv ℝ φ z (complexDirection i))=0 := by
  let F : Fin 2 → ℂ → ℝ := fun i z ↦ ∑ j : Fin 2,A z i j*fderiv ℝ u z (complexDirection j)
  have hD (j : Fin 2) : Continuous (fun z : ℂ ↦ fderiv ℝ u z (complexDirection j)) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF (i : Fin 2) : ContinuousOn (F i) U :=
    continuousOn_finsetSum _ (fun j _ ↦ (ha i j).mul (hD j).continuousOn)
  have hL2 : ∀ K : Set ℂ,IsCompact K → K ⊆ U → ∀ i,MemLp (F i) 2 (volume.restrict K) := by
    intro K hK hKU i
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn ((hF i).mono hKU)
    exact MemLp.of_bound (((hF i).mono hKU).aemeasurable hK.measurableSet).aestronglyMeasurable B
      ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ hB z hz)
  intro φ hφ hc ht
  have H := WeakC1GradientTests.divergence_identity hU hL2
    (ρ := fun _ : ℂ ↦ (0:ℝ)) (v := complexDirection) (fun _ _ _ ↦ MemLp.zero)
    (by
      intro ψ hψ hψc hψU
      simpa only [F,zero_mul,integral_zero] using
        (weak_equation m h he χ w hU hχ hw hu hae A hp hs hd hm ψ hψ hψc hψU).2)
    hφ hc ht
  exact ⟨H.1,by simpa only [zero_mul,integral_zero] using H.2.2⟩

end SteklovLean.BeltramiC1MatrixEquation
/-- info: 'SteklovLean.BeltramiC1MatrixEquation.gradient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiC1MatrixEquation.gradient_eq
/-- info: 'SteklovLean.BeltramiC1MatrixEquation.weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiC1MatrixEquation.weak_equation

/-- info: 'SteklovLean.BeltramiC1MatrixEquation.weak_equation_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiC1MatrixEquation.weak_equation_c1
