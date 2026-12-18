module

public import SteklovLean.RiemannianSmallBeltramiSolution
public import SteklovLean.RiemannianPositiveDilation
public import SteklovLean.BeltramiPositiveClassicalScalar
public import SteklovLean.BeltramiL2Resolvent
public import SteklovLean.BeltramiDistributionCompatibility
public import SteklovLean.BeltramiTemperedPrimitive
public import SteklovLean.BeltramiLocalH1Potential
public import SteklovLean.RiemannianBeltramiCoefficient
public import SteklovLean.BasisPairJacobian
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module MeasureTheory Filter
open scoped ContDiff Topology SchwartzMap LineDeriv BoundedContinuousFunction
namespace SteklovLean.RiemannianNoncriticalScalar
open ClosableManifold RiemannianBeltramiCoefficient BeltramiL2Resolvent
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (b : Basis (Fin 2) ℝ E) (c : M)



open RiemannianSmallBeltramiSolution TemperedDistribution

/-- ORIGINAL arbitrary metric constructs a TRUE C1 scalar with nonzero
classical differential on an actual rescaled chart neighborhood. No
noncriticality/derivative-field premise is supplied as geometric data. -/
theorem exists_noncritical_scalar {x : E} (hx : x ∈ ClosableManifold.chartU I c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (h00 : RiemannianHarmonicConformalChart.coefficient I b c x 0 0 ≠ 0)
      (t : ℝ) (m : 𝓢(ℂ,ℂ)) (h : PlaneL2) (g : ℂ →ᵇ ℂ) (U : Set ℂ)
      (χ : 𝓢(ℂ,ℂ)) (w : PlaneL2) (u : ℂ → ℝ),
      0 < t ∧ t < ρ ∧ HasCompactSupport (m : ℂ → ℂ) ∧
      BeltramiH2Multiplication.bound m < 1 ∧
      MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume ∧
      ((h : ℂ → ℂ) =ᵐ[volume] (fun z ↦ m z*(1+beurling h z))) ∧
      IsOpen U ∧ (0:ℂ) ∈ U ∧
      (∀ z ∈ U, x+(normalizer I b c x h00).symm (t • z) ∈ ClosableManifold.chartU I c) ∧
      (∀ z ∈ U, m z=DetOneBeltrami.mu
        (FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c)
          x (x+(normalizer I b c x h00).symm (t • z)))) ∧
      HasCompactSupport (χ : ℂ → ℂ) ∧ (∀ z ∈ U,χ z=1) ∧
      smulLeftCLM ℂ (χ : ℂ → ℂ) (BeltramiTemperedPrimitive.primitive h) = Lp.toTemperedDistribution w ∧
      ContDiff ℝ 1 u ∧ (fun z : ℂ ↦ z.re+(w z).re) =ᵐ[volume] u ∧
      (∀ z ∈ U,fderiv ℝ u z (1:ℂ)=1+(g z).re) ∧
      (∀ z ∈ U,0<fderiv ℝ u z (1:ℂ)) ∧ (∀ z ∈ U,fderiv ℝ u z ≠ 0) := by
  obtain ⟨h00,t,m,h,g,ht,htρ,hmc,hbound,hsmall,hmatch,hh,hsolve,hrep,hpos,hu⟩ :=
    RiemannianPositiveDilation.exists_positive_solution I b c hx hρ
  let L := normalizer I b c x h00
  let P : ℂ → E := fun z ↦ x+L.symm (t • z)
  have hP : Continuous P := by unfold P; fun_prop
  have hO : IsOpen (P ⁻¹' ClosableManifold.chartU I c) :=
    (ClosableManifold.isOpen_chartU I c).preimage hP
  have hxO : (0:ℂ) ∈ P ⁻¹' ClosableManifold.chartU I c := by simpa [P] using hx
  have hn : {z : ℂ | m z=DetOneBeltrami.mu
      (FrozenSmallBeltrami.normalized (RiemannianHarmonicConformalChart.coefficient I b c) x (P z))} ∩
      P ⁻¹' ClosableManifold.chartU I c ∈ 𝓝 (0:ℂ) :=
    inter_mem hmatch (hO.mem_nhds hxO)
  obtain ⟨V,hV,hVo,h0V⟩ := mem_nhds_iff.mp hn
  obtain ⟨η,hη,hηc,hηV,hηone,hηrange⟩ :=
    ConformalMetricPatching.exists_contDiff_cutoff_one_on_compact_subset_open_Icc
      (isCompact_singleton (x := (0:ℂ))) hVo (singleton_subset_iff.mpr h0V)
  have hηC : HasCompactSupport (fun z : ℂ ↦ (η z : ℂ)) :=
    hηc.comp_left (g := (Complex.ofReal : ℝ → ℂ)) (by simp)
  have hηCs : ContDiff ℝ ∞ (fun z : ℂ ↦ (η z : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  let χ : 𝓢(ℂ,ℂ) := hηC.toSchwartzMap hηCs
  have hχc : HasCompactSupport (χ : ℂ → ℂ) := hηC
  have hnu : {z : ℂ | η z=1} ∩ V ∈ 𝓝 (0:ℂ) := by
    have he : ∀ᶠ z : ℂ in 𝓝 0,η z=1 := by simpa only [nhdsSet_singleton] using hηone
    exact inter_mem he (hVo.mem_nhds h0V)
  obtain ⟨U,hU,hUo,h0U⟩ := mem_nhds_iff.mp hnu
  have hUV : U ⊆ V := fun z hz ↦ (hU hz).2
  have hχU : ∀ z ∈ U,χ z=1 := by
    intro z hz
    change (η z : ℂ)=1
    rw [(hU hz).1]
    rfl
  obtain ⟨w,u,hw,huC,haeu,hdu,hdupos,hduNe⟩ :=
    BeltramiPositiveClassicalScalar.exists_positive_scalar h hh g hrep hpos χ hχc hUo hχU
  exact ⟨h00,t,m,h,g,U,χ,w,u,ht,htρ,hmc,hbound,hh,hsolve,hUo,h0U,
    (fun z hz ↦ (hV (hUV hz)).2),(fun z hz ↦ (hV (hUV hz)).1),hχc,hχU,hw,
    huC,haeu,hdu,hdupos,hduNe⟩
end SteklovLean.RiemannianNoncriticalScalar
/-- info: 'SteklovLean.RiemannianNoncriticalScalar.exists_noncritical_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianNoncriticalScalar.exists_noncritical_scalar
