module

public import SteklovLean.ConformalNormalContinuationUniqueness

@[expose] public section

/-! Same-chart continuation independence for the actual original physical
normal phase. The common comparison rectangle is constructed, not supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric Manifold Module
open scoped Topology ContDiff
namespace SteklovLean.ConformalPhysicalContinuationUniqueness
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalRegionMetricReading
open ConformalExtendedGeodesic ConformalContinuationAgreement ConformalNormalContinuationUniqueness
open ConformalSmoothBoundaryInitialData FullChartBoundaryParameter FullChartAffineWeakJet
open ConformalSourceMetricExtension

/-- Two open continuation regions and two positive agreement radii admit a
common positive rectangle, including its seam and closed outer edges. -/
theorem exists_common_rectangle {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (h0U : (0,0) ∈ U) (h0V : (0,0) ∈ V) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r ≤ η ∧ Icc (-r) r ×ˢ Icc (-r) r ⊆ U ∩ V := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp ((hU.inter hV).mem_nhds ⟨h0U,h0V⟩)
  let r := min (ρ/2) (min ε η)
  have hr : 0 < r := lt_min (by positivity) (lt_min hε hη)
  have hrρ : r ≤ ρ/2 := min_le_left _ _
  refine ⟨r, hr, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro p hp
  apply hb
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [sub_zero, max_lt_iff]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

variable (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (g : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
         letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
         ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
           (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)) (centre : U)



variable (V : Set Plane) (hV : IsOpen V) (hneV : V.Nonempty)
    (gV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
          letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
          ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
            (fun p : V => TangentSpace 𝓘(ℝ, Plane) p)) (centreV : V)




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

/-- Any two continued normal variations built from the SAME original physical
chart and metric agree near its old-side seam. Only the construction witnesses
(metric coefficient agreement, actual ODE, initial phase) are required. -/
theorem exists_physical_variation_eq
    (hz : z ∈ (extChartAt I c).target) (h0U : (0,0) ∈ U) (h0V : (0,0) ∈ V)
    (A B C A' B' C' : Plane → ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hmetric : letI : ChartedSpace Plane U := regionChartedSpace U hU hne
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
      ∀ q : U, g.inner q = tensor A B C q.1)
    (hmetricV : letI : ChartedSpace Plane V := regionChartedSpace V hV hneV
      letI : IsManifold 𝓘(ℝ, Plane) ∞ V := regionIsManifold V hV hneV
      ∀ q : V, gV.inner q = tensor A' B' C' q.1)
    (hA : EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (hB : EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (hC : EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε))
    (hA' : EqOn A' (entry I b c z 0 0) (Icc (-η) 0 ×ˢ Icc (-η) η))
    (hB' : EqOn B' (fun p => -entry I b c z 0 1 p) (Icc (-η) 0 ×ˢ Icc (-η) η))
    (hC' : EqOn C' (entry I b c z 1 1) (Icc (-η) 0 ×ˢ Icc (-η) η))
    {α β : Plane → Plane × Plane} {Wα Wβ : Set Plane}
    (hWα : IsOpen Wα) (hWβ : IsOpen Wβ) (h0α : (0,0) ∈ Wα) (h0β : (0,0) ∈ Wβ)
    (hα : ContinuousOn α Wα) (hβ : ContinuousOn β Wβ)
    (hiα : ∀ θ, (0,θ) ∈ Wα → α (0,θ) = initialPhase e z c θ)
    (hiβ : ∀ θ, (0,θ) ∈ Wβ → β (0,θ) = initialPhase e z c θ)
    (hdα : ∀ p ∈ Wα, HasDerivAt (fun t => α (t,p.2))
      ((α p).2, -(regionConnection U hU hne g centre (α p).1 (α p).2 (α p).2)) p.1)
    (hdβ : ∀ p ∈ Wβ, HasDerivAt (fun t => β (t,p.2))
      ((β p).2, -(regionConnection V hV hneV gV centreV (β p).1 (β p).2 (β p).2)) p.1) :
    ∃ r : ℝ, 0 < r ∧ ∀ θ ∈ Ioo (-r) r, ∀ t ∈ Ioc (-r) 0, α (t,θ) = β (t,θ) := by
  obtain ⟨R, hR, hRε, hRη, hrect⟩ := exists_common_rectangle hU hV h0U h0V hε hη
  have hclosed : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro p hp
    exact ⟨⟨le_of_lt hp.1.1, hp.1.2.trans (le_of_lt hR)⟩,
      ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  have hSU : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ U := fun p hp => (hrect (hclosed hp)).1
  have hSV : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ V := fun p hp => (hrect (hclosed hp)).2
  have hεsub : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ Icc (-ε) 0 ×ˢ Icc (-ε) ε := by
    intro p hp
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hηsub : Ioc (-R) 0 ×ˢ Ioo (-R) R ⊆ Icc (-η) 0 ×ˢ Icc (-η) η := by
    intro p hp
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have heq : EqOn (regionTensor U hU hne g centre) (regionTensor V hV hneV gV centreV)
      (Ioc (-R) 0 ×ˢ Ioo (-R) R) := by
    intro p hp
    rw [regionTensor_eq_coefficients U hU hne g centre A B C hmetric (hSU hp),
      regionTensor_eq_coefficients V hV hneV gV centreV A' B' C' hmetricV (hSV hp)]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [tensor_apply, hA (hεsub hp), hB (hεsub hp), hC (hεsub hp),
      hA' (hηsub hp), hB' (hηsub hp), hC' (hηsub hp)]
  exact exists_normal_variation_eq U hU hne g centre V hV hneV gV centreV
    hR hSU hSV heq hWα hWβ h0α h0β hα hβ hiα hiβ (fun _ => rfl)
    (seamNormal_fst_pos e z c (zero_mem_parameterDomain e z c hz)) hdα hdβ

end SteklovLean.ConformalPhysicalContinuationUniqueness

/-- info: 'SteklovLean.ConformalPhysicalContinuationUniqueness.exists_common_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalContinuationUniqueness.exists_common_rectangle

/-- info: 'SteklovLean.ConformalPhysicalContinuationUniqueness.exists_physical_variation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalContinuationUniqueness.exists_physical_variation_eq
