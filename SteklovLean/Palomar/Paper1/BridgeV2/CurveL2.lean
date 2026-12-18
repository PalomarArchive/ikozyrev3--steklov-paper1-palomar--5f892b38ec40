module
public import SteklovLean.Palomar.Paper1.BridgeV2.CurveSpeed
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem boundaryLp_pullback_memLp (f : BoundaryL2 (boundaryMeasure G))
    (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) (hγ : V2.RegularCurve γ)
    {K : Set ℝ} (hK : IsCompact K) (hKS : K ⊆ γ.source) :
    MemLp (fun t ↦ f (γ t)) 2 (volume.restrict K) := by
  let η := boundaryParameterMeasure G γ γ.source
  have hm : AEMeasurable γ η := parameterMeasure_aemeasurable G γ
  have hη : MemLp (fun t ↦ f (γ t)) 2 η := by
    have hfmap : MemLp f 2 (Measure.map γ η) := by
      change MemLp f 2 (Measure.map γ ((volume.restrict γ.source).withDensity (fun t ↦ ENNReal.ofReal (V2.speed G γ t))))
      rw [← boundaryMeasure_isLength G γ hγ]
      exact (Lp.memLp f).restrict γ.target
    exact hfmap.comp_of_map hm
  obtain ⟨a,ha,hlower⟩ := hK.exists_forall_le' ((speed_continuousOn G γ hγ).mono hKS)
    (fun t ht ↦ speed_pos G γ hγ (hKS ht))
  let J : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (V2.speed G γ t)
  have hμ : ENNReal.ofReal a • volume.restrict K ≤ (volume.restrict K).withDensity J := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact ENNReal.ofReal_le_ofReal (hlower t ht)
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hb : volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ • (volume.restrict K).withDensity J := by
    apply Measure.le_iff.mpr
    intro A hA
    have H := hμ A
    rw [Measure.smul_apply,smul_eq_mul] at H ⊢
    calc
      _ = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * (volume.restrict K) A) := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top,one_mul]
      _ ≤ _ := by gcongr
  have hh := hη.restrict K
  have he : η.restrict K = (volume.restrict K).withDensity J := by
    dsimp only [η,boundaryParameterMeasure,J]
    rw [restrict_withDensity',Measure.restrict_restrict' γ.open_source.measurableSet,
      inter_eq_left.mpr hKS]
  rw [he] at hh
  exact hh.of_measure_le_smul (ENNReal.inv_ne_top.mpr ha0) hb
end Palomar.Paper1.BridgeV2
