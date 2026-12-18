module
public import SteklovLean.Palomar.Paper1.BridgeV2.CurveL2
public import SteklovLean.WeakLineLocalWitnessGluing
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

theorem isH1_iff_curve_weak (f : BoundaryL2 (boundaryMeasure G)) :
    V2.IsH1 (boundaryMeasure G) f ↔
      ∀ γ : OpenPartialHomeomorph ℝ (Boundary (M := M)), V2.RegularCurve γ →
        ∃ h : ℝ → ℝ, SteklovLean.WeakDeriv.HasWeakLineDerivAtOnLocallyL2
          volume (fun t ↦ f (γ t)) h 1 γ.source := by
  have integral_eq (γ : OpenPartialHomeomorph ℝ (Boundary (M := M)))
      (a b : ℝ → ℝ) (hb : tsupport b ⊆ γ.source) :
      (∫ t in γ.source, a t * b t) = ∫ t, a t * b t :=
    SteklovLean.WeakDeriv.integral_restrict_eq_integral_of_tsupport_subset γ.open_source.measurableSet
      (tsupport_mul_subset_right.trans hb)
  constructor
  · intro H γ hγ
    obtain ⟨h,hh,hw⟩ := H γ hγ
    refine ⟨h,?_,fun K hK hKS ↦ ⟨boundaryLp_pullback_memLp G f γ hγ hK hKS,hh K hK hKS⟩⟩
    intro φ hφ hc hs
    have hw' := hw φ hφ hc hs
    rw [integral_eq γ _ _ (tsupport_deriv_subset.trans hs),integral_eq γ _ _ hs] at hw'
    simpa only [fderiv_apply_one_eq_deriv] using hw'
  · intro H γ hγ
    obtain ⟨h,hh⟩ := H γ hγ
    refine ⟨h,fun K hK hKS ↦ (hh.2 K hK hKS).2,?_⟩
    intro φ hφ hc hs
    rw [integral_eq γ _ _ (tsupport_deriv_subset.trans hs),integral_eq γ _ _ hs]
    simpa only [fderiv_apply_one_eq_deriv] using hh.1 φ hφ hc hs
end Palomar.Paper1.BridgeV2
