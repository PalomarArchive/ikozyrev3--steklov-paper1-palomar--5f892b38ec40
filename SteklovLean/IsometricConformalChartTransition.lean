module

public import SteklovLean.TransferredPunctureMetric
public import SteklovLean.ConformalAttachedIntrinsicCharts
public import SteklovLean.ConnectedConformalOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle Filter Module
open scoped ContDiff Topology
namespace SteklovLean.IsometricConformalChartTransition
variable {E H M E' H' Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace Z] (J : ModelWithCorners ℝ E' H') [ChartedSpace H' Z] [IsManifold J ∞ Z]
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (G : ContMDiffRiemannianMetric J ∞ E' (TangentSpace J : Z → Type _))
  (j : M → Z) (hj : ContMDiff I J ∞ j)
  (hm : ∀ x, SmoothRiemannianMetricPullback.metricPullbackInner G j x = g.inner x)
  (p : OpenPartialHomeomorph M ℂ) (P : OpenPartialHomeomorph Z ℂ)
  (hp : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
  (hP : ContMDiffOn J 𝓘(ℝ,ℂ) ∞ P P.source)
  (hPi : ContMDiffOn 𝓘(ℝ,ℂ) J ∞ P.symm P.target)
  (kp kP : ℂ → ℝ)
  (hkp : ∀ z ∈ p.target, 0 < kp z) (hkP : ∀ z ∈ P.target, 0 < kP z)
  (hpm : ∀ z ∈ p.target, ∀ ξ η : ℂ,
    g.inner (p.symm z) (mfderiv 𝓘(ℝ,ℂ) I p.symm z ξ)
      (mfderiv 𝓘(ℝ,ℂ) I p.symm z η) = kp z * inner ℝ ξ η)
  (hPm : ∀ z ∈ P.target, ∀ ξ η : ℂ,
    G.inner (P.symm z) (mfderiv 𝓘(ℝ,ℂ) J P.symm z ξ)
      (mfderiv 𝓘(ℝ,ℂ) J P.symm z η) = kP z * inner ℝ ξ η)

include hP hPi hkP hPm in
/-- True forward coordinate metric identity for the explicit target metric. -/
theorem forward {x : Z} (hx : x ∈ P.source) (v w : TangentSpace J x) :
    inner ℝ (mfderiv J 𝓘(ℝ,ℂ) P x v) (mfderiv J 𝓘(ℝ,ℂ) P x w) =
      (kP (P x))⁻¹ * G.inner x v w := by
  have hd : P.MDifferentiable J 𝓘(ℝ,ℂ) :=
    ⟨hP.mdifferentiableOn (by simp),hPi.mdifferentiableOn (by simp)⟩
  have H := hPm (P x) (P.map_source hx)
    (mfderiv J 𝓘(ℝ,ℂ) P x v) (mfderiv J 𝓘(ℝ,ℂ) P x w)
  have hv := congrArg (fun D : TangentSpace J x →L[ℝ] TangentSpace J x ↦ D v)
    (hd.symm_comp_deriv hx)
  have hw := congrArg (fun D : TangentSpace J x →L[ℝ] TangentSpace J x ↦ D w)
    (hd.symm_comp_deriv hx)
  change mfderiv 𝓘(ℝ,ℂ) J P.symm (P x) (mfderiv J 𝓘(ℝ,ℂ) P x v) = v at hv
  change mfderiv 𝓘(ℝ,ℂ) J P.symm (P x) (mfderiv J 𝓘(ℝ,ℂ) P x w) = w at hw
  rw [hv,hw,P.left_inv hx] at H
  rw [H,← mul_assoc,inv_mul_cancel₀ (hkP _ (P.map_source hx)).ne',one_mul]

include hj hm hp hP hPi hkp hkP hpm hPm in
/-- Actual cross-carrier coordinate transition through a smooth isometric
map is conformal; no conformality or inverse for that map is assumed. -/
theorem conformal {z : ℂ} (hz : z ∈ p.target) (hzP : j (p.symm z) ∈ P.source) :
    ConformalAt (P ∘ j ∘ p.symm) z := by
  have hpz := hp.contMDiffAt (p.open_target.mem_nhds hz)
  have hjz := hj.contMDiffAt (x := p.symm z)
  have hPz := hP.contMDiffAt (P.open_source.mem_nhds hzP)
  have hDj := mfderiv_comp z (hjz.mdifferentiableAt (by simp))
    (hpz.mdifferentiableAt (by simp))
  have hDT := mfderiv_comp z (hPz.mdifferentiableAt (by simp))
    ((hjz.comp z hpz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hDT
  change @Eq (ℂ →L[ℝ] ℂ) (fderiv ℝ (P ∘ j ∘ p.symm) z) _ at hDT
  refine conformalAt_iff'.mpr ⟨kp z / kP (P (j (p.symm z))),
    div_pos (hkp z hz) (hkP _ (P.map_source hzP)),?_⟩
  intro ξ η
  rw [hDT,hDj]
  change inner ℝ
    (mfderiv J 𝓘(ℝ,ℂ) P (j (p.symm z))
      (mfderiv I J j (p.symm z) (mfderiv 𝓘(ℝ,ℂ) I p.symm z ξ)))
    (mfderiv J 𝓘(ℝ,ℂ) P (j (p.symm z))
      (mfderiv I J j (p.symm z) (mfderiv 𝓘(ℝ,ℂ) I p.symm z η))) = _
  rw [forward J G P hP hPi kP hkP hPm hzP]
  have H := congrArg (fun B ↦ B (mfderiv 𝓘(ℝ,ℂ) I p.symm z ξ)
    (mfderiv 𝓘(ℝ,ℂ) I p.symm z η)) (hm (p.symm z))
  simp only [SmoothRiemannianMetricPullback.metricPullbackInner_apply] at H
  rw [H,hpm z hz ξ η]
  ring

include hj hm hp hP hPi hkp hkP hpm hPm in
/-- One analytic orientation on EACH actual connected open cross-carrier
coordinate overlap, with the conjugate-coordinate domain explicit. -/
theorem analytic_or_conjugate {V : Set ℂ} (hV : IsOpen V) (hconn : IsPreconnected V)
    (hdom : V ⊆ p.target) (him : ∀ z ∈ V, j (p.symm z) ∈ P.source) :
    AnalyticOnNhd ℂ (P ∘ j ∘ p.symm) V ∨
      AnalyticOnNhd ℂ ((P ∘ j ∘ p.symm) ∘ starRingEnd ℂ) ((starRingEnd ℂ) ⁻¹' V) := by
  apply ConnectedConformalOrientation.analytic_or_conjugate _ hV hconn
  · intro z hz
    have H := (hP.contMDiffAt (P.open_source.mem_nhds (him z hz))).comp z
      (hj.contMDiffAt.comp z (hp.contMDiffAt (p.open_target.mem_nhds (hdom hz))))
    exact (H.contDiffAt.of_le (by simp)).contDiffWithinAt
  · intro z hz
    exact conformal I J g G j hj hm p P hp hP hPi kp kP hkp hkP hpm hPm (hdom hz) (him z hz)

include hj hm in
/-- Construct a target atlas compatible with EVERY original intrinsic
conformal chart through the actual isometric map. In particular the genuine
cap metric/inclusion package supplies the input without a compatibility axiom. -/
theorem exists_compatible_target_atlas
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [T2Space Z] [SecondCountableTopology Z] [J.Boundaryless]
    (b : Basis (Fin 2) ℝ E') :
    ∃ (Q : Z → OpenPartialHomeomorph Z ℂ) (k : Z → ℂ → ℝ),
      (∀ c : Z, c ∈ (Q c).source ∧
        ContMDiffOn J 𝓘(ℝ,ℂ) ∞ (Q c) (Q c).source ∧
        ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (Q c).symm (Q c).target ∧
        ContDiffOn ℝ ∞ (k c) (Q c).target ∧
        ∀ z ∈ (Q c).target, 0 < k c z ∧ ∀ ξ η : ℂ,
          G.inner ((Q c).symm z) (mfderiv 𝓘(ℝ,ℂ) J (Q c).symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) J (Q c).symm z η) = k c z * inner ℝ ξ η) ∧
      (∀ (q : OpenPartialHomeomorph M ℂ),
        ContMDiffOn 𝓘(ℝ,ℂ) I ∞ q.symm q.target →
        ∀ (l : ℂ → ℝ), (∀ z ∈ q.target, 0 < l z) →
        (∀ z ∈ q.target, ∀ ξ η : ℂ,
          g.inner (q.symm z) (mfderiv 𝓘(ℝ,ℂ) I q.symm z ξ)
            (mfderiv 𝓘(ℝ,ℂ) I q.symm z η) = l z * inner ℝ ξ η) →
        ∀ (c : Z) (V : Set ℂ), IsOpen V → IsPreconnected V →
          V ⊆ q.target → (∀ z ∈ V, j (q.symm z) ∈ (Q c).source) →
          AnalyticOnNhd ℂ ((Q c) ∘ j ∘ q.symm) V ∨
            AnalyticOnNhd ℂ (((Q c) ∘ j ∘ q.symm) ∘ starRingEnd ℂ)
              ((starRingEnd ℂ) ⁻¹' V)) := by
  obtain ⟨Q,k,hdata,hcompat⟩ :=
    ConformalAttachedIntrinsicCharts.explicit_metric_charts J b G
  refine ⟨Q,k,hdata,?_⟩
  intro q hq l hl hqm c V hV hconn hdom him
  exact analytic_or_conjugate I J g G j hj hm q (Q c) hq
    (hdata c).2.1 (hdata c).2.2.1 l (k c) hl
    (fun z hz ↦ ((hdata c).2.2.2.2 z hz).1) hqm
    (fun z hz ↦ ((hdata c).2.2.2.2 z hz).2) hV hconn hdom him

end SteklovLean.IsometricConformalChartTransition
/-- info: 'SteklovLean.IsometricConformalChartTransition.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricConformalChartTransition.forward
/-- info: 'SteklovLean.IsometricConformalChartTransition.conformal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricConformalChartTransition.conformal
/-- info: 'SteklovLean.IsometricConformalChartTransition.analytic_or_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricConformalChartTransition.analytic_or_conjugate

/-- info: 'SteklovLean.IsometricConformalChartTransition.exists_compatible_target_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.IsometricConformalChartTransition.exists_compatible_target_atlas
