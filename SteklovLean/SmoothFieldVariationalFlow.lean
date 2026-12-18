module

public import SteklovLean.SmoothFieldLocalFlow

@[expose] public section

/-! A jointly continuous family solving the variational ODE with identity
initial operator. Identifying this operator with the initial-data derivative
of the flow is a separate theorem, not an assumption here. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldVariationalFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lift (f : E → E) (q : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) :=
  (f q.1, (fderiv ℝ f q.1).comp q.2)

theorem smooth_lift {f : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (lift f) (U ×ˢ (univ : Set (E →L[ℝ] E))) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact (hf.comp contDiffOn_fst (fun q hq => hq.1)).prodMk
    ((hd.comp contDiffOn_fst (fun q hq => hq.1)).clm_comp contDiffOn_snd)

/-- One family solves both the original ODE and its linearized operator
ODE on a common neighborhood. The initial operator is exactly the identity. -/
theorem exists_lipschitz_variational_family [CompleteSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)) (L : ℝ≥0), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      (∀ t ∈ ball (0 : ℝ) δ, LipschitzOnWith L (fun x => Φ (x, t)) (ball x₀ δ)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t ∧
        HasDerivAt (fun s => (Φ (x, s)).2)
          ((fderiv ℝ f (Φ (x, t)).1).comp (Φ (x, t)).2) t := by
  let idE := ContinuousLinearMap.id ℝ E
  have ho : IsOpen (U ×ˢ (univ : Set (E →L[ℝ] E))) := hU.prod isOpen_univ
  have hs : ContDiffAt ℝ 1 (lift f) (x₀, idE) :=
    ((smooth_lift hU hf).contDiffAt (ho.mem_nhds ⟨hx, mem_univ idE⟩)).of_le (by simp)
  obtain ⟨δ, β, L, hδ, hc, h0, hlip, hode⟩ :=
    SmoothFieldLocalFlow.exists_continuous_local_flow hs ho ⟨hx, mem_univ idE⟩
  have hb : ∀ x ∈ ball x₀ δ, (x, idE) ∈ ball (x₀, idE) δ := by
    intro x hx
    simpa only [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hx
  refine ⟨δ, fun p => β ((p.1, idE), p.2), L, hδ, ?_, ?_, ?_, ?_⟩
  · exact hc.comp (by fun_prop) (fun p hp => ⟨hb p.1 hp.1, hp.2⟩)
  · exact fun x hx => h0 (x, idE) (hb x hx)
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      (hlip t ht).dist_le_mul (x, idE) (hb x hx) (y, idE) (hb y hy)
  · intro x hx t ht
    have h := hode (x, idE) (hb x hx) t ht
    exact ⟨h.1.1, h.2.fst, h.2.snd⟩

theorem exists_variational_family [CompleteSpace E] {f : E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t ∧
        HasDerivAt (fun s => (Φ (x, s)).2)
          ((fderiv ℝ f (Φ (x, t)).1).comp (Φ (x, t)).2) t := by
  obtain ⟨δ, Φ, L, hδ, hc, h0, hlip, hode⟩ := exists_lipschitz_variational_family hU hf hx
  exact ⟨δ, Φ, hδ, hc, h0, hode⟩

/-- Exact defect equation used to identify the variational operator with
the derivative of the flow. The inhomogeneous term is precisely the
first-order Taylor remainder of the original vector field. -/
theorem error_hasDerivAt {f : E → E} {α β : ℝ → E}
    {J : ℝ → E →L[ℝ] E} {t : ℝ} (h : E)
    (hα : HasDerivAt α (f (α t)) t) (hβ : HasDerivAt β (f (β t)) t)
    (hJ : HasDerivAt J ((fderiv ℝ f (α t)).comp (J t)) t) :
    HasDerivAt (fun s => β s - α s - J s h)
      ((fderiv ℝ f (α t)) (β t - α t - J t h) +
        (f (β t) - f (α t) - (fderiv ℝ f (α t)) (β t - α t))) t := by
  have hj : HasDerivAt (fun s => J s h) ((fderiv ℝ f (α t)) (J t h)) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t h)
  convert (hβ.fun_sub hα).fun_sub hj using 1
  simp only [map_sub]
  abel

end SteklovLean.SmoothFieldVariationalFlow

namespace SteklovLean.RiemannianSmoothChristoffel
open Bundle Manifold Module ClosableManifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

include b in
/-- A variational operator for the actual intrinsic geodesic spray. Its
identification as the derivative in initial data remains to be proved. -/
theorem exists_variational_geodesic_family (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (Φ : (E × E) × ℝ → (E × E) × ((E × E) →L[ℝ] (E × E))),
      0 < δ ∧ ContinuousOn Φ (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (E × E))) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (q, t)).1.1 ∈ chartU I c ∧
        HasDerivAt (fun s => (Φ (q, s)).1) (spray I c (Φ (q, t)).1) t ∧
        HasDerivAt (fun s => (Φ (q, s)).2)
          ((fderiv ℝ (spray I c) (Φ (q, t)).1).comp (Φ (q, t)).2) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, Φ, hδ, hc, h0, hode⟩ := SmoothFieldVariationalFlow.exists_variational_family (x₀ := (x, v))
    ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  refine ⟨δ, Φ, hδ, hc, h0, ?_⟩
  intro q hq t ht
  exact ⟨(hode q hq t ht).1.1, (hode q hq t ht).2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldVariationalFlow.smooth_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldVariationalFlow.smooth_lift

/-- info: 'SteklovLean.SmoothFieldVariationalFlow.exists_variational_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldVariationalFlow.exists_variational_family

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_variational_geodesic_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_variational_geodesic_family

/-- info: 'SteklovLean.SmoothFieldVariationalFlow.error_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldVariationalFlow.error_hasDerivAt

/-- info: 'SteklovLean.SmoothFieldVariationalFlow.exists_lipschitz_variational_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldVariationalFlow.exists_lipschitz_variational_family
