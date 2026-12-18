module

public import SteklovLean.SmoothFieldTwoSidedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public section

/-! Joint C1 regularity of the actual constructed local flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff NNReal
namespace SteklovLean.SmoothFieldJointC1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous partial derivatives on an open product-domain give the
full strict derivative, with its explicit initial-data/time decomposition. -/
theorem joint_strict_derivative {α : E × ℝ → E} {J : E × ℝ → E →L[ℝ] E}
    {V : E × ℝ → E} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hJ : ContinuousOn J W) (hV : ContinuousOn V W)
    (hx : ∀ p ∈ W, HasFDerivAt (fun x => α (x, p.2)) (J p) p.1)
    (ht : ∀ p ∈ W, HasDerivAt (fun t => α (p.1, t)) (V p) p.2)
    {p : E × ℝ} (hp : p ∈ W) :
    HasStrictFDerivAt α ((J p).coprod (toSpanSingleton ℝ (V p))) p := by
  have hv : ContinuousOn (fun p => toSpanSingleton ℝ (V p)) W :=
    (toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hV
  apply hasStrictFDerivAt_uncurry_coprod
    (f := fun x t => α (x, t)) (f₁ := fun x t => J (x, t))
    (f₂ := fun x t => toSpanSingleton ℝ (V (x, t)))
  · filter_upwards [hW.mem_nhds hp] with q hq
    exact hx q hq
  · filter_upwards [hW.mem_nhds hp] with q hq
    exact (ht q hq).hasFDerivAt
  · exact hJ.continuousAt (hW.mem_nhds hp)
  · exact hv.continuousAt (hW.mem_nhds hp)

theorem joint_contDiffOn_one {α : E × ℝ → E} {J : E × ℝ → E →L[ℝ] E}
    {V : E × ℝ → E} {W : Set (E × ℝ)} (hW : IsOpen W)
    (hJ : ContinuousOn J W) (hV : ContinuousOn V W)
    (hx : ∀ p ∈ W, HasFDerivAt (fun x => α (x, p.2)) (J p) p.1)
    (ht : ∀ p ∈ W, HasDerivAt (fun t => α (p.1, t)) (V p) p.2) :
    ContDiffOn ℝ 1 α W := by
  have hd := fun (p : E × ℝ) (hp : p ∈ W) => (joint_strict_derivative hW hJ hV hx ht hp).hasFDerivAt
  have hv : ContinuousOn (fun p => toSpanSingleton ℝ (V p)) W :=
    (toSpanSingletonLIE ℝ E).continuous.comp_continuousOn hV
  have hc : ContinuousOn (fderiv ℝ α) W :=
    (hJ.continuousLinearMapCoprod hv).congr (fun p hp => (hd p hp).fderiv)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr hc⟩

/-- A genuine joint C1 flow exists for every smooth field on an open
domain. Its full derivative contains the constructed variational operator. -/
theorem exists_joint_C1_family [CompleteSpace E] {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x₀ ∈ U) :
    ∃ (δ : ℝ) (Φ : E × ℝ → E × (E →L[ℝ] E)), 0 < δ ∧
      ContinuousOn Φ (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffOn ℝ 1 (fun p => (Φ p).1) (ball x₀ δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ x ∈ ball x₀ δ, Φ (x, 0) = (x, ContinuousLinearMap.id ℝ E)) ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasStrictFDerivAt (fun p => (Φ p).1)
          ((Φ (x, t)).2.coprod (toSpanSingleton ℝ (f (Φ (x, t)).1))) (x, t) ∧
        (Φ (x, t)).1 ∈ U ∧
        HasDerivAt (fun s => (Φ (x, s)).1) (f (Φ (x, t)).1) t := by
  obtain ⟨δ, Φ, hδ, hc, h0, hder⟩ :=
    SmoothFieldTwoSidedVariation.exists_differentiable_family hU hf hx
  have ho : IsOpen (ball x₀ δ ×ˢ ball (0 : ℝ) δ) := isOpen_ball.prod isOpen_ball
  have hv : ContinuousOn (fun p => f (Φ p).1) (ball x₀ δ ×ˢ ball (0 : ℝ) δ) :=
    hf.continuousOn.comp hc.fst (fun p hp => (hder p.1 hp.1 p.2 hp.2).2.1)
  have hdx := fun (p : E × ℝ) (hp : p ∈ ball x₀ δ ×ˢ ball (0 : ℝ) δ) => (hder p.1 hp.1 p.2 hp.2).1
  have hdt := fun (p : E × ℝ) (hp : p ∈ ball x₀ δ ×ˢ ball (0 : ℝ) δ) => (hder p.1 hp.1 p.2 hp.2).2.2
  refine ⟨δ, Φ, hδ, hc, joint_contDiffOn_one ho hc.snd hv hdx hdt, h0, ?_⟩
  intro x hx t ht
  exact ⟨joint_strict_derivative ho hc.snd hv hdx hdt ⟨hx, ht⟩,
    (hder x hx t ht).2⟩
end SteklovLean.SmoothFieldJointC1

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
/-- A jointly C1 local flow of the original intrinsic geodesic spray. -/
theorem exists_joint_C1_geodesic_flow (c : M) {x : E}
    (hx : x ∈ chartU I c) (v : E) :
    ∃ (δ : ℝ) (Φ : (E × E) × ℝ → (E × E) × ((E × E) →L[ℝ] (E × E))),
      0 < δ ∧ ContinuousOn Φ (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      ContDiffOn ℝ 1 (fun p => (Φ p).1) (ball (x, v) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball (x, v) δ, Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (E × E))) ∧
      ∀ q ∈ ball (x, v) δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasStrictFDerivAt (fun p => (Φ p).1)
          ((Φ (q, t)).2.coprod (toSpanSingleton ℝ (spray I c (Φ (q, t)).1))) (q, t) ∧
        (Φ (q, t)).1.1 ∈ chartU I c ∧
        HasDerivAt (fun s => (Φ (q, s)).1) (spray I c (Φ (q, t)).1) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, Φ, hδ, hc, hC1, h0, hder⟩ :=
    SmoothFieldJointC1.exists_joint_C1_family (x₀ := (x, v))
      ((isOpen_chartU I c).prod isOpen_univ) (smooth_spray I b c) ⟨hx, mem_univ v⟩
  refine ⟨δ, Φ, hδ, hc, hC1, h0, ?_⟩
  intro q hq t ht
  exact ⟨(hder q hq t ht).1, (hder q hq t ht).2.1.1, (hder q hq t ht).2.2⟩
end SteklovLean.RiemannianSmoothChristoffel

/-- info: 'SteklovLean.SmoothFieldJointC1.joint_strict_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldJointC1.joint_strict_derivative

/-- info: 'SteklovLean.SmoothFieldJointC1.joint_contDiffOn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldJointC1.joint_contDiffOn_one

/-- info: 'SteklovLean.SmoothFieldJointC1.exists_joint_C1_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothFieldJointC1.exists_joint_C1_family

/-- info: 'SteklovLean.RiemannianSmoothChristoffel.exists_joint_C1_geodesic_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothChristoffel.exists_joint_C1_geodesic_flow
