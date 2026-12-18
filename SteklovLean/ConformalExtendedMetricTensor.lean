module

public import SteklovLean.ConformalPhysicalBoundaryRectangle
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-! Continuous bilinear tensor of the extended metric, with its actual
smoothness and bounded unit ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Manifold
open scoped ContDiff Topology
namespace SteklovLean.ConformalExtendedMetricTensor
open ProductHalfPlaneC1Splice
local instance : NormedAddCommGroup (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane →L[ℝ] ℝ) := inferInstance

def tensor (A B C : Plane → ℝ) (p : Plane) : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  A p • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
  B p • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
  C p • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem tensor_apply (A B C : Plane → ℝ) (p v w : Plane) :
    tensor A B C p v w = A p*v.1*w.1 + B p*(v.1*w.2+v.2*w.1) + C p*v.2*w.2 := by
  simp [tensor]
  ring

theorem tensor_self (A B C : Plane → ℝ) (p v : Plane) :
    tensor A B C p v v = A p*v.1^2+2*B p*v.1*v.2+C p*v.2^2 := by
  rw [tensor_apply]; ring

theorem tensor_symm (A B C : Plane → ℝ) (p v w : Plane) :
    tensor A B C p v w = tensor A B C p w v := by
  simp only [tensor_apply]; ring

theorem tensor_smooth {A B C : Plane → ℝ} {U : Set Plane}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (tensor A B C) U :=
  ((hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)).add (hC.smul contDiffOn_const)

/-- Positive definiteness implies an explicit determinant bound controlling
the ambient product norm. -/
theorem norm_sq_bound {A B C : ℝ}
    (hpos : ∀ v : Plane, v ≠ (0, 0) → 0 < A*v.1^2+2*B*v.1*v.2+C*v.2^2) :
    0 < A+C ∧ 0 < A*C-B^2 ∧ ∀ v : Plane,
      (A*C-B^2)*‖v‖^2 ≤ (A+C)*(A*v.1^2+2*B*v.1*v.2+C*v.2^2) := by
  have ha : 0 < A := by simpa using hpos (1, 0) (by norm_num)
  have hc : 0 < C := by simpa using hpos (0, 1) (by norm_num)
  have hv : ((-B, A) : Plane) ≠ (0, 0) := by
    intro he; have := congrArg Prod.snd he; dsimp at this; linarith
  have hd : 0 < A*C-B^2 := by
    have hh := hpos (-B, A) hv
    dsimp at hh
    have he : A*(-B)^2+2*B*(-B)*A+C*A^2 = A*(A*C-B^2) := by ring
    rw [he] at hh
    exact pos_of_mul_pos_right hh ha.le
  refine ⟨by linarith, hd, ?_⟩
  intro v
  have hn : ‖v‖^2 ≤ v.1^2+v.2^2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |v.1| |v.2| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg v.1]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg v.2]
  have hh : (A*C-B^2)*(v.1^2+v.2^2) ≤
      (A+C)*(A*v.1^2+2*B*v.1*v.2+C*v.2^2) := by
    nlinarith [sq_nonneg (A*v.1+B*v.2), sq_nonneg (B*v.1+C*v.2)]
  exact (mul_le_mul_of_nonneg_left hn hd.le).trans hh

/-- The positivity established for the actual extended coefficients gives
the bounded-unit-ball condition required by Mathlib's metric constructor. -/
theorem tensor_unitBall_bounded {A B C : Plane → ℝ} {p : Plane}
    (hpos : ∀ v : Plane, v ≠ (0, 0) →
      0 < A p*v.1^2+2*B p*v.1*v.2+C p*v.2^2) :
    Bornology.IsVonNBounded ℝ {v : Plane | tensor A B C p v v < 1} := by
  obtain ⟨ht, hd, hb⟩ := norm_sq_bound hpos
  apply NormedSpace.isVonNBounded_of_isBounded ℝ
  apply (Metric.isBounded_closedBall (x := (0 : Plane)) (r := max 1 ((A p+C p)/(A p*C p-B p^2)))).subset
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  have hq : A p*v.1^2+2*B p*v.1*v.2+C p*v.2^2 < 1 := by
    simpa only [Set.mem_setOf_eq, tensor_self] using hv
  have hs : ‖v‖^2 < (A p+C p)/(A p*C p-B p^2) := by
    apply (lt_div_iff₀ hd).mpr
    have hh := hb v
    nlinarith
  by_cases hn : ‖v‖ ≤ 1
  · exact hn.trans (le_max_left _ _)
  · have hh : ‖v‖ ≤ ‖v‖^2 := by nlinarith [norm_nonneg v]
    exact (hh.trans hs.le).trans (le_max_right _ _)
@[instance_reducible]
def regionChartedSpace (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    ChartedSpace Plane U := by
  haveI : Nonempty U := hne.to_subtype
  let h := hU.isOpenEmbedding_subtypeVal
  exact (h.toOpenPartialHomeomorph Subtype.val).singletonChartedSpace
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source Subtype.val h)

theorem regionIsManifold (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    IsManifold 𝓘(ℝ, Plane) ∞ U := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  haveI : Nonempty U := hne.to_subtype
  let h := hU.isOpenEmbedding_subtypeVal
  exact (h.toOpenPartialHomeomorph Subtype.val).isManifold_singleton
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source Subtype.val h)

/-- The continued coefficients define an actual smooth Riemannian metric
on their positive open region, with the exact previously constructed tensor. -/
def regionMetric (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hC : ContDiffOn ℝ ∞ C U)
    (hpos : ∀ p ∈ U, ∀ v : Plane, v ≠ (0, 0) →
      0 < A p*v.1^2+2*B p*v.1*v.2+C p*v.2^2) :
    letI : ChartedSpace Plane U := regionChartedSpace U hU hne
    letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
      (fun p : U => TangentSpace 𝓘(ℝ, Plane) p) := by
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  haveI : Nonempty U := hne.to_subtype
  refine {
    inner := fun p => tensor A B C p.1
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro p v w; exact tensor_symm A B C p.1 v w
  · intro p v hv
    change 0 < tensor A B C p.1 v v
    rw [tensor_self]
    exact hpos p.1 p.2 v hv
  · intro p; exact tensor_unitBall_bounded (hpos p.1 p.2)
  · intro p0
    rw [Bundle.contMDiffAt_section]
    let h := hU.isOpenEmbedding_subtypeVal
    have hval : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞
        (Subtype.val : U → Plane) := contMDiff_isOpenEmbedding h
    have hmetric : ContMDiff 𝓘(ℝ, Plane)
        𝓘(ℝ, Plane →L[ℝ] Plane →L[ℝ] ℝ) ∞
        (fun p : U => tensor A B C p.1) := by
      intro p
      exact ((tensor_smooth hA hB hC).contDiffAt (hU.mem_nhds p.2)).contMDiffAt.comp p
        (hval p)
    have hder (x : U) :
        fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
          (x : Plane) = ContinuousLinearMap.id ℝ Plane := by
      have hx : (x : Plane) ∈ Set.range (Subtype.val : U → Plane) := ⟨x, rfl⟩
      have hev : (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm) =ᶠ[𝓝 (x : Plane)]
          (id : Plane → Plane) := by
        filter_upwards [h.isOpen_range.mem_nhds hx] with y hy
        exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
          (f := (Subtype.val : U → Plane)) h hy
      rw [hev.fderiv_eq]
      simp
    have heq :
        (fun x : U =>
          (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
            (fun b : U => TangentSpace 𝓘(ℝ, Plane) b →L[ℝ]
              TangentSpace 𝓘(ℝ, Plane) b →L[ℝ] ℝ) p0
              ⟨x, tensor A B C x.1⟩).2) =
        (fun x : U => tensor A B C x.1) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
      change tensor A B C x.1
          ((fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
              (x : Plane)) v)
          ((fderiv ℝ (Subtype.val ∘ ⇑(h.toOpenPartialHomeomorph Subtype.val).symm)
              (x : Plane)) w) = tensor A B C x.1 v w
      rw [hder x]
      simp
    rw [heq]
    exact hmetric.contMDiffAt

section PhysicalSource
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

/-- A physical boundary chart of the original metric yields an actual
smooth Riemannian metric across the seam, with the exact source coefficients. -/
theorem exists_physical_smooth_metric (c : M) {z : E}
    (hz : z ∈ (extChartAt I c).target) (hboundary : z ∈ frontier (range I)) :
    ∃ (ε : ℝ) (A B C : Plane → ℝ) (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty),
      0 < ε ∧ (0, 0) ∈ U ∧
      EqOn A (entry I b c z 0 0) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn B (fun p => -entry I b c z 0 1 p) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      EqOn C (entry I b c z 1 1) (Icc (-ε) 0 ×ˢ Icc (-ε) ε) ∧
      (letI : ChartedSpace Plane U := regionChartedSpace U hU hne
       letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
       ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
          (fun p : U => TangentSpace 𝓘(ℝ, Plane) p),
         ∀ p : U, g.inner p = tensor A B C p.1) := by
  obtain ⟨ε, A, B, C, U, hε, hU, h0, hA, hB, hC, eA, eB, eC, hpos⟩ :=
    exists_physical_metric_extension e c hz hboundary
  refine ⟨ε, A, B, C, U, hU, ⟨(0, 0), h0⟩, hε, h0, eA, eB, eC, ?_⟩
  exact ⟨regionMetric A B C U hU ⟨(0, 0), h0⟩ hA hB hC hpos, fun p => rfl⟩
end PhysicalSource

end SteklovLean.ConformalExtendedMetricTensor

/-- info: 'SteklovLean.ConformalExtendedMetricTensor.tensor_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedMetricTensor.tensor_smooth

/-- info: 'SteklovLean.ConformalExtendedMetricTensor.norm_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedMetricTensor.norm_sq_bound

/-- info: 'SteklovLean.ConformalExtendedMetricTensor.tensor_unitBall_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedMetricTensor.tensor_unitBall_bounded

/-- info: 'SteklovLean.ConformalExtendedMetricTensor.regionMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedMetricTensor.regionMetric

/-- info: 'SteklovLean.ConformalExtendedMetricTensor.exists_physical_smooth_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalExtendedMetricTensor.exists_physical_smooth_metric
