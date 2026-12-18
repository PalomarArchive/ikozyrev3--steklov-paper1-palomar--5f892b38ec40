module

public import SteklovLean.BoundaryChartTransitionJet
public import SteklovLean.RiemannianChartHessian
public import SteklovLean.GeodesicChartTransport

@[expose] public section

/-! The intrinsic Christoffel transformation law on full boundary overlaps,
using canonical within-derivatives instead of arbitrary outside extensions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Manifold Module
open scoped Topology ContDiff BigOperators
namespace SteklovLean.RiemannianBoundaryChristoffelTransition
open BoundaryChartTransitionJet InducedLeviChristoffelTransition CovariantHessianTransition
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M => TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)
include b

/-- Continuity of the actual bundled intrinsic Christoffel reading on the
whole manifold chart source, including boundary points. -/
theorem continuousOn_coefficients (c : M) :
    ContinuousOn (fun p => chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c p)
      (chartAt H c).source := by
  apply continuousOn_clm_apply.mpr
  intro v
  apply continuousOn_clm_apply.mpr
  intro w
  have he (L : E →L[ℝ] E →L[ℝ] E) :
      L v w = ∑ i : Fin 2, ∑ j : Fin 2, (b.repr v i) • ((b.repr w j) • L (b i) (b j)) := by
    calc
      L v w = L (∑ i : Fin 2, b.repr v i • b i) (∑ j : Fin 2, b.repr w j • b j) := by
        rw [b.sum_repr, b.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, Finset.smul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact smul_comm _ _ _
  simp_rw [he]
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact ((RiemannianChartHessian.continuousOn_coefficients_apply I b c i j).const_smul
    (b.repr w j)).const_smul (b.repr v i)

/-- The existing interior Christoffel law extends to boundary overlap points.
All connection coefficients here belong to the original intrinsic metric. -/
theorem chartChristoffel_transform_boundary (c d : M) {y : E}
    (hy : y ∈ domain I c d) :
    ChristoffelTransformAt (first I c d y) (fun v w => second I c d y v w)
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) c ((extChartAt I d).symm y))
      (chartChristoffel (RiemannianLeviCivita.connection (M := M) I) d ((extChartAt I d).symm y)) := by
  let S := domain I c d
  have htarget : S ⊆ (extChartAt I d).target := fun z hz => hz.1
  have hinv : ContinuousOn (extChartAt I d).symm S :=
    (continuousOn_extChartAt_symm d).mono htarget
  have hmapc : MapsTo (extChartAt I d).symm S (chartAt H c).source := by
    intro z hz
    simpa only [PartialEquiv.symm_symm, mem_preimage, extChartAt_source] using hz.2
  have hmapd : MapsTo (extChartAt I d).symm S (chartAt H d).source := by
    intro z hz
    simpa only [extChartAt_source] using (extChartAt I d).map_target (htarget hz)
  have hc := (continuousOn_coefficients I b c).comp hinv hmapc
  have hd := (continuousOn_coefficients I b d).comp hinv hmapd
  have hA := (first_smooth I c d).continuousOn
  have hB := (second_smooth I c d).continuousOn
  intro v w
  have hl := hA.clm_apply ((hd.clm_apply (continuousOn_const (c := v))).clm_apply (continuousOn_const (c := w)))
  have hr := ((hB.clm_apply (continuousOn_const (c := v))).clm_apply (continuousOn_const (c := w))).add
    ((hc.clm_apply (hA.clm_apply (continuousOn_const (c := v)))).clm_apply
      (hA.clm_apply (continuousOn_const (c := w))))
  have he : EqOn
      (fun z => first I c d z (chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
        d ((extChartAt I d).symm z) v w))
      (fun z => second I c d z v w + chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
        c ((extChartAt I d).symm z) (first I c d z v) (first I c d z w)) (interior S) := by
    intro z hz
    dsimp only
    rw [first_eq_interior I c d hz, second_eq_interior I c d hz]
    exact chartChristoffel_transform (I := I) (RiemannianLeviCivita.connection (M := M) I)
      c d hz (interior_mono (htarget.trans (extChartAt_target_subset_range d)) hz) v w
  exact he.of_subset_closure hl hr interior_subset (domain_subset_closure_interior I c d) hy

/-- Transport an actual intrinsic geodesic phase through the actual chart
transition, with genuine first and second within-derivatives at the seam. -/
theorem phase_transition_hasDerivWithinAt (c d : M)
    {γ v : ℝ → E} {J : Set ℝ} {t : ℝ}
    (ht : γ t ∈ domain I c d) (hmap : MapsTo γ J (domain I c d))
    (hγ : HasDerivWithinAt γ (v t) J t)
    (hv : HasDerivWithinAt v
      (-(chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
        d ((extChartAt I d).symm (γ t)) (v t) (v t))) J t) :
    HasDerivWithinAt (fun s => (transition I c d (γ s), first I c d (γ s) (v s)))
      (first I c d (γ t) (v t),
        -(chartChristoffel (RiemannianLeviCivita.connection (M := M) I)
          c ((extChartAt I d).symm (γ t))
          (first I c d (γ t) (v t)) (first I c d (γ t) (v t)))) J t := by
  have hA := (first_hasFDerivWithinAt I c d ht).comp_hasDerivWithinAt t hγ hmap
  exact GeodesicChartTransport.phase_hasDerivWithinAt
    (transition_hasFDerivWithinAt I c d ht) hγ hv hA hmap
    (chartChristoffel_transform_boundary I b c d ht)

end SteklovLean.RiemannianBoundaryChristoffelTransition

/-- info: 'SteklovLean.RiemannianBoundaryChristoffelTransition.continuousOn_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryChristoffelTransition.continuousOn_coefficients

/-- info: 'SteklovLean.RiemannianBoundaryChristoffelTransition.chartChristoffel_transform_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryChristoffelTransition.chartChristoffel_transform_boundary

/-- info: 'SteklovLean.RiemannianBoundaryChristoffelTransition.phase_transition_hasDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryChristoffelTransition.phase_transition_hasDerivWithinAt
