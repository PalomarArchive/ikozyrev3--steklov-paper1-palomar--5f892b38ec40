module

public import SteklovLean.OriginalCenteredFixedHessian
public import SteklovLean.LocalHessianGreenPatch

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.FixedHessianGreenPatch
open HalfSpaceW22Extension HalfSpaceW22SeamClosure LocalWeakSecondCutoff
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace

/-- Green data for a prescribed cutoff, with the actual value trace on
the prescribed unit region. Both sets can be fixed before the fields. -/
def Green (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (u : ℝ → ℝ) (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane) : Prop :=
  ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
    let q := fun i ↦ first χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ second χ v (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)
    ∃ Q : UpperGreenW22Data (fun x ↦ χ x*v x) q r,
      (∀ i, tsupport (q i) ⊆ tsupport χ) ∧ (∀ i j, tsupport (r i j) ⊆ tsupport χ) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → Q.valueTrace t = u t

/-- Localize without choosing or shrinking any set after the solution
is supplied. The old H2 construction and trace locality identify the actual
value trace, including at the boundary of the physical surface. -/
theorem of_hessian {v V : CoordinatePlane → ℝ} {J A : Fin 2 → CoordinatePlane → ℝ}
    {z : CoordinatePlane} {s : ℝ} {u : ℝ → ℝ}
    (hH2 : OriginalCenteredFixedHessian.OnBall v J z s)
    (S : Approx V A)
    (hread : ∀ x ∈ Metric.closedBall z s ∩ upperHalfPlane, V x = v x)
    (htrace : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ Metric.closedBall z s → trace S t = u t)
    (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Metric.ball z s) (O : Set CoordinatePlane) (hO : IsOpen O)
    (hOs : O ⊆ Metric.ball z s) (hone : ∀ x ∈ O, χ x = 1) :
    Green v J u χ O := by
  obtain ⟨H, hv, hJ⟩ := hH2
  obtain ⟨hfL, hqL, hrL, hfirst, hsecond, hfc, hqc, _hsf, hsq, hsr⟩ :=
    HalfSpaceLocalH2Cutoff.localize v J H hv (fun i ↦ (hJ i).1)
      (fun i j ↦ ((hJ i).2.2 j).1) (fun i ↦ (hJ i).2.1.1)
      (fun i j ↦ ((hJ i).2.2 j).2.1) χ hχ hc hs
  let Q := HalfSpaceWeakH2Green.of_weak hfL hqL hrL hfirst hsecond hfc hqc
  refine ⟨H, Q, hsq, hsr, ?_⟩
  have ht := HalfSpaceWeakFirstCalculus.trace_locality_of_value
    (approx hfL hqL hfirst hfc) S hO (Eventually.of_forall (fun x hx ↦ by
      have hvx := hread x ⟨Metric.ball_subset_closedBall (hOs hx.1),
        HalfSpaceWithinApprox.open_upper_subset hx.2⟩
      rw [hone x hx.1, one_mul, hvx]))
  filter_upwards [ht, htrace] with t ht htr htO
  exact (ht htO).trans (htr (Metric.ball_subset_closedBall (hOs htO)))

end SteklovLean.FixedHessianGreenPatch

/-- info: 'SteklovLean.FixedHessianGreenPatch.Green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianGreenPatch.Green

/-- info: 'SteklovLean.FixedHessianGreenPatch.of_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FixedHessianGreenPatch.of_hessian
