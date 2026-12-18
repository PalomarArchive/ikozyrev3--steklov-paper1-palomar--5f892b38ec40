module

public import SteklovLean.OriginalCenteredLocalHessian
public import SteklovLean.HalfSpaceLocalH2Cutoff
public import SteklovLean.HalfSpaceWeakH2Green
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.LocalHessianGreenPatch
open HalfSpaceW22Extension HalfSpaceW22SeamClosure LocalWeakSecondCutoff
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace

/-- Compact genuine Green data for literal cutoff readings, supported in
one prescribed open chart buffer. On a smaller neighborhood where the cutoff
is one, the constructed value trace is the specified physical response. -/
def LocalGreen (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (z : CoordinatePlane) (u : ℝ → ℝ) (W : Set CoordinatePlane) : Prop :=
  ∃ (χ : CoordinatePlane → ℝ) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ),
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    let q := fun i ↦ first χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ second χ v (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)
    ∃ G : UpperGreenW22Data (fun x ↦ χ x*v x) q r,
      (∀ i, tsupport (q i) ⊆ tsupport χ) ∧ (∀ i j, tsupport (r i j) ⊆ tsupport χ) ∧
      ∃ O : Set CoordinatePlane, IsOpen O ∧ z ∈ O ∧ O ⊆ W ∧
        (∀ x ∈ O, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → G.valueTrace t = u t

/-- Local H2 and the original first-order trace produce actual compact
Green data. Trace agreement follows from the old locality theorem for the
same scalar; no Green datum or boundary identification is assumed anew. -/
theorem of_hessian {v V : CoordinatePlane → ℝ} {J A : Fin 2 → CoordinatePlane → ℝ}
    {z : CoordinatePlane} {u : ℝ → ℝ} {W : Set CoordinatePlane}
    (hH2 : OriginalCenteredLocalHessian.LocalHessian v J z)
    (S : Approx V A) (hW : IsOpen W) (hzW : z ∈ W)
    (hread : ∀ x ∈ W ∩ upperHalfPlane, V x = v x)
    (htrace : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ W → trace S t = u t) :
    LocalGreen v J z u W := by
  obtain ⟨s, hs, H, hv, hJ⟩ := hH2
  have hz : z ∈ Metric.ball z s ∩ W := ⟨Metric.mem_ball_self hs, hzW⟩
  obtain ⟨χ, _D, hχ, hc, hsupport, hunit, hnorm, _hD, _hd⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := z))
      (Metric.isOpen_ball.inter hW) (singleton_subset_iff.mpr hz)
  have hχs : tsupport χ ⊆ Metric.ball z s := fun _ hx ↦ (hsupport hx).1
  obtain ⟨hfL, hqL, hrL, hfirst, hsecond, hfc, hqc, _hsf, hsq, hsr⟩ :=
    HalfSpaceLocalH2Cutoff.localize v J H hv (fun i ↦ (hJ i).1)
      (fun i j ↦ ((hJ i).2.2 j).1) (fun i ↦ (hJ i).2.1.1)
      (fun i j ↦ ((hJ i).2.2 j).2.1) χ hχ hc hχs
  let G := HalfSpaceWeakH2Green.of_weak hfL hqL hrL hfirst hsecond hfc hqc
  let O := interior {x | χ x = 1} ∩ W
  have hO : IsOpen O := isOpen_interior.inter hW
  have hzO : z ∈ O := ⟨mem_interior_iff_mem_nhds.mpr (hunit z (mem_singleton z)), hzW⟩
  have hplateau (x : CoordinatePlane) (hx : x ∈ O) : χ =ᶠ[𝓝 x] fun _ ↦ 1 :=
    mem_interior_iff_mem_nhds.mp hx.1
  refine ⟨χ, H, hχ, hc, fun _ hx ↦ (hsupport hx).2, fun x ↦ ⟨(hnorm x).1, (hnorm x).2.1⟩,
    G, hsq, hsr, O, hO, hzO, inter_subset_right, hplateau, ?_⟩
  have ht := HalfSpaceWeakFirstCalculus.trace_locality_of_value
    (approx hfL hqL hfirst hfc) S hO (Eventually.of_forall (fun x hx ↦ by
      have hvx := hread x ⟨hx.1.2, HalfSpaceWithinApprox.open_upper_subset hx.2⟩
      rw [(hplateau x hx.1).eq_of_nhds, one_mul, hvx]))
  filter_upwards [ht, htrace] with t ht htr htO
  exact (ht htO).trans (htr htO.2)

end SteklovLean.LocalHessianGreenPatch

/-- info: 'SteklovLean.LocalHessianGreenPatch.LocalGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHessianGreenPatch.LocalGreen

/-- info: 'SteklovLean.LocalHessianGreenPatch.of_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.LocalHessianGreenPatch.of_hessian
