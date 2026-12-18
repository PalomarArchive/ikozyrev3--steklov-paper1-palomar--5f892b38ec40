module

public import SteklovLean.PhysicalCapSeamMap
public import SteklovLean.PolarCoverGeometry

@[expose] public section

/-! # Cap-side image neighborhoods at the actual Cartesian rim -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology
namespace SteklovLean.PhysicalCapPolarNeighborhood
open PhysicalCapSeamMap PhysicalBoundaryCapPushout RegularEndGraph PolarCoverGeometry

def rimPoint (R s : ℝ) (hR : 0 < R) : ClosedCap R :=
  ⟨polarBase R s,by rw [Metric.mem_closedBall,dist_zero_right,norm_polarBase R s hR]⟩

/-- Every positive cap-side width and angular window covers a relative
neighborhood of the genuine rim point in the closed Cartesian disk. -/
theorem image_mem_nhds {R r ε δ : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hεpos : 0 < ε) (hε : ε < R) (hδ : 0 < δ) (s : ℝ) :
    capPoint R r ε hR hε ''
      {q : Domain r ε | 0 ≤ q.val.1 ∧ q.val.2 ∈ Ioo (s-δ) (s+δ)} ∈
      𝓝 (rimPoint R s hR) := by
  obtain ⟨A,hpA,hpos,hA,_,_⟩ := exists_smooth_local_inverse_on
    (U := {q : ℝ × ℝ | 0 < q.1}) (isOpen_lt continuous_const continuous_fst)
    (fun _ h => h) (show (R,s) ∈ {q : ℝ × ℝ | 0 < q.1} from hR)
  have hAy : A (R,s) = (rimPoint R s hR).val := hA (R,s)
  have hy : (rimPoint R s hR).val ∈ A.target := hAy ▸ A.map_source hpA
  have hAi : A.symm (rimPoint R s hR).val = (R,s) := by
    rw [← hAy]
    exact A.left_inv hpA
  let W := Ioo (R-ε) (R+r) ×ˢ Ioo (s-δ) (s+δ)
  have hW : W ∈ 𝓝 ((R,s) : ℝ × ℝ) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hn : A.target ∩ A.symm ⁻¹' W ∈ 𝓝 (rimPoint R s hR).val := by
    apply inter_mem (A.open_target.mem_nhds hy)
    apply (A.continuousAt_symm hy).preimage_mem_nhds
    rwa [hAi]
  have hncap : Subtype.val ⁻¹' (A.target ∩ A.symm ⁻¹' W) ∈ 𝓝 (rimPoint R s hR) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hn
  apply Filter.mem_of_superset hncap
  intro x hx
  have hxA := A.map_target hx.1
  have hρ : 0 < (A.symm x.val).1 := hpos hxA
  have hpolar : polarMap (A.symm x.val) = x.val :=
    (hA _).symm.trans (A.right_inv hx.1)
  have hnorm : ‖x.val‖ = (A.symm x.val).1 := by
    calc
      ‖x.val‖ = ‖polarMap (A.symm x.val)‖ := congrArg norm hpolar.symm
      _ = (A.symm x.val).1 := norm_polarBase _ _ hρ
  have hle : (A.symm x.val).1 ≤ R := by
    rw [← hnorm]
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property
  let q : Domain r ε := ⟨(R-(A.symm x.val).1,(A.symm x.val).2),
    ⟨⟨by linarith [hx.2.1.2],by linarith [hx.2.1.1]⟩,mem_univ _⟩⟩
  have hqt : 0 ≤ q.val.1 := sub_nonneg.mpr hle
  refine ⟨q,⟨hqt,hx.2.2⟩,?_⟩
  apply Subtype.ext
  rw [capPoint_value _ _ _ _ _ q hqt]
  change polarBase (R-(R-(A.symm x.val).1)) (A.symm x.val).2 = x.val
  rw [sub_sub_cancel]
  exact hpolar

/-- The same cap-side neighborhood is a neighborhood in the actual finite
cap family, in its selected component. -/
theorem family_image_mem_nhds {L : ℕ} (R : Fin L → ℝ) (l : Fin L)
    {r ε δ : ℝ} (hR : 0 < R l) (hr : 0 < r) (hεpos : 0 < ε)
    (hε : ε < R l) (hδ : 0 < δ) (s : ℝ) :
    (fun q : Domain r ε => (⟨l,capPoint (R l) r ε hR hε q⟩ : FinitePhysicalBoundaryCaps.CapFamily R)) ''
      {q : Domain r ε | 0 ≤ q.val.1 ∧ q.val.2 ∈ Ioo (s-δ) (s+δ)} ∈
      𝓝 (⟨l,rimPoint (R l) s hR⟩ : FinitePhysicalBoundaryCaps.CapFamily R) := by
  have hn := image_mem_nhds hR hr hεpos hε hδ s
  have hi := Topology.IsOpenEmbedding.sigmaMk (σ := fun j : Fin L => ClosedCap (R j)) (i := l)
  have hh := Filter.image_mem_map (m := @Sigma.mk (Fin L) (fun j => ClosedCap (R j)) l) hn
  rw [hi.map_nhds_eq] at hh
  simpa only [image_image,Function.comp_def] using hh
end SteklovLean.PhysicalCapPolarNeighborhood

/-- info: 'SteklovLean.PhysicalCapPolarNeighborhood.image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapPolarNeighborhood.image_mem_nhds

/-- info: 'SteklovLean.PhysicalCapPolarNeighborhood.family_image_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCapPolarNeighborhood.family_image_mem_nhds
