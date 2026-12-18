module

public import SteklovLean.PolarCoverGeometry

@[expose] public section

/-! # C2 descent of a periodic primitive to the full exterior plane

A canonical polar lift defines scalar values. Periodicity proves independence
of the lift; genuine local C2 polar inverses prove regularity through the
angular cut. The exact ordinary derivative follows by the chain rule and
surjectivity of the actual polar differential.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.PolarPrimitiveDescent
open PolarCoverGeometry RegularEndGraph

/-- A periodic C2 primitive on the polar cover descends to a C2 primitive of
the original Cartesian one-form on the whole exterior domain. No regularity
of the chosen global angular representative is needed or asserted. -/
theorem exists_contDiffOn_primitive {R : ℝ} (hR : 0 < R)
    {v : ℝ × ℝ → ℝ} {W : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ}
    (hv : ContDiffOn ℝ 2 v {z | R < z.1})
    (hp : ∀ r, R < r → Function.Periodic (fun θ ↦ v (r, θ)) (2 * Real.pi))
    (hdv : ∀ z, R < z.1 → HasFDerivAt v ((W (polarMap z)).comp (fderiv ℝ polarMap z)) z) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ 2 u {x | R < ‖x‖} ∧
      (∀ z, R < z.1 → u (polarMap z) = v z) ∧
      ∀ x, R < ‖x‖ → HasFDerivAt u (W x) x := by
  let u : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ v (polarLift x)
  have hU : IsOpen {z : ℝ × ℝ | R < z.1} := isOpen_lt continuous_const continuous_fst
  have hread (z : ℝ × ℝ) (hz : R < z.1) : u (polarMap z) = v z := by
    have hn : ‖polarMap z‖ = z.1 := norm_polarBase z.1 z.2 (hR.trans hz)
    apply periodic_eq_of_polarMap_eq (z := polarLift (polarMap z))
      (w := z) (by change 0 < ‖polarMap z‖; rw [hn]; exact hR.trans hz) (hR.trans hz)
      (polarMap_polarLift _)
    change Function.Periodic (fun θ ↦ v (‖polarMap z‖, θ)) (2 * Real.pi)
    rw [hn]
    exact hp z.1 hz
  have hcu (x : WithLp 2 (ℝ × ℝ)) (hx : R < ‖x‖) : ContDiffAt ℝ 2 u x := by
    let z := polarLift x
    have hz : R < z.1 := hx
    obtain ⟨e, hze, hsub, he, _, hci⟩ := exists_local_inverse hR hz
    have hxe : x ∈ e.target := by
      have h := e.map_source hze
      rw [he z, polarMap_polarLift] at h
      exact h
    have heq : u =ᶠ[𝓝 x] (v ∘ e.symm) := by
      filter_upwards [e.open_target.mem_nhds hxe] with y hy
      have hPy : polarMap (e.symm y) = y := (he _).symm.trans (e.right_inv hy)
      simpa only [Function.comp_apply, hPy] using hread (e.symm y) (hsub (e.map_target hy))
    exact ((hv.contDiffAt (hU.mem_nhds (hsub (e.map_target hxe)))).comp x
      (hci.contDiffAt (e.open_target.mem_nhds hxe))).congr_of_eventuallyEq heq
  refine ⟨u, (fun x hx ↦ (hcu x hx).contDiffWithinAt), hread, ?_⟩
  intro x hx
  let z := polarLift x
  have hz : R < z.1 := hx
  have hpx : polarMap z = x := polarMap_polarLift x
  have hu := (hcu x hx).differentiableAt (by norm_num)
  have huP : DifferentiableAt ℝ u (polarMap z) := by rw [hpx]; exact hu
  have hc := huP.hasFDerivAt.comp z
    ((contDiff_polarMap.contDiffAt).differentiableAt (by norm_num)).hasFDerivAt
  have heq : v =ᶠ[𝓝 z] (u ∘ polarMap) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact (hread y hy).symm
  have hd := (hc.congr_of_eventuallyEq heq).unique (hdv z hz)
  rw [hpx] at hd
  apply hu.hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨b, hb⟩ := fderiv_polarMap_surjective (hR.trans hz) a
  have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L b) hd
  simpa only [ContinuousLinearMap.comp_apply, hb] using h

end SteklovLean.PolarPrimitiveDescent

/-- info: 'SteklovLean.PolarPrimitiveDescent.exists_contDiffOn_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PolarPrimitiveDescent.exists_contDiffOn_primitive
