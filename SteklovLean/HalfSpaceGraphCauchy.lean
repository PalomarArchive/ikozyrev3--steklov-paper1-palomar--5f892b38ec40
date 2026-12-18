module

public import SteklovLean.BoundaryFourierGraphEstimate

@[expose] public section

/-!
# Vanishing graph energy of differences of smooth approximations

The seven interior L² convergences imply that the graph energy of two late
approximations tends to zero. All L² representatives and derivative identities
used here are those of the given actual smooth approximation.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceGraphCauchy

open HalfSpaceW22Extension HalfSpaceInwardMollifier HalfSpaceW22SeamClosure
open SmoothBoundaryFourierJet BoundaryFourierGraphEstimate

theorem coordDeriv_sub {f g : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    coordDeriv (f - g) i = coordDeriv f i - coordDeriv g i := by
  funext x
  simp only [coordDeriv, fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), sub_apply, Pi.sub_apply]

theorem coordDeriv_second_sub {f g : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : Fin 2) :
    coordDeriv (coordDeriv (f - g) i) j =
      coordDeriv (coordDeriv f i) j - coordDeriv (coordDeriv g i) j := by
  rw [coordDeriv_sub hf hg i, coordDeriv_sub (coordDeriv_contDiff hf i) (coordDeriv_contDiff hg i) j]

private theorem tendsto_toLp {u : ℕ → CoordinatePlane → ℝ} {v : CoordinatePlane → ℝ}
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict upperHalfPlane))
    (hv : MemLp v 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - v x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  exact h

/-- Joint late-index convergence for the genuine real L² energy. -/
theorem upperL2Energy_sub_tendsto {u : ℕ → CoordinatePlane → ℝ} {v : CoordinatePlane → ℝ}
    (hu : ∀ n, MemLp (u n) 2 (volume.restrict upperHalfPlane))
    (hv : MemLp v 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - v x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ ↦ upperL2Energy (u p.1 - u p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hU := tendsto_toLp hu hv h
  have hp := ((hU.comp tendsto_fst).sub (hU.comp tendsto_snd)).norm.pow 2
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
  simpa only [upperL2Energy, comp_def, Pi.sub_apply, ← MemLp.toLp_sub, Lp.norm_toLp] using hp

private theorem compact_memLp {f : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp f 2 (volume.restrict upperHalfPlane) :=
  (hf.continuous.memLp_of_hasCompactSupport hc).restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (A : InteriorApprox f g h)

/-- All seven slots in the smooth approximations are genuine L² functions. -/
theorem seq_jet_memLp (n : ℕ) :
    MemLp (A.seq n) 2 (volume.restrict upperHalfPlane) ∧
    (∀ i : Fin 2, MemLp (coordDeriv (A.seq n) i) 2 (volume.restrict upperHalfPlane)) ∧
    (∀ i j : Fin 2, MemLp (coordDeriv (coordDeriv (A.seq n) i) j) 2
      (volume.restrict upperHalfPlane)) := by
  have hc (i : Fin 2) : HasCompactSupport (coordDeriv (A.seq n) i) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n) (coordinateAxis i)
  refine ⟨compact_memLp (A.seq_contDiff n) (A.seq_hasCompactSupport n),
    fun i ↦ compact_memLp (coordDeriv_contDiff (A.seq_contDiff n) i) (hc i), ?_⟩
  exact fun i j ↦ compact_memLp (coordDeriv_contDiff (coordDeriv_contDiff (A.seq_contDiff n) i) j)
    (EuclideanClosable.hasCompactSupport_fderiv_apply (hc i) (coordinateAxis j))

/-- Smooth density supplies vanishing energy of all seven difference slots,
with both approximation indices independently tending to infinity. -/
theorem upperJetEnergy_sub_tendsto :
    Tendsto (fun p : ℕ × ℕ ↦ upperJetEnergy (A.seq p.1 - A.seq p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hv := upperL2Energy_sub_tendsto (fun n ↦ (seq_jet_memLp A n).1)
    A.value_memLp A.tendsto_value
  have hg (i : Fin 2) := upperL2Energy_sub_tendsto (fun n ↦ (seq_jet_memLp A n).2.1 i)
    (A.first_memLp i) (A.tendsto_first i)
  have hh (i j : Fin 2) := upperL2Energy_sub_tendsto (fun n ↦ (seq_jet_memLp A n).2.2 i j)
    (A.second_memLp i j) (A.tendsto_second i j)
  have hgs := tendsto_finsetSum Finset.univ (fun i _ ↦ hg i)
  have hhs := tendsto_finsetSum Finset.univ
    (fun i _ ↦ tendsto_finsetSum Finset.univ (fun j _ ↦ hh i j))
  have H := (hv.add hgs).add hhs
  simp only [Finset.sum_const_zero, add_zero] at H
  simp_rw [upperJetEnergy, coordDeriv_second_sub (A.seq_contDiff _) (A.seq_contDiff _),
    coordDeriv_sub (A.seq_contDiff _) (A.seq_contDiff _)]
  exact H

/-- Uniform graph estimates turn the interior Cauchy energy into vanishing
fractional Fourier energy of the boundary differences. -/
theorem boundary_difference_energies_tendsto {scale a : ℝ}
    (hb : ∀ k l : ℕ, GraphBoundaryEstimates (A.seq k - A.seq l) scale a) :
    Tendsto (fun p : ℕ × ℕ ↦ ∑' n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ ((3 : ℝ) / 2) * ‖coeff (A.seq p.1 - A.seq p.2) scale n 0‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun p : ℕ × ℕ ↦ ∑' n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        ‖coeff (coordDeriv (A.seq p.1 - A.seq p.2) 0) scale n 0‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have H := (upperJetEnergy_sub_tendsto A).const_mul (graphTraceConstant scale a)
  simp only [mul_zero] at H
  constructor
  · exact squeeze_zero (fun p ↦ tsum_nonneg (fun n ↦ by positivity))
      (fun p ↦ (hb p.1 p.2).2.2.1) H
  · exact squeeze_zero (fun p ↦ tsum_nonneg (fun n ↦ by positivity))
      (fun p ↦ (hb p.1 p.2).2.2.2) H

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.coordDeriv_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordDeriv_sub

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.coordDeriv_second_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordDeriv_second_sub

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.upperL2Energy_sub_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperL2Energy_sub_tendsto

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.seq_jet_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seq_jet_memLp

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.upperJetEnergy_sub_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms upperJetEnergy_sub_tendsto

/-- info: 'SteklovLean.HalfSpaceGraphCauchy.boundary_difference_energies_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary_difference_energies_tendsto

end SteklovLean.HalfSpaceGraphCauchy
