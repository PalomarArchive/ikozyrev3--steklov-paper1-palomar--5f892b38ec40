module

public import SteklovLean.PlanarFluxReflection
public import SteklovLean.FlatOddReflection

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace SteklovLean.PlanarFluxReflectionGlue
open PlanarFluxReflection

def glued (V : Plane → Plane) (z : Plane) : Plane :=
  if 0 ≤ z.1 then V z else extension V z

/-- The actual piecewise extension retains the original full derivative
at the boundary of the positive half-plane. -/
theorem hasFDerivAt_boundary {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hz : z.1 = 0) (hV : HasFDerivAt V D z) :
    HasFDerivAt (glued V) D z :=
  FlatOddReflection.hasFDerivAt_ite_of_eq hV (hasFDerivAt_extension_boundary hz hV)
    (extension_eq_on_boundary V z hz).symm

private theorem contDiff_extension {V : Plane → Plane} (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (extension V) := by
  have h (k : ℝ) : ContDiff ℝ 1 (reflected k V) :=
    (piola k).contDiff.comp (hV.comp (reflect k).contDiff)
  exact ((h 1 |>.const_smul (6 : ℝ)).sub (h 2 |>.const_smul (8 : ℝ))).add
    (h 3 |>.const_smul (3 : ℝ))

/-- C1 regularity of the whole glued flux follows from matching its first
jets; no divergence assumption on the original negative half-plane is needed. -/
theorem contDiff_glued {V : Plane → Plane} (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (glued V) := by
  have he := contDiff_extension hV
  let D : Plane → Plane →L[ℝ] Plane := fun z ↦
    if 0 ≤ z.1 then fderiv ℝ V z else fderiv ℝ (extension V) z
  have hd (z : Plane) : HasFDerivAt (glued V) (D z) z := by
    by_cases hz : z.1 = 0
    · simpa [D, hz] using hasFDerivAt_boundary hz ((hV.differentiable (by norm_num) z).hasFDerivAt)
    · by_cases hp : 0 < z.1
      · have hloc : glued V =ᶠ[𝓝 z] V := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with y hy
          simp [glued, hy.le]
        simpa [D, hp.le] using ((hV.differentiable (by norm_num) z).hasFDerivAt.congr_of_eventuallyEq hloc)
      · have hn : z.1 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        have hloc : glued V =ᶠ[𝓝 z] extension V := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hn] with y hy
          simp [glued, not_le.mpr hy]
        simpa [D, not_le.mpr hn] using ((he.differentiable (by norm_num) z).hasFDerivAt.congr_of_eventuallyEq hloc)
  have hc : Continuous D := by
    apply continuous_if
    · intro z hz
      have hz0 : z.1 = 0 := (frontier_le_subset_eq continuous_const continuous_fst hz).symm
      exact (hasFDerivAt_extension_boundary hz0 ((hV.differentiable (by norm_num) z).hasFDerivAt)).fderiv.symm
    · exact (hV.continuous_fderiv (by norm_num)).continuousOn
    · exact (he.continuous_fderiv (by norm_num)).continuousOn
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  exact ⟨D, ⟨univ, Filter.univ_mem, fun y _ ↦ hd y⟩, (contDiff_zero.mpr hc).contDiffAt⟩

/-- On the original side the glued flux has exactly the original divergence,
including at the interface. -/
theorem divergence_nonneg {V : Plane → Plane} {z : Plane} (hz : 0 ≤ z.1)
    (hV : DifferentiableAt ℝ V z) :
    divergence (fderiv ℝ (glued V) z) = divergence (fderiv ℝ V z) := by
  by_cases hz0 : z.1 = 0
  · rw [(hasFDerivAt_boundary hz0 hV.hasFDerivAt).fderiv]
  · have hp : 0 < z.1 := lt_of_le_of_ne hz (Ne.symm hz0)
    have hloc : glued V =ᶠ[𝓝 z] V := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with y hy
      simp [glued, hy.le]
    rw [hloc.fderiv_eq]

/-- At a negative-side point only the three reflected positive-side readings
are needed to prove zero divergence of the glued extension. -/
theorem divergence_negative {V : Plane → Plane} {z : Plane} (hz : z.1 < 0)
    (h1 : DifferentiableAt ℝ V (reflect 1 z))
    (h2 : DifferentiableAt ℝ V (reflect 2 z))
    (h3 : DifferentiableAt ℝ V (reflect 3 z))
    (hd1 : divergence (fderiv ℝ V (reflect 1 z)) = 0)
    (hd2 : divergence (fderiv ℝ V (reflect 2 z)) = 0)
    (hd3 : divergence (fderiv ℝ V (reflect 3 z)) = 0) :
    divergence (fderiv ℝ (glued V) z) = 0 := by
  have hloc : glued V =ᶠ[𝓝 z] extension V := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with y hy
    simp [glued, not_le.mpr hy]
  rw [hloc.fderiv_eq]
  exact divergence_extension h1 h2 h3 hd1 hd2 hd3

end SteklovLean.PlanarFluxReflectionGlue

/-- info: 'SteklovLean.PlanarFluxReflectionGlue.hasFDerivAt_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflectionGlue.hasFDerivAt_boundary

/-- info: 'SteklovLean.PlanarFluxReflectionGlue.contDiff_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflectionGlue.contDiff_glued

/-- info: 'SteklovLean.PlanarFluxReflectionGlue.divergence_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflectionGlue.divergence_nonneg

/-- info: 'SteklovLean.PlanarFluxReflectionGlue.divergence_negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxReflectionGlue.divergence_negative
