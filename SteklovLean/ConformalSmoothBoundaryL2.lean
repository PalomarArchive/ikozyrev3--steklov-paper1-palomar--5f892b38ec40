module

public import SteklovLean.ConformalBoundaryMeasure
public import SteklovLean.ConformalSmoothBoundaryData

@[expose] public section

/-! # Faithful physical L2 realization of smooth boundary functions

A constructed smooth extension proves integrability of the actual boundary
function. The L2 representative is its zero extension off the boundary;
that extension is not asserted continuous on the ambient surface. The
intrinsic length measure detects every nonzero smooth boundary function.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalSmoothBoundaryL2
open ConformalSmoothBoundaryData ConformalDirichletModelTransport
open ConformalBoundaryMeasure

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The extension is a proved construction for the coordinate-defined carrier. -/
theorem exists_extension (f : smoothBoundaryData (M := M)) :
    ∃ F : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F ∧
      EqOn F (zeroExtension f.1) ((𝓡∂ 2).boundary M) := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) M
  exact ConformalDirichletModelTransport.exists_smooth_extension (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ _) trans_refl_eq.symm f.property

variable (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
  (fun q : M ↦ TangentSpace (𝓡∂ 2) q)) (hb : IsCompact ((𝓡∂ 2).boundary M))

/-- Compact boundary and the constructed finite length measure suffice;
the original surface need not be compact or the scalar globally bounded. -/
theorem memLp_of_continuous {F : M → ℝ} (hF : Continuous F) : MemLp F 2 (measure g hb) := by
  obtain ⟨C, hC⟩ := hb.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C ((ae_mem_boundary g hb).mono hC)

theorem memLp_zeroExtension (f : smoothBoundaryData (M := M)) :
    MemLp (zeroExtension f.1) 2 (measure g hb) := by
  obtain ⟨F, hF, heq⟩ := exists_extension f
  exact (memLp_of_continuous g hb hF.continuous).ae_eq ((ae_mem_boundary g hb).mono heq)

/-- Actual smooth boundary functions as classes for actual intrinsic length. -/
def toL2 : smoothBoundaryData (M := M) →ₗ[ℝ] Lp ℝ 2 (measure g hb) where
  toFun f := (memLp_zeroExtension g hb f).toLp (zeroExtension f.1)
  map_add' f h := by
    apply Lp.ext
    filter_upwards [(memLp_zeroExtension g hb (f + h)).coeFn_toLp,
      Lp.coeFn_add ((memLp_zeroExtension g hb f).toLp _) ((memLp_zeroExtension g hb h).toLp _),
      (memLp_zeroExtension g hb f).coeFn_toLp, (memLp_zeroExtension g hb h).coeFn_toLp]
      with q hsum hadd hf hh
    rw [hsum, hadd]
    simp only [Pi.add_apply]
    rw [hf, hh]
    exact congrFun (map_add zeroExtension f.1 h.1) q
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_zeroExtension g hb (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_zeroExtension g hb f).toLp _),
      (memLp_zeroExtension g hb f).coeFn_toLp] with q hs hsm hf
    simp only [RingHom.id_apply]
    rw [hs, hsm]
    simp only [Pi.smul_apply]
    rw [hf]
    exact congrFun (map_smul zeroExtension a f.1) q

theorem toL2_ae (f : smoothBoundaryData (M := M)) :
    (toL2 g hb f : M → ℝ) =ᵐ[measure g hb] zeroExtension f.1 :=
  (memLp_zeroExtension g hb f).coeFn_toLp

/-- Passing to the L2 quotient loses no smooth physical boundary functions. -/
theorem toL2_injective : Function.Injective (toL2 g hb) := by
  intro f h heq
  have hzero : zeroExtension f.1 =ᵐ[measure g hb] zeroExtension h.1 := by
    filter_upwards [toL2_ae g hb f, toL2_ae g hb h] with q hf hh
    exact hf.symm.trans ((congrArg (fun v : Lp ℝ 2 (measure g hb) ↦ v q) heq).trans hh)
  obtain ⟨F, hF, hFb⟩ := exists_extension f
  obtain ⟨H, hH, hHb⟩ := exists_extension h
  have hFH : F =ᵐ[measure g hb] H := by
    filter_upwards [ae_mem_boundary g hb, hzero] with q hq he
    exact (hFb hq).trans (he.trans (hHb hq).symm)
  have hbEq := eqOn_of_ae_eq g hb hF.continuous hH.continuous hFH
  apply Subtype.ext
  funext q
  have he := (hFb q.2).symm.trans ((hbEq q.2).trans (hHb q.2))
  simpa only [zeroExtension_at_boundary] using he

/-- The physical boundary pairing, with no choice of coordinates remaining. -/
def pairing (f h : smoothBoundaryData (M := M)) : ℝ := inner ℝ (toL2 g hb f) (toL2 g hb h)

theorem pairing_eq_integral (f h : smoothBoundaryData (M := M)) :
    pairing g hb f h = ∫ q, zeroExtension f.1 q * zeroExtension h.1 q ∂measure g hb := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toL2_ae g hb f, toL2_ae g hb h] with q hf hh
  simp only [Real.inner_apply, hf, hh]

theorem pairing_self_pos {f : smoothBoundaryData (M := M)} (hf : f ≠ 0) :
    0 < pairing g hb f f := by
  apply real_inner_self_pos.mpr
  intro hzero
  exact hf (toL2_injective g hb (hzero.trans (map_zero _).symm))

end SteklovLean.ConformalSmoothBoundaryL2

/-- info: 'SteklovLean.ConformalSmoothBoundaryL2.toL2_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryL2.toL2_injective

/-- info: 'SteklovLean.ConformalSmoothBoundaryL2.pairing_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothBoundaryL2.pairing_eq_integral
