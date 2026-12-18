module

public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Replace a local C² reading by a globally C² reading with exactly the
same germ. This is used only before the ambient inverse function theorem. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace Palomar.Paper1.BridgeV2
variable {n : ℕ}

theorem exists_global_reading_of_contDiffAt {f : Plane → (EuclideanSpace ℝ (Fin n))} {x : Plane}
    (hf : ContDiffAt ℝ 2 f x) :
    ∃ g : Plane → (EuclideanSpace ℝ (Fin n)), ContDiff ℝ 2 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨U, hU, hlocal⟩ := hf.contDiffOn (m := 2) (by norm_num) (by norm_num)
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hxV)
  let θ : ContDiffBump x :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupport : tsupport θ ⊆ V := by
    rw [θ.tsupport_eq]
    intro y hy
    apply hball
    apply Metric.mem_ball.mpr
    apply lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
    dsimp [θ]
    linarith
  refine ⟨fun y ↦ θ y • f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport θ
    · exact (θ.contDiffAt : ContDiffAt ℝ 2 θ y).smul
        ((hlocal.mono hVU).contDiffAt (hVopen.mem_nhds (hsupport hy)))
    · have hz := notMem_tsupport_iff_eventuallyEq.mp hy
      apply (contDiffAt_const (c := (0 : (EuclideanSpace ℝ (Fin n))))).congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      simp [hz]
  · filter_upwards [θ.eventuallyEq_one] with y hy
    simp only [hy, one_smul, Pi.one_apply]

end Palomar.Paper1.BridgeV2
