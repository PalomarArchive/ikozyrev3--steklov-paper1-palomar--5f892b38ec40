module

public import SteklovLean.Palomar.Paper1.BridgeV2.Definitions
public import SteklovLean.Palomar.Paper1.Bridge.BoundaryExtension
public import SteklovLean.FixedBoundaryScalarExtension

@[expose] public section

/-! B1: actual ambient C² extensions from the geometric input at boundary
points. No already assembled C2Immersion is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace Palomar.Paper1.BridgeV2

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n)

/-- Every physical coordinate is C² on the original manifold with boundary. -/
theorem coordinate_contMDiff_two (i : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ S.position p i) := by
  let π : (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hc : ContMDiff 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ π := π.contDiff.contMDiff
  exact (hc.comp S.smooth).of_le (by simp)

open Palomar.Paper1.Bridge (identity_halfSpace_model)

/-- A single boundary half-ball extends all three actual coordinates and
therefore the ambient position, prior to construction of a normal form. -/
theorem exists_position_boundary_extension
    (p : M) (hp : p ∈ I.boundary M) :
    let e := ContinuousLinearEquiv.refl ℝ Plane
    let L := SteklovLean.HalfSpaceBoundaryPrimitive.fromPair e
    let x := L.symm (extChartAt I p p)
    ∃ r > 0,
      (∀ z ∈ SteklovLean.PlanarFluxOneSided.positive ∩ Metric.ball x r,
        L z ∈ (extChartAt I p).target) ∧
      ∃ A : (ℝ × ℝ) → (EuclideanSpace ℝ (Fin n)),
        ContDiffOn ℝ 2 A (Metric.ball x r) ∧
        EqOn A (fun z ↦ S.position ((extChartAt I p).symm (L z)))
          (SteklovLean.PlanarFluxOneSided.positive ∩ Metric.ball x r) := by
  let e := ContinuousLinearEquiv.refl ℝ Plane
  have hdata := SteklovLean.FixedBoundaryScalarExtension.exists_extension_domain e p
    (by simpa only [e, identity_halfSpace_model] using hp)
  simp only [e, identity_halfSpace_model] at hdata
  obtain ⟨r, hr, htarget, hscalar⟩ := hdata
  refine ⟨r, hr, htarget, ?_⟩
  have hext := fun i : Fin n ↦ hscalar (fun q ↦ S.position q i)
    (coordinate_contMDiff_two S i)
  choose g hg heq using hext
  let V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  refine ⟨fun z ↦ V (fun i ↦ g i z), ?_, ?_⟩
  · exact V.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hg)
  · intro z hz
    ext i
    exact heq i hz

end Palomar.Paper1.BridgeV2
