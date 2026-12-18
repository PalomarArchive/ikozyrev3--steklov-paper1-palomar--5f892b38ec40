module

public import SteklovLean.HalfSpaceScalarExtension
public import SteklovLean.ChartDerivComp

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.HalfSpaceChartJet
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

set_option backward.isDefEq.respectTransparency false in
/-- On an open chart domain, extension derivatives agree with intrinsic jets
at every positive-side point, including its boundary. -/
theorem derivative_axis {f : M → ℝ} (c : M) {U : Set Plane} (hU : IsOpen U)
    {z : Plane} (hz : z ∈ positive ∩ U)
    (htarget : fromPair e z ∈ (extChartAt I c).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f ((extChartAt I c).symm (fromPair e z)))
    {g : Plane → ℝ} (hg : DifferentiableAt ℝ g z)
    (heq : EqOn g (fun y ↦ f ((extChartAt I c).symm (fromPair e y))) (positive ∩ U))
    (i : Fin 2) :
    fderiv ℝ g z (Basis.finTwoProd ℝ i) =
      mvfderiv I f ((extChartAt I c).symm (fromPair e z))
        (ImmersionChartConormal.axis (halfSpaceBasis e) c i
          ((extChartAt I c).symm (fromPair e z))) := by
  let q := (extChartAt I c).symm (fromPair e z)
  let D : E →L[ℝ] ℝ := (mvfderiv I f q : E →L[ℝ] ℝ).comp (tangentCoordChange I c q q)
  have hq : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt I c).map_target htarget
  have hm : MapsTo (fromPair e) positive (range I) := by
    intro y hy
    change y ∈ (fromPair e) ⁻¹' range I
    rwa [HalfSpaceBoundaryPrimitive.preimage_range e]
  have hd : HasFDerivWithinAt (f ∘ (extChartAt I c).symm) D (range I) (fromPair e z) := by
    have h := ChartDerivComp.hasFDerivWithinAt_comp_chart I hq hf
    simpa only [q, (extChartAt I c).right_inv htarget] using h
  have ht := hd.comp z (fromPair e).hasFDerivAt.hasFDerivWithinAt hm
  have ht' := (ht.mono (show positive ∩ U ⊆ positive from inter_subset_left)).congr
    (fun y hy ↦ heq hy) (heq hz)
  have hpos : UniqueDiffOn ℝ positive := by
    have he : positive = (Ici (0 : ℝ)).prod (univ : Set ℝ) := by
      ext y
      change (0 ≤ y.1) ↔ (0 ≤ y.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hu := hpos.inter hU z hz
  have he : fderiv ℝ g z = D.comp (fromPair e).toContinuousLinearMap :=
    (hg.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu).symm.trans (ht'.fderivWithin hu)
  have ha : fromPair e (Basis.finTwoProd ℝ i) = halfSpaceBasis e i :=
    DFunLike.congr_fun (basis_eq e) i
  rw [he]
  change mvfderiv I f q (chartFrame I c q (fromPair e (Basis.finTwoProd ℝ i))) = _
  rw [ha, chartFrame_eq_symmL I hq]
  rfl

end SteklovLean.HalfSpaceChartJet

/-- info: 'SteklovLean.HalfSpaceChartJet.derivative_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceChartJet.derivative_axis
