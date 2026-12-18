module

public import SteklovLean.AmbientLinearBoundaryCauchy
public import SteklovLean.BoundaryCombinationFlux
public import SteklovLean.HalfSpaceChartJet
public import SteklovLean.HalfSpaceDivergenceExpansion
public import SteklovLean.BoundaryFluxCoefficients

@[expose] public section

noncomputable section
open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.BoundaryCombinationReading
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The literal ambient linear functional associated with the coordinate coefficients. -/
def linear (α : Fin 3 → ℝ) : Ambient3 →L[ℝ] ℝ := ∑ a, α a • ambientCoordinate a

/-- The induced principal matrix in the actual linear planar reading. -/
def matrix (F : C2Immersion (M := M) I) (c : M) (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ImmersionFluxDerivatives.fluxCoeff F (halfSpaceBasis e) c i j
    ((extChartAt I c).symm (fromPair e z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] in
/-- Differentiation of the original ambient combination retains exactly its
coordinate coefficients and the original immersion differential. -/
theorem differential (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ) (p : M)
    (w : TangentSpace I p) :
    mvfderiv I (fun q ↦ linear α (F.toFun q)) p w =
      ∑ a, α a * coordinateDifferential F a p w := by
  rw [AmbientLinearBoundaryCauchy.differential_linear e F]
  simp [linear, coordinateDifferential_eq]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- The coefficient-gradient flux of any agreeing extension is the same
linear combination of genuine coordinate fluxes, including on the boundary. -/
theorem flux_eq (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ) (c : M)
    {U : Set Plane} (hU : IsOpen U) {z : Plane} (hz : z ∈ positive ∩ U)
    (htarget : fromPair e z ∈ (extChartAt I c).target)
    {u : Plane → ℝ} (hu : DifferentiableAt ℝ u z)
    (heq : EqOn u (fun y ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e y)))) (positive ∩ U))
    (i : Fin 2) :
    HalfSpaceDivergenceExpansion.flux (matrix e F c) u i z =
      (if i = 0 then (BoundaryCombinationFlux.flux F (fromPair e) c α z).1
        else (BoundaryCombinationFlux.flux F (fromPair e) c α z).2) := by
  let q := (extChartAt I c).symm (fromPair e z)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ linear α (F.toFun p)) :=
    (linear α).contMDiff.comp F.contMDiff_two
  have hd (j : Fin 2) : fderiv ℝ u z (Module.Basis.finTwoProd ℝ j) =
      ∑ a, α a * coordinateDifferential F a q (axis (halfSpaceBasis e) c j q) := by
    rw [HalfSpaceChartJet.derivative_axis e c hU hz htarget
      (hf.mdifferentiableAt (by norm_num)) hu heq j]
    exact differential e F α q _
  unfold HalfSpaceDivergenceExpansion.flux
  simp_rw [hd]
  fin_cases i <;>
    simp [matrix, BoundaryCombinationFlux.flux, BoundaryFluxPlanarTransport.flux,
      HalfSpaceBoundaryPrimitive.basis_eq, BoundaryCoordinateFlux.flux,
      Fin.sum_univ_two, Fin.sum_univ_three, q] <;> ring

/-- The scalar extension satisfies the genuine divergence equation solely
from the original minimality and its coordinate reading. -/
theorem divergence_eq_zero (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ) (c : M)
    (hE : Module.finrank ℝ E = 2) (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt I c).target)
    (heq : EqOn u (fun y ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e y)))) (positive ∩ U))
    {z : Plane} (hz : z ∈ U) (hz0 : 0 < z.1) :
    (∑ i, fderiv ℝ (HalfSpaceDivergenceExpansion.flux (matrix e F c) u i) z
      (Basis.finTwoProd ℝ i)) = 0 := by
  let V := BoundaryCombinationFlux.flux F (fromPair e) c α
  have hn : positive ∩ U ∈ 𝓝 z := inter_mem
    (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz0)
      (fun y hy ↦ (show 0 ≤ y.1 from hy.le))) (hU.mem_nhds hz)
  have hread (i : Fin 2) : HalfSpaceDivergenceExpansion.flux (matrix e F c) u i =ᶠ[𝓝 z]
      (fun y ↦ if i = 0 then (V y).1 else (V y).2) := by
    filter_upwards [hn] with y hy
    exact flux_eq e F α c hU hy (htarget y hy)
      ((hu.contDiffAt (hU.mem_nhds hy.2)).differentiableAt (by norm_num)) heq i
  have hV : DifferentiableAt ℝ V z :=
    ((BoundaryCombinationFlux.contDiffOn_flux F (fromPair e) c α).mono htarget).contDiffAt hn
      |>.differentiableAt (by norm_num)
  have hzI : fromPair e z ∈ interior (range I) := by
    have hopen : IsOpen (fromPair e '' {y : Plane | 0 < y.1}) :=
      (fromPair e).toHomeomorph.isOpenMap _ (isOpen_lt continuous_const continuous_fst)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (hopen.mem_nhds ⟨z, hz0, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ (fromPair e) ⁻¹' range I
    rw [HalfSpaceBoundaryPrimitive.preimage_range e]
    exact (show 0 < y.1 from hy).le
  have hdiv := BoundaryCombinationFlux.divergence_eq_zero F (fromPair e) c α hE hminimal
    ⟨htarget z ⟨hz0.le, hz⟩, hzI⟩
  simp_rw [(hread _).fderiv_eq]
  simpa [Fin.sum_univ_two, hV.hasFDerivAt.fst.fderiv, hV.hasFDerivAt.snd.fderiv,
    divergence, V] using hdiv

/-- For a C2 extension of an original coordinate combination, minimality
supplies all PDE and coefficient inputs needed for C2 extension by zero. -/
theorem contDiffOn_zero_extension (F : C2Immersion (M := M) I) (α : Fin 3 → ℝ) (c : M)
    (hE : Module.finrank ℝ E = 2) (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt I c).target)
    (heq : EqOn u (fun y ↦ linear α (F.toFun ((extChartAt I c).symm (fromPair e y)))) (positive ∩ U))
    (hzero : ∀ z ∈ U, z.1 = 0 → u z = 0 ∧ fderiv ℝ u z = 0) :
    ContDiffOn ℝ 2 (FlatZeroExtension.extend u) U := by
  apply HalfSpaceDivergenceExpansion.contDiffOn_zero_extension hU hu hzero (matrix e F c)
  · intro i j
    exact (BoundaryFluxCoefficients.contDiffOn_target F (halfSpaceBasis e) c i j).comp
      (fromPair e).contDiff.contDiffOn htarget
  · intro z hz hz0
    have ht := htarget z ⟨by change 0 ≤ z.1; simp [hz0], hz⟩
    have hp : (extChartAt I c).symm (fromPair e z) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target ht
    exact (BoundaryFluxCoefficients.normal_pos F (halfSpaceBasis e) c hp).ne'
  · intro z hz hz0
    exact divergence_eq_zero e F α c hE hminimal hU hu htarget heq hz hz0

end SteklovLean.BoundaryCombinationReading

/-- info: 'SteklovLean.BoundaryCombinationReading.differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationReading.differential

/-- info: 'SteklovLean.BoundaryCombinationReading.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationReading.flux_eq

/-- info: 'SteklovLean.BoundaryCombinationReading.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationReading.divergence_eq_zero

/-- info: 'SteklovLean.BoundaryCombinationReading.contDiffOn_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryCombinationReading.contDiffOn_zero_extension
