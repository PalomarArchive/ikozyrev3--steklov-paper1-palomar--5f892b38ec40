module

public import SteklovLean.BoundaryRobinPhysicalEnergy
public import SteklovLean.RobinInteriorEnergyPropagation
public import SteklovLean.InteriorRectangleNeighborhood
public import Mathlib.Topology.Connected.Clopen
public import SteklovLean.InteriorOpenOverlapEstimate
public import SteklovLean.InteriorPhysicalMeasureOverlap
public import SteklovLean.InteriorRectanglePhysicalIntegral

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinComponentEnergyControl
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open ImmersionCoordinates ImmersionChartFlux ImmersionPullbackMetric
open BoundaryInteriorAtlas
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- Every point in a component meeting the boundary has a compact neighbourhood
controlled by original gradient energy plus actual boundary L2 mass. The scalar
may have a nonzero trace; reachability follows from an open-and-closed argument. -/
theorem exists_neighbourhood (F : C2Immersion (M := M) I)
    (A : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M)) (k : M)
    (hcomponent : ∃ b ∈ connectedComponent k, b ∈ (I).boundary M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    let ν := FullChartGlobalBoundaryMeasure.boundaryMeasure e A F hb
    ∃ B : Set M, IsCompact B ∧ k ∈ interior B ∧ ∃ C > 0,
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
          (∫ x in B, (f x)^2 ∂μ) ≤ C * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν) := by
  intro g instMetric instContinuous μ ν
  let Good := fun B : Set M ↦ ∃ C > 0,
    ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f → HasCompactSupport f →
      (∫ x in B, (f x)^2 ∂μ) ≤ C * ((∫ x, ‖ContGrad.grad I f x‖^2 ∂μ) + ∫ x, (f x)^2 ∂ν)
  let G : Set M := {x | ∃ B : Set M, IsCompact B ∧ x ∈ interior B ∧ Good B}
  have hopen : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨B,hB,hx,hgood⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      (fun y hy ↦ ⟨B,hB,hy,hgood⟩)
  have hboundary : (I).boundary M ⊆ G := by
    intro x hx
    exact BoundaryRobinPhysicalEnergy.exists_neighbourhood e F A hb x hx
  have hclosed : IsClosed G := by
    apply isClosed_of_closure_subset
    intro x hx
    rcases (I).isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · obtain ⟨p,r,hr,hT,hcentre,hcompact,hnhds,huniv⟩ :=
        InteriorRectangleNeighborhood.exists_rectangle e x hi isOpen_univ (mem_univ x)
      let q := fun z : ℝ × ℝ ↦ (extChartAt I x).symm (fromPair e (p+z))
      have hsmall : q '' ((Icc (r/2) (3*r/2)).prod (Icc (r/2) (3*r/2))) ∈ 𝓝 x := by
        have hN := InteriorOverlapRectangle.image_mem_nhds e x p (r/2) (3*r/2) (r/2) (3*r/2)
          (z := (r,r)) ⟨by dsimp; linarith,by dsimp; linarith⟩
          ⟨by dsimp; linarith,by dsimp; linarith⟩
          (interior_subset (hT (r,r) ⟨⟨hr.le,by linarith⟩,⟨hr.le,by linarith⟩⟩))
        change q '' ((Icc (r/2) (3*r/2)).prod (Icc (r/2) (3*r/2))) ∈ 𝓝 (q (r,r)) at hN
        change q (r,r) = x at hcentre
        rwa [hcentre] at hN
      obtain ⟨y,hyS,hyG⟩ := (mem_closure_iff_nhds.mp hx) _ hsmall
      obtain ⟨z,hz,rfl⟩ := hyS
      obtain ⟨B,hB,hyB,hgood⟩ := hyG
      have hxz : z.1 ∈ Ioo 0 (2*r) := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
      have hyz : z.2 ∈ Ioo 0 (2*r) := ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
      have H := RobinInteriorEnergyPropagation.propagate e F A hb x p (2*r) (2*r) hT hB hxz hyz hyB hgood
      exact ⟨q '' ((Icc 0 (2*r)).prod (Icc 0 (2*r))),hcompact,
        mem_interior_iff_mem_nhds.mpr hnhds,H⟩
    · exact hboundary hb
  obtain ⟨b,hbk,hb⟩ := hcomponent
  have hsub : connectedComponent k ⊆ G :=
    isPreconnected_connectedComponent.subset_isClopen ⟨hclosed,hopen⟩ ⟨b,hbk,hboundary hb⟩
  exact hsub mem_connectedComponent

end SteklovLean.RobinComponentEnergyControl

/-- info: 'SteklovLean.RobinComponentEnergyControl.exists_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinComponentEnergyControl.exists_neighbourhood
