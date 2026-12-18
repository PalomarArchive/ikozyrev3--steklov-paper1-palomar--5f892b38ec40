module

public import SteklovLean.RiemannianPhysicalSobolevSpace
public import SteklovLean.ConformalBoundaryMeasure
public import SteklovLean.LocalizedHilbertTransport

@[expose] public section

/-! # Geometric boundary Sobolev presentations in an identified model

The data consist only of a chart cover, finite patches, smooth partition,
scale and the actual physical localization with its chart reading and
reconstruction. No PDE operator or inverse domain enters this definition.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundarySobolevPresentation
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (I : ModelWithCorners ℝ Model2 (EuclideanHalfSpace 2))
  (e : Model2 ≃L[ℝ] Model2) (hI : I = (𝓡∂ 2).transContinuousLinearEquiv e)
  [IsManifold I ∞ M] (ν : Measure M)

/-- All geometric witnesses behind the finite physical Sobolev condition. -/
def Presentation : Type _ := by
  subst I
  exact Σ C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e),
    Σ r : ℕ, Σ P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C,
    Σ Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P,
    Σ scale : ℝ, BoundaryMeasureSobolevSpace.Localization e C ν P Q scale

/-- Construct a genuine presentation from compact boundary geometry, even
when the ambient surface is noncompact. No operator is involved. -/
theorem exists_presentation [SecondCountableTopology M] [Nonempty M]
    (g : Bundle.ContMDiffRiemannianMetric I 1 Model2 (fun q : M ↦ TangentSpace I q))
    (hb : IsCompact (I.boundary M)) :
    Nonempty (Presentation I e hI (ConformalBoundaryMeasure.measureOf I e hI g hb)) := by
  subst I
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e)
  rw [ConformalBoundaryMeasure.measureOf_eq_boundaryMeasure e C]
  obtain ⟨r, P, Q, scale, _, _, ⟨A⟩⟩ :=
    RiemannianPhysicalSobolevSpace.exists_finite_localization e C g hb 0
  exact ⟨⟨C, r, P, Q, scale, A⟩⟩

namespace Presentation
variable {I e hI ν} (A : Presentation I e hI ν)

def size : ℕ := by
  subst I
  exact A.2.1

def localize : Lp ℝ 2 ν →L[ℝ] (Fin A.size → BoundaryRealL2.CircleL2) := by
  subst I
  exact A.2.2.2.2.2.localize

def reconstruct : (Fin A.size → BoundaryRealL2.CircleL2) →L[ℝ] Lp ℝ 2 ν := by
  subst I
  exact A.2.2.2.2.2.reconstruct

theorem left_inverse : A.reconstruct.comp A.localize = ContinuousLinearMap.id ℝ (Lp ℝ 2 ν) := by
  subst I
  exact A.2.2.2.2.2.left_inverse

/-- Local Sobolev compatibility in the actual physical L² space. -/
abbrev Space {s : ℝ} (hs : 0 ≤ s) :=
  LocalizedHilbertGraph.graph (G := FiniteCircleSobolevSynthesis.Data A.size s)
    A.localize (FiniteCircleSobolevSynthesis.synthesis hs A.size)

def physical {s : ℝ} (hs : 0 ≤ s) : A.Space hs →L[ℝ] Lp ℝ 2 ν :=
  LocalizedHilbertGraph.physical _ _

/-- Independent finite-chart regularity, using the original Fourier carriers. -/
def IsH1 (x : Lp ℝ 2 ν) : Prop :=
  ∀ i, ∃ f : BoundaryCircle.ConjugateSymmetricFiniteHs Unit 1,
    FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) f = A.localize x i

theorem mem_range_physical_iff (x : Lp ℝ 2 ν) :
    x ∈ Set.range (A.physical (by norm_num : (0 : ℝ) ≤ 1)) ↔ A.IsH1 x := by
  subst I
  exact A.2.2.2.2.2.mem_range_physical (by norm_num) x

/-- Actual chart point at each circular localization parameter. -/
def point : Fin A.size → AddCircle (2 * Real.pi) → M := by
  subst I
  exact fun i θ ↦ FullChartBoundaryParameter.physicalPoint e
    (A.2.2.1 i).modelPoint (A.1.centres (A.2.2.1 i).chartIndex)
    (BoundaryLinePeriodization.parameter A.2.2.2.2.1 θ)

/-- The original smooth partition weight at the same parameter. -/
def weight : Fin A.size → AddCircle (2 * Real.pi) → ℝ := by
  subst I
  exact fun i θ ↦ FullChartBoundaryLocalizationSystem.weight e A.1 A.2.2.1 A.2.2.2.1 i
    (BoundaryLinePeriodization.parameter A.2.2.2.2.1 θ)

/-- Literal weighted chart reading for every physical representative. -/
theorem reading (x : Lp ℝ 2 ν) (q : M → ℝ) (hx : (x : M → ℝ) =ᵐ[ν] q)
    (i : Fin A.size) :
    (A.localize x i : AddCircle (2 * Real.pi) → ℝ) =ᵐ[BoundaryRealL2.CircleMeasure]
      fun θ ↦ A.weight i θ * q (A.point i θ) := by
  subst I
  exact A.2.2.2.2.2.reading i x q hx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (U : Lp ℝ 2 ν ≃ₗᵢ[ℝ] H)

/-- The same genuine local Sobolev data over a transported physical field. -/
abbrev TransportSpace {s : ℝ} (hs : 0 ≤ s) :=
  LocalizedHilbertGraph.graph (G := FiniteCircleSobolevSynthesis.Data A.size s)
    (LocalizedHilbertTransport.localize U A.localize)
    (FiniteCircleSobolevSynthesis.synthesis hs A.size)

def transportPhysical {s : ℝ} (hs : 0 ≤ s) : A.TransportSpace U hs →L[ℝ] H :=
  LocalizedHilbertGraph.physical _ _

/-- The full quadratic Sobolev norm is preserved, including all local energies. -/
def transportEquiv {s : ℝ} (hs : 0 ≤ s) : A.Space hs ≃ₗᵢ[ℝ] A.TransportSpace U hs := by
  subst I
  exact LocalizedHilbertTransport.equiv (G := FiniteCircleSobolevSynthesis.Data A.size s) U A.localize (FiniteCircleSobolevSynthesis.synthesis hs A.size)

theorem mem_range_transport_iff (x : H) :
    x ∈ Set.range (A.transportPhysical U (by norm_num : (0 : ℝ) ≤ 1)) ↔ A.IsH1 (U.symm x) := by
  subst I
  exact (LocalizedHilbertTransport.mem_range_physical_iff
    (G := FiniteCircleSobolevSynthesis.Data A.size 1) U A.localize
    (FiniteCircleSobolevSynthesis.synthesis (by norm_num : (0 : ℝ) ≤ 1) A.size) x).trans
    (A.mem_range_physical_iff (U.symm x))

end Presentation

end SteklovLean.ConformalBoundarySobolevPresentation

/-- info: 'SteklovLean.ConformalBoundarySobolevPresentation.Presentation.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundarySobolevPresentation.Presentation.reading

/-- info: 'SteklovLean.ConformalBoundarySobolevPresentation.Presentation.mem_range_transport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundarySobolevPresentation.Presentation.mem_range_transport_iff

/-- info: 'SteklovLean.ConformalBoundarySobolevPresentation.Presentation.transportEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundarySobolevPresentation.Presentation.transportEquiv

/-- info: 'SteklovLean.ConformalBoundarySobolevPresentation.exists_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundarySobolevPresentation.exists_presentation
