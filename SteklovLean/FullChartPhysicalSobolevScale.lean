module

public import SteklovLean.FullChartPhysicalSobolevSpace

@[expose] public section

/-!
# Inclusion and lifting for the actual physical boundary Sobolev spaces

Lowering the regularity preserves the original physical L² field. Operators
with proved compatible physical and local data lift with an exact quadratic
norm; proving those local data and compatibility remains mandatory in trace
applications. For fixed geometric charts, weights and scale the spaces are
independent of choices of bounded localization and reconstruction operators.
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPhysicalSobolevSpace.Localization

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartGlobalBoundaryMeasure ImmersionCoordinates FiniteCircleSobolevSynthesis

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  {C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e)}
  {hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)}
  {r : ℕ} {P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C}
  {Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P} {scale : ℝ}
  (A : Localization e C F hboundary P Q scale)
  {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)

local notation "X" => BoundaryL2 e C F hboundary
local notation "Y" => BoundaryRealL2.CircleL2

section Lift

variable {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
  (V : W →L[ℝ] BoundaryL2 e C F hboundary) (D : W →L[ℝ] Data r s)
  (hVD : ∀ w, synthesis hs r (D w) = A.localize (V w))

/-- Lift operators after proving their actual physical/local compatibility.
The original source need not carry a NormedSpace instance over the reals. -/
def lift : W →L[ℝ] A.Space hs :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ X (Data r s)).symm.toContinuousLinearMap).comp
    (V.prod D)).codRestrict (A.Space hs) (fun w ↦ by
      change A.localize (V w) - synthesis hs r (D w) = 0
      exact sub_eq_zero.mpr (hVD w).symm)

/-- The lifted map returns the original physical operator. -/
theorem physical_lift (w : W) : A.physical hs (A.lift hs V D hVD w) = V w := rfl

/-- The lift has exactly the proved original local Sobolev data. -/
theorem localData_lift (w : W) : A.localData hs (A.lift hs V D hVD w) = D w := rfl

/-- The lift estimate is the physical L² energy plus the original local
Sobolev energies, without any extra operator-bound assumption. -/
theorem norm_lift_sq (w : W) :
    ‖A.lift hs V D hVD w‖ ^ 2 = ‖V w‖ ^ 2 + ∑ i, ‖D w i‖ ^ 2 :=
  A.norm_sq hs _

/-- Actual physical readings determine a lifted operator uniquely. -/
theorem lift_unique (T : W →L[ℝ] A.Space hs) (hT : ∀ w, A.physical hs (T w) = V w) :
    T = A.lift hs V D hVD := by
  apply ContinuousLinearMap.ext
  intro w
  exact A.physical_injective hs (hT w)


end Lift

def loweredData : A.Space ht →L[ℝ] Data r s :=
  (FiniteCircleSobolevSynthesis.inclusion r hst).comp (A.localData ht)

theorem loweredData_compatible (v : A.Space ht) :
    synthesis hs r (A.loweredData ht hst v) = A.localize (A.physical ht v) :=
  (synthesis_inclusion hs r ht hst (A.localData ht v)).trans (A.synthesis_localData ht v)

/-- The physical Sobolev inclusion, preserving the actual physical class. -/
def inclusion : A.Space ht →L[ℝ] A.Space hs :=
  A.lift hs (A.physical ht) (A.loweredData ht hst) (A.loweredData_compatible hs ht hst)

/-- The inclusion changes no physical boundary field. -/
theorem physical_inclusion (v : A.Space ht) :
    A.physical hs (A.inclusion hs ht hst v) = A.physical ht v :=
  A.physical_lift hs (A.physical ht) (A.loweredData ht hst)
    (A.loweredData_compatible hs ht hst) v

/-- Each local slot is precisely the original coefficient-preserving Sobolev inclusion. -/
theorem localData_inclusion (v : A.Space ht) (i : Fin r) :
    A.localData hs (A.inclusion hs ht hst v) i =
      BoundaryCircle.conjugateSymmetricFiniteHsInclusion hst (A.localData ht v i) := by
  have h := congrArg (fun f : Data r s ↦ f i)
    (A.localData_lift hs (A.physical ht) (A.loweredData ht hst)
      (A.loweredData_compatible hs ht hst) v)
  exact h

/-- The physical inclusion between regularities is injective. -/
theorem inclusion_injective : Injective (A.inclusion hs ht hst) := by
  intro v w h
  apply A.physical_injective ht
  have hp := congrArg (A.physical hs) h
  rw [A.physical_inclusion hs ht hst v, A.physical_inclusion hs ht hst w] at hp
  exact hp

/-- Order-lowering compositions agree exactly on the physical Sobolev space. -/
theorem inclusion_comp {u : ℝ} (hu : 0 ≤ u) (htu : t ≤ u) (v : A.Space hu) :
    A.inclusion hs ht hst (A.inclusion ht hu htu v) = A.inclusion hs hu (hst.trans htu) v := by
  apply A.physical_injective hs
  rw [A.physical_inclusion, A.physical_inclusion, A.physical_inclusion]

/-- At fixed charts, weights and scale the literal physical readings uniquely
determine the localization operator, regardless of its construction choices. -/
theorem localize_eq (B : Localization e C F hboundary P Q scale) : A.localize = B.localize := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  apply Lp.ext
  exact (A.reading i v (v : M → ℝ) Filter.EventuallyEq.rfl).trans
    (B.reading i v (v : M → ℝ) Filter.EventuallyEq.rfl).symm

/-- The complete quadratic spaces are exactly equal for fixed geometric
data; the choice of bounded return operator never enters their definition. -/
theorem space_eq (B : Localization e C F hboundary P Q scale) : A.Space hs = B.Space hs := by
  dsimp only [Space]
  rw [A.localize_eq B]


end SteklovLean.FullChartPhysicalSobolevSpace.Localization

section AxiomCheck

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_inclusion

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData_inclusion

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion_injective

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.inclusion_comp

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localize_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localize_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.space_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.space_eq

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.lift

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.physical_lift

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.localData_lift

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_lift_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.norm_lift_sq

/-- info: 'SteklovLean.FullChartPhysicalSobolevSpace.Localization.lift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPhysicalSobolevSpace.Localization.lift_unique

end AxiomCheck
