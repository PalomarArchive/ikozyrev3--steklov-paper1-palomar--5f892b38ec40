module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourEnergy

@[expose] public section

/-!
# Symmetry of the depth-four boundary jet

The local symmetric jet of each depth-three parent interchanges the newest
direction with either Hessian index pointwise.  Historical directions are
interchanged almost everywhere by a generic adjacent-swap argument: weak
mixed-derivative uniqueness proves the swap and repeated weak uniqueness
propagates it through any newer newerPrefix.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The symmetric third jet of a depth-three parent identifies the newest
depth-four direction with the Hessian row index. -/
theorem RootData.DepthFourPackage.state_hessian_swap_last_row
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j i : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ F.core) :
    (transportedState (F.state e c z parent k next last)).hessian j i x =
      (transportedState (F.state e c z parent k next j)).hessian last i x := by
  change (F.state e c z parent k next last).hessian j i
      (pairToArrow.symm x) =
    (F.state e c z parent k next j).hessian last i
      (pairToArrow.symm x)
  rw [F.state_hessian e c z parent k next last j i hx,
    F.state_hessian e c z parent k next j last i hx]
  fin_cases last <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- The same local symmetric jet identifies the newest depth-four direction
with the Hessian column index. -/
theorem RootData.DepthFourPackage.state_hessian_swap_last_column
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j i : Fin 2) {x : CoordinatePlane}
    (hx : x ∈ F.core) :
    (transportedState (F.state e c z parent k next last)).hessian j i x =
      (transportedState (F.state e c z parent k next i)).hessian j last x := by
  change (F.state e c z parent k next last).hessian j i
      (pairToArrow.symm x) =
    (F.state e c z parent k next i).hessian j last
      (pairToArrow.symm x)
  rw [F.state_hessian e c z parent k next last j i hx,
    F.state_hessian e c z parent k next i j last hx]
  fin_cases last <;> fin_cases j <;> fin_cases i <;>
    simp [HalfSpaceBoundaryH3FiniteJet.thirdComponent]

/-- Any adjacent historical directions in the physical absolute root jet
may be interchanged after an arbitrary newer newerPrefix, provided the resulting
word stays within the constructed depth-five derivative layer. -/
theorem RootData.DepthFourPackage.physicalRootGradientJet_swap_adjacent
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (j a b : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length ≤ 3) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      ((F.rootGradientLevelData e c z).jetData.jet j
          (newerPrefix ++ b :: a :: tail) ∘ pairToArrow.symm) x =
        ((F.rootGradientLevelData e c z).jetData.jet j
          (newerPrefix ++ a :: b :: tail) ∘ pairToArrow.symm) x := by
  let J := (F.rootGradientLevelData e c z).jetData
  let U := F.core
  let G : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    J.jet j directions ∘ pairToArrow.symm
  have htail : tail.length ≤ 3 := by omega
  have ha : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (a :: tail)) (coordinateAxis a) U := by
    simpa only [G] using
      F.physicalRootGradientJet_weak e c z j a tail (by omega)
  have hb : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (b :: tail)) (coordinateAxis b) U := by
    simpa only [G] using
      F.physicalRootGradientJet_weak e c z j b tail (by omega)
  have hba : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (a :: tail)) (G (b :: a :: tail)) (coordinateAxis b) U := by
    simpa only [G] using
      F.physicalRootGradientJet_weak e c z j b (a :: tail) (by simp; omega)
  have hab : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (b :: tail)) (G (a :: b :: tail)) (coordinateAxis a) U := by
    simpa only [G] using
      F.physicalRootGradientJet_weak e c z j a (b :: tail) (by simp; omega)
  have hbase : ∀ᵐ x ∂volume, x ∈ U →
      G (b :: a :: tail) x = G (a :: b :: tail) x :=
    (WeakMixedDerivativeRecovery.recover volume ha hb hba).unique_on
      F.core_open hab
  have hpropagate : ∀ (newer : List (Fin 2)),
      newer.length + tail.length ≤ 3 →
      ∀ᵐ x ∂volume, x ∈ U →
        G (newer ++ b :: a :: tail) x =
          G (newer ++ a :: b :: tail) x := by
    intro newer
    induction newer with
    | nil =>
        intro _
        simpa using hbase
    | cons q newer ih =>
        intro hnewer
        have hold := ih (by simp only [List.length_cons] at hnewer; omega)
        have hleft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ b :: a :: tail))
            (G (q :: (newer ++ b :: a :: tail)))
            (coordinateAxis q) U := by
          simpa only [G] using F.physicalRootGradientJet_weak e c z j q
            (newer ++ b :: a :: tail) (by
              simp only [List.length_append, List.length_cons]
              simp only [List.length_cons] at hnewer
              omega)
        have hright : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ a :: b :: tail))
            (G (q :: (newer ++ a :: b :: tail)))
            (coordinateAxis q) U := by
          simpa only [G] using F.physicalRootGradientJet_weak e c z j q
            (newer ++ a :: b :: tail) (by
              simp only [List.length_append, List.length_cons]
              simp only [List.length_cons] at hnewer
              omega)
        have H := (hleft.congr_ae_on hold (.of_forall fun _ _ ↦ rfl)).unique_on
          F.core_open hright
        simpa only [List.cons_append] using H
  simpa only [G, U] using hpropagate newerPrefix hlength

/-- Ordered sixth-root representative read by a depth-four state Hessian. -/
def RootData.DepthFourPackage.physicalSixthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (j parent k next last r : Fin 2) : CoordinatePlane → ℝ :=
  (F.rootGradientLevelData e c z).jetData.jet j
      [r, last, next, k, parent] ∘ pairToArrow.symm

/-- The Hessian of a depth-four state is its ordered sixth-root
representative. -/
theorem RootData.DepthFourPackage.state_hessian_eq_physicalSixthTensor
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j r : Fin 2) (x : CoordinatePlane) :
    (transportedState (F.state e c z parent k next last)).hessian j r x =
      F.physicalSixthTensor e c z j parent k next last r x := by
  change (F.state e c z parent k next last).hessian j r
      (pairToArrow.symm x) =
    (F.rootGradientLevelData e c z).jetData.jet j
      [r, last, next, k, parent] (pairToArrow.symm x)
  rw [(F.rootGradientLevelData e c z).top_hessian_eq
    j r [last, next, k, parent] (by simp)]
  fin_cases parent <;> fin_cases k <;> fin_cases next <;>
    fin_cases last <;> rfl

/-- Swapping `last` and `next` identifies actual depth-four state Hessians
almost everywhere on the common core. -/
theorem RootData.DepthFourPackage.state_hessian_swap_next_last
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      (transportedState (F.state e c z parent k next last)).hessian j r x =
        (transportedState (F.state e c z parent k last next)).hessian j r x := by
  filter_upwards [F.physicalRootGradientJet_swap_adjacent
    e c z j next last [r] [k, parent] (by simp)] with x hx hxU
  rw [F.state_hessian_eq_physicalSixthTensor
      e c z parent k next last j r x,
    F.state_hessian_eq_physicalSixthTensor
      e c z parent k last next j r x]
  exact hx hxU

/-- Swapping `next` and `k` identifies actual depth-four state Hessians
almost everywhere on the common core. -/
theorem RootData.DepthFourPackage.state_hessian_swap_k_next
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      (transportedState (F.state e c z parent k next last)).hessian j r x =
        (transportedState (F.state e c z parent next k last)).hessian j r x := by
  filter_upwards [F.physicalRootGradientJet_swap_adjacent
    e c z j k next [r, last] [parent] (by simp)] with x hx hxU
  rw [F.state_hessian_eq_physicalSixthTensor
      e c z parent k next last j r x,
    F.state_hessian_eq_physicalSixthTensor
      e c z parent next k last j r x]
  exact hx hxU

/-- Swapping `k` and `parent` identifies actual depth-four state Hessians
almost everywhere on the common core. -/
theorem RootData.DepthFourPackage.state_hessian_swap_parent_k
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (parent k next last j r : Fin 2) :
    ∀ᵐ x ∂volume, x ∈ F.core →
      (transportedState (F.state e c z parent k next last)).hessian j r x =
        (transportedState (F.state e c z k parent next last)).hessian j r x := by
  filter_upwards [F.physicalRootGradientJet_swap_adjacent
    e c z j parent k [r, last, next] [] (by simp)] with x hx hxU
  rw [F.state_hessian_eq_physicalSixthTensor
      e c z parent k next last j r x,
    F.state_hessian_eq_physicalSixthTensor
      e c z k parent next last j r x]
  exact hx hxU

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_swap_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.physicalRootGradientJet_swap_adjacent

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.state_hessian_swap_parent_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.state_hessian_swap_parent_k

end AxiomCheck
