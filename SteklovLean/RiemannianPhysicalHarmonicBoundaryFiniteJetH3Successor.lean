module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetSourceSuccessor

@[expose] public section

/-!
# Level-polymorphic historical permutation for boundary H³

The fixed depth-five H³ closure permuted derivative histories by repeatedly
using uniqueness of weak mixed derivatives in the absolute root jet.  This
module proves that argument once at an arbitrary finite level.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Topology BigOperators ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinApprox
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceExpression WeakSmoothLinearExpression

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BoundaryExpressionLevelInvariant

/-- Adjacent historical derivative directions may be interchanged in the
absolute root jet after any newer prefix. -/
theorem rootJet_swap_adjacent
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hU : IsOpen U)
    (j p q : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length < n) :
    ∀ᵐ x ∂volume, x ∈ U →
      (root.jetData.jet j (newerPrefix ++ q :: p :: tail) ∘
          pairToArrow.symm) x =
        (root.jetData.jet j (newerPrefix ++ p :: q :: tail) ∘
          pairToArrow.symm) x := by
  let G : List (Fin 2) → CoordinatePlane → ℝ := fun directions ↦
    root.jetData.jet j directions ∘ pairToArrow.symm
  have htail : tail.length < n := by omega
  have hp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (p :: tail)) (coordinateAxis p) U := by
    simpa only [G] using invariant.root_weak j p tail (by omega)
  have hq : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G tail) (G (q :: tail)) (coordinateAxis q) U := by
    simpa only [G] using invariant.root_weak j q tail (by omega)
  have hqp : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (p :: tail)) (G (q :: p :: tail)) (coordinateAxis q) U := by
    simpa only [G] using invariant.root_weak j q (p :: tail) (by
      simp only [List.length_cons]
      omega)
  have hpq : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (G (q :: tail)) (G (p :: q :: tail)) (coordinateAxis p) U := by
    simpa only [G] using invariant.root_weak j p (q :: tail) (by
      simp only [List.length_cons]
      omega)
  have hbase : ∀ᵐ x ∂volume, x ∈ U →
      G (q :: p :: tail) x = G (p :: q :: tail) x :=
    (WeakMixedDerivativeRecovery.recover volume hp hq hqp).unique_on
      hU hpq
  have hpropagate : ∀ (newer : List (Fin 2)),
      newer.length + tail.length < n →
      ∀ᵐ x ∂volume, x ∈ U →
        G (newer ++ q :: p :: tail) x =
          G (newer ++ p :: q :: tail) x := by
    intro newer
    induction newer with
    | nil =>
        intro _
        simpa using hbase
    | cons r newer ih =>
        intro hnewer
        have hold := ih (by
          simp only [List.length_cons] at hnewer
          omega)
        have hleft : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ q :: p :: tail))
            (G (r :: (newer ++ q :: p :: tail)))
            (coordinateAxis r) U := by
          simpa only [G] using invariant.root_weak j r
            (newer ++ q :: p :: tail) (by
              simp only [List.length_append, List.length_cons]
              simp only [List.length_cons] at hnewer
              omega)
        have hright : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (G (newer ++ p :: q :: tail))
            (G (r :: (newer ++ p :: q :: tail)))
            (coordinateAxis r) U := by
          simpa only [G] using invariant.root_weak j r
            (newer ++ p :: q :: tail) (by
              simp only [List.length_append, List.length_cons]
              simp only [List.length_cons] at hnewer
              omega)
        have H := (hleft.congr_ae_on hold (.of_forall fun _ _ ↦ rfl)).unique_on
          hU hright
        simpa only [List.cons_append] using H
  simpa only [G] using hpropagate newerPrefix hlength

/-- A state Hessian at an arbitrary invariant level is its ordered top slot
in the absolute root jet. -/
theorem state_hessian_eq_rootJet
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (word : DirectionWord n) (j r : Fin 2) (x : CoordinatePlane) :
    (level.state word).hessian j r x =
      root.jetData.jet j (r :: word.1) (pairToArrow.symm x) :=
  invariant.parent_hessian_eq_root word j r x

/-- Swapping any adjacent pair in a word identifies every Hessian component
of the corresponding physical states almost everywhere on the common core. -/
theorem state_hessian_swap_adjacent
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hU : IsOpen U)
    (p q j r : Fin 2) (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length + 2 = n) :
    let left : DirectionWord n :=
      ⟨newerPrefix ++ q :: p :: tail, by simp; omega⟩
    let right : DirectionWord n :=
      ⟨newerPrefix ++ p :: q :: tail, by simp; omega⟩
    ∀ᵐ x ∂volume, x ∈ U →
      (level.state left).hessian j r x =
        (level.state right).hessian j r x := by
  dsimp only
  let left : DirectionWord n :=
    ⟨newerPrefix ++ q :: p :: tail, by simp; omega⟩
  let right : DirectionWord n :=
    ⟨newerPrefix ++ p :: q :: tail, by simp; omega⟩
  filter_upwards [invariant.rootJet_swap_adjacent hU j p q
    (r :: newerPrefix) tail (by simp; omega)] with x hx hxU
  rw [invariant.state_hessian_eq_rootJet left j r x,
    invariant.state_hessian_eq_rootJet right j r x]
  exact hx hxU

/-- Complete local H³ data is invariant under an adjacent interchange of
historical directions at every level of the source/equation invariant. -/
theorem localH3_swap_adjacent
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hU : IsOpen U)
    (center : CoordinatePlane) (p q : Fin 2)
    (newerPrefix tail : List (Fin 2))
    (hlength : newerPrefix.length + tail.length + 2 = n) :
    let left : DirectionWord n :=
      ⟨newerPrefix ++ q :: p :: tail, by simp; omega⟩
    let right : DirectionWord n :=
      ⟨newerPrefix ++ p :: q :: tail, by simp; omega⟩
    RootData.DepthFourLocalH3 U (level.state left) center →
      RootData.DepthFourLocalH3 U (level.state right) center := by
  dsimp only
  let left : DirectionWord n :=
    ⟨newerPrefix ++ q :: p :: tail, by simp; omega⟩
  let right : DirectionWord n :=
    ⟨newerPrefix ++ p :: q :: tail, by simp; omega⟩
  intro hleft
  apply RootData.DepthFourLocalH3.congr_hessian hleft
  intro j i
  exact invariant.state_hessian_swap_adjacent
    hU p q j i newerPrefix tail hlength

/-- Local H³ depends only on the multiset of historical directions.  This
packages repeated adjacent swaps and replaces fixed tuple-by-tuple
permutation chains. -/
theorem localH3_of_perm
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    (hU : IsOpen U) (center : CoordinatePlane)
    {directions₁ directions₂ : List (Fin 2)}
    (hperm : directions₁.Perm directions₂)
    (hlength : directions₁.length = n)
    (H : RootData.DepthFourLocalH3 U
      (level.state ⟨directions₁, hlength⟩) center) :
    RootData.DepthFourLocalH3 U
      (level.state ⟨directions₂, hperm.length_eq.symm.trans hlength⟩) center := by
  have aux : ∀ {left right : List (Fin 2)}, (hp : left.Perm right) →
      ∀ (pre : List (Fin 2))
        (hfull : pre.length + left.length = n),
      RootData.DepthFourLocalH3 U
        (level.state ⟨pre ++ left, by simp; omega⟩) center →
      RootData.DepthFourLocalH3 U
        (level.state ⟨pre ++ right, by
          simp only [List.length_append]
          rw [← hp.length_eq]
          exact hfull⟩) center := by
    intro left right hp
    induction hp with
    | nil =>
        intro pre hfull Hprefix
        exact Hprefix
    | @cons x left right hp ih =>
        intro pre hfull Hprefix
        have hfull' : (pre ++ [x]).length + left.length = n := by
          simp only [List.length_append, List.length_cons,
            List.length_nil] at hfull ⊢
          omega
        have R := ih (pre ++ [x]) hfull' (by
          simpa only [List.append_assoc, List.singleton_append] using Hprefix)
        simpa only [List.append_assoc, List.singleton_append] using R
    | @swap x y tail =>
        intro pre hfull Hprefix
        have R := invariant.localH3_swap_adjacent hU center x y pre tail
          (by simp only [List.length_cons] at hfull; omega) Hprefix
        exact R
    | @trans left middle right hp₁ hp₂ ih₁ ih₂ =>
        intro pre hfull Hprefix
        have Hmiddle := ih₁ pre hfull Hprefix
        exact ih₂ pre (by rw [← hp₁.length_eq]; exact hfull) Hmiddle
  have R := aux hperm [] (by simpa using hlength) (by simpa using H)
  simpa using R

/-- Every arbitrary source/equation successor has the common localized
closed-half-plane source package consumed by the geometric boundary-energy
step. -/
theorem exists_succEnergySourcePackage
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane) :
    let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
      fun i j ↦ (has i j).mono fun _x hx ↦
        HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
    let nextInvariant := invariant.succ package hcore hasCore
    Nonempty (BoundaryEnergySourcePackage (DirectionWord (n + 1)) center
      package.carrier package.core
      (fun word ↦ (nextInvariant.equationData word).source)
      (fun word ↦ (nextInvariant.equationData word).sourceDerivative)) := by
  dsimp only
  let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
    fun i j ↦ (has i j).mono fun _x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
  let nextInvariant := invariant.succ package hcore hasCore
  obtain ⟨η, V, C, hη, hηc, hsupportCarrier, hsupportCore, hV,
    hcenter, hVcarrier, hVcore, hηone, hηrange, hC, hderiv⟩ :=
    package.exists_commonBoundaryEnergyCutoff
  have hηtop : MemLp η (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc volume).restrict
      upperHalfPlane
  have hηDtop (q : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ η x (coordinateAxis q)) (⊤ : ℝ≥0∞)
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hη
      (coordinateAxis q)).continuous.memLp_top_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hηc
          (coordinateAxis q)) volume).restrict upperHalfPlane
  refine ⟨
    { η := η
      U := V
      C := C
      η_smooth := hη
      η_compact := hηc
      support_carrier := hsupportCarrier
      support_core := hsupportCore
      U_open := hV
      center_mem := hcenter
      U_carrier := hVcarrier
      U_core := hVcore
      η_one := hηone
      η_range := hηrange
      C_pos := hC
      derivative_bound := hderiv
      sourceApprox := fun word ↦ ?_ }⟩
  let source := (nextInvariant.equationData word).source
  let sourceDerivative :=
    (nextInvariant.equationData word).sourceDerivative
  have hsource : MemLp source 2 (volume.restrict upperHalfPlane) := by
    exact nextInvariant.source_memLp hac has word
  have hsourceDerivative (q : Fin 2) :
      MemLp (sourceDerivative q) 2 (volume.restrict upperHalfPlane) := by
    exact nextInvariant.sourceDerivative_memLp hac has word q
  have hvalue : MemLp (fun x ↦ η x * source x) 2
      (volume.restrict upperHalfPlane) := hηtop.fun_mul hsource
  have hfirst (q : Fin 2) : MemLp
      (fun x ↦ η x * sourceDerivative q x +
        source x * fderiv ℝ η x (coordinateAxis q)) 2
      (volume.restrict upperHalfPlane) := by
    have hleft : MemLp (fun x ↦ η x * sourceDerivative q x) 2
        (volume.restrict upperHalfPlane) := hηtop.fun_mul (hsourceDerivative q)
    have hright : MemLp
        (fun x ↦ source x * fderiv ℝ η x (coordinateAxis q)) 2
        (volume.restrict upperHalfPlane) := by
      simpa only [mul_comm] using (hηDtop q).fun_mul hsource
    exact hleft.add hright
  exact HalfSpaceWeakFirstApprox.ofRelativeUpperCutoff
    (nextInvariant.equationData word).source_weak
    η hη hηc hsupportCore hvalue hfirst

/-- Every equation in an arbitrary successor level has the localized
zero-boundary half-plane form required by geometric boundary energy. -/
theorem succZeroBoundaryEquation
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level)
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center)
    (hcore : package.core ⊆ U)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiffOn ℝ ∞ (a i j) upperHalfPlane)
    (S :
      let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
        fun i j ↦ (has i j).mono fun _x hx ↦
          HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
      let nextInvariant := invariant.succ package hcore hasCore
      BoundaryEnergySourcePackage (DirectionWord (n + 1)) center
        package.carrier package.core
        (fun word ↦ (nextInvariant.equationData word).source)
        (fun word ↦ (nextInvariant.equationData word).sourceDerivative))
    (child : DirectionWord (n + 1)) :
    let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
      fun i j ↦ (has i j).mono fun _x hx ↦
        HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
    let nextInvariant := invariant.succ package hcore hasCore
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ S.U →
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux
          a (package.level.state child).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, S.η x * (nextInvariant.equationData child).source x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  dsimp only
  let hasCore : ∀ i j, ContDiffOn ℝ ∞ (a i j) package.core :=
    fun i j ↦ (has i j).mono fun _x hx ↦
      HalfSpaceWithinApprox.open_upper_subset (package.core_upper hx)
  let nextInvariant := invariant.succ package hcore hasCore
  apply (nextInvariant.equationData child).toBoundaryLocalEquationFirstJet
    |>.zeroBoundaryEquation
  · change HasCompactSupport
      (package.state (DirectionWord.tail child)
        (DirectionWord.head child)).value
    exact package.state_value_hasCompactSupport
      (DirectionWord.tail child) (DirectionWord.head child)
  · exact fun i j ↦ (has i j).of_le (by norm_num)
  · exact hac
  · exact S.U_open
  · exact S.U_core
  · exact S.η_one
  · exact (S.sourceApprox child).value_memLp

end BoundaryExpressionLevelInvariant

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.rootJet_swap_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.rootJet_swap_adjacent

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.localH3_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.localH3_of_perm

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_succEnergySourcePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.exists_succEnergySourcePackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succZeroBoundaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.succZeroBoundaryEquation

end AxiomCheck
