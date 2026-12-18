module

public import SteklovLean.RobinResponseDomainCriterion

@[expose] public section

/-!
# Surjectivity from a conormal estimate on a dense physical core

For a factorizing Robin response, it is enough to solve the lifting equation
on a dense core of the physical domain and bound the corresponding conormal
there.  Injectivity of the response makes the core load unique and therefore
linear.  Its conormal extends continuously to the full physical domain, and
the resulting Robin load is a right inverse of the prescribed lift.
-/

noncomputable section

set_option autoImplicit false

open Function

namespace SteklovLean.DenseCoreRobinSurjectivity

variable {W V H : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The unique load whose prescribed lift is a given dense-core element. -/
noncomputable def coreLoad
    (i : W →L[ℝ] V) (T : H →L[ℝ] V)
    (hT : Injective T) (hcore : ∀ w, ∃ ρ, T ρ = i w) : W →ₗ[ℝ] H where
  toFun w := Classical.choose (hcore w)
  map_add' x y := hT <| by
    calc
      T (Classical.choose (hcore (x + y))) = i (x + y) :=
        Classical.choose_spec (hcore (x + y))
      _ = i x + i y := map_add i x y
      _ = T (Classical.choose (hcore x)) + T (Classical.choose (hcore y)) :=
        congrArg₂ (· + ·) (Classical.choose_spec (hcore x)).symm
          (Classical.choose_spec (hcore y)).symm
      _ = T (Classical.choose (hcore x) + Classical.choose (hcore y)) :=
        (map_add T _ _).symm
  map_smul' a x := hT <| by
    calc
      T (Classical.choose (hcore (a • x))) = i (a • x) :=
        Classical.choose_spec (hcore (a • x))
      _ = a • i x := map_smul i a x
      _ = a • T (Classical.choose (hcore x)) :=
        congrArg (a • ·) (Classical.choose_spec (hcore x)).symm
      _ = T (a • Classical.choose (hcore x)) := (map_smul T a _).symm

omit [CompleteSpace H] in
theorem coreLoad_spec
    (i : W →L[ℝ] V) (T : H →L[ℝ] V)
    (hT : Injective T) (hcore : ∀ w, ∃ ρ, T ρ = i w) (w : W) :
    T (coreLoad i T hT hcore w) = i w :=
  Classical.choose_spec (hcore w)

omit [CompleteSpace H] in
/-- A response factorization and response injectivity force the prescribed
physical lift to be injective. -/
theorem lift_injective
    (emb : V →L[ℝ] H) (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hfactor : emb.comp T = K) (hK : Injective K) : Injective T := by
  intro x y hxy
  apply hK
  calc
    K x = emb (T x) := (DFunLike.congr_fun hfactor x).symm
    _ = emb (T y) := congrArg emb hxy
    _ = K y := DFunLike.congr_fun hfactor y

/-- A conormal bound only on a dense physical core makes the factorizing
lift onto.  The core load need not be supplied as a linear map: uniqueness
from response injectivity constructs its linear structure automatically. -/
theorem surjective_of_dense_core_conormal
    (i : W →L[ℝ] V) (emb : V →L[ℝ] H)
    (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hi : DenseRange i) (hfactor : emb.comp T = K) (hK : Injective K)
    (hcore : ∀ w, ∃ ρ, T ρ = i w)
    (C : ℝ)
    (hbound : ∀ (w : W) (ρ : H), T ρ = i w →
      ‖ρ - K ρ‖ ≤ C * ‖i w‖) : Surjective T := by
  let hT : Injective T := lift_injective emb T K hfactor hK
  let D : W →ₗ[ℝ] H := coreLoad i T hT hcore
  let S : W →ₗ[ℝ] H :=
    (ContinuousLinearMap.id ℝ H - K).toLinearMap.comp D
  have hS (w : W) : ‖S w‖ ≤ C * ‖i w‖ := by
    change ‖D w - K (D w)‖ ≤ C * ‖i w‖
    exact hbound w (D w) (coreLoad_spec i T hT hcore w)
  let N : V →L[ℝ] H := S.extendOfNorm i.toLinearMap
  let load : V →L[ℝ] H := N + emb
  have hload_core (w : W) : load (i w) = D w := by
    have hN : N (i w) = S w := LinearMap.extendOfNorm_eq hi ⟨C, hS⟩ w
    have hKD : K (D w) = emb (i w) := by
      calc
        K (D w) = emb (T (D w)) := (DFunLike.congr_fun hfactor (D w)).symm
        _ = emb (i w) := congrArg emb (coreLoad_spec i T hT hcore w)
    change N (i w) + emb (i w) = D w
    rw [hN]
    change (D w - K (D w)) + emb (i w) = D w
    rw [hKD]
    abel
  have hright_core (w : W) : T (load (i w)) = i w := by
    rw [hload_core]
    exact coreLoad_spec i T hT hcore w
  have hright : T.comp load = ContinuousLinearMap.id ℝ V := by
    have hfun : (fun v ↦ T (load v)) = fun v ↦ v :=
      hi.equalizer (T.continuous.comp load.continuous) continuous_id <| by
        funext w
        exact hright_core w
    apply ContinuousLinearMap.ext
    exact congrFun hfun
  exact fun v ↦ ⟨load v, DFunLike.congr_fun hright v⟩

/-- Consequently the response range is exactly the physical domain whenever
the physical inclusion is injective. -/
theorem range_eq_of_dense_core_conormal
    (i : W →L[ℝ] V) (emb : V →L[ℝ] H)
    (T : H →L[ℝ] V) (K : H →L[ℝ] H)
    (hi : DenseRange i) (hemb : Injective emb)
    (hfactor : emb.comp T = K) (hK : Injective K)
    (hcore : ∀ w, ∃ ρ, T ρ = i w)
    (C : ℝ)
    (hbound : ∀ (w : W) (ρ : H), T ρ = i w →
      ‖ρ - K ρ‖ ≤ C * ‖i w‖) :
    LinearMap.range K.toLinearMap = LinearMap.range emb.toLinearMap :=
  (RobinResponseDomainCriterion.range_eq_iff_surjective
    emb T K hemb hfactor).mpr
      (surjective_of_dense_core_conormal
        i emb T K hi hfactor hK hcore C hbound)

end SteklovLean.DenseCoreRobinSurjectivity

/-! Axiom audit. -/

/-- info: 'SteklovLean.DenseCoreRobinSurjectivity.coreLoad_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseCoreRobinSurjectivity.coreLoad_spec

/-- info: 'SteklovLean.DenseCoreRobinSurjectivity.lift_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseCoreRobinSurjectivity.lift_injective

/-- info: 'SteklovLean.DenseCoreRobinSurjectivity.surjective_of_dense_core_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseCoreRobinSurjectivity.surjective_of_dense_core_conormal

/-- info: 'SteklovLean.DenseCoreRobinSurjectivity.range_eq_of_dense_core_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.DenseCoreRobinSurjectivity.range_eq_of_dense_core_conormal
