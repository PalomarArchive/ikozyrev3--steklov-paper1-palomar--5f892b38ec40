module

public import SteklovLean.InvariantWeakQuadraticSeminorm
public import SteklovLean.QuadraticRenormCompletion
public import SteklovLean.CompatibleWeakLaplacian

@[expose] public section

/-!
# The exact quadratic Hilbert space of original compatible weak functions

The squared seminorm is the paper's sum of the three weighted covariant energies.
Its complete Hilbert realization is canonically equivalent to the existing
compatible completion. Actual raw representatives and every continuous linear
operator retain their original meaning under this equivalence.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.CompatibleQuadraticHilbert

set_option backward.isDefEq.respectTransparency false

open GenuineWeakW22 InvariantWeakW22 InvariantWeakNormComparison
open InvariantWeakQuadraticSeminorm LeviCompatibleWeakW22 ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (A : WeakW22Atlas (M := M) I)

/-- The exact quadratic seminorm restricted to the original Levi-compatible graph. -/
def seminorm : Seminorm ℝ (CompatibleWeakW22 I b F A μ rho δ hE) :=
  (quadraticSeminorm I μ b).comp (compatibleSubmodule I b F A μ rho δ hE).subtype

/-- The compatible representatives with the exact quadratic seminorm. -/
abbrev Raw := QuadraticRenormCompletion.Carrier (seminorm I μ b F rho δ hE A)

/-- The complete separated quadratic realization of the original weak graph. -/
abbrev Space := QuadraticRenormCompletion.Space (seminorm I μ b F rho δ hE A)

/-- The true covariant energy gives this completion its real Hilbert structure. -/
instance instInnerProductSpace : InnerProductSpace ℝ (Space I μ b F rho δ hE A) :=
  QuadraticRenormCompletion.innerProductSpace (seminorm I μ b F rho δ hE A)
    (fun u v ↦ quadraticWeakNorm_parallelogram I μ b u.1 v.1)

/-- The original compatible representative as an element of the quadratic Hilbert space. -/
def ofRaw : CompatibleWeakW22 I b F A μ rho δ hE →ₗ[ℝ] Space I μ b F rho δ hE A where
  toFun u := ((show Raw I μ b F rho δ hE A from u) : Space I μ b F rho δ hE A)
  map_add' u v := UniformSpace.Completion.coe_add (α := Raw I μ b F rho δ hE A) u v
  map_smul' c u := UniformSpace.Completion.coe_smul c (show Raw I μ b F rho δ hE A from u)

/-- The Hilbert norm is exactly the paper quadratic norm, not just an equivalent formula. -/
theorem norm_ofRaw (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    ‖ofRaw I μ b F rho δ hE A u‖ = quadraticWeakNorm I μ b u.1 :=
  QuadraticRenormCompletion.norm_coe (seminorm I μ b F rho δ hE A) _

/-- The literal integral-square energy of the original scalar, differential and Hessian. -/
theorem norm_ofRaw_eq_sqrt_integrals (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    ‖ofRaw I μ b F rho δ hE A u‖ = Real.sqrt
      ((∫ p, (InvariantWeakW22T.raw I μ b u.1).fn p ^ 2 ∂MS.mu0 I μ b rho δ) +
        (∫ p, invariantGradientNorm I (InvariantWeakW22T.raw I μ b u.1) p ^ 2 ∂MS.mu1 I μ b rho δ) +
        (∫ p, invariantHessianNorm I hE (InvariantWeakW22T.raw I μ b u.1) p ^ 2 ∂MS.mu2 I μ b rho δ)) := by
  rw [norm_ofRaw]
  exact quadraticWeakNorm_eq_sqrt_integrals I μ b u.1

/-- The quadratic and auxiliary completions are identified by the same raw vectors. -/
def equiv : Space I μ b F rho δ hE A ≃L[ℝ]
    UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE) :=
  QuadraticRenormCompletion.completionEquiv (seminorm I μ b F rho δ hE A) (Real.sqrt 3)
    (fun u ↦ quadraticWeakNorm_le_norm I μ b u.1)
    (fun u ↦ norm_le_sqrt_three_mul_quadraticWeakNorm I μ b u.1)

/-- The completed equivalence is exactly identity on original weak representatives. -/
theorem equiv_ofRaw (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    equiv I μ b F rho δ hE A (ofRaw I μ b F rho δ hE A u) =
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :=
  QuadraticRenormCompletion.completionEquiv_coe _ _ _ _ _

/-- In the opposite direction the same original representative is retained. -/
theorem equiv_symm_coe (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (equiv I μ b F rho δ hE A).symm
      (u : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) = ofRaw I μ b F rho δ hE A u :=
  QuadraticRenormCompletion.completionEquiv_symm_coe _ _ _ _ _

/-- The original auxiliary norm is bounded by sqrt(3) times the Hilbert norm. -/
theorem norm_equiv_le (x : Space I μ b F rho δ hE A) :
    ‖equiv I μ b F rho δ hE A x‖ ≤ Real.sqrt 3 * ‖x‖ :=
  QuadraticRenormCompletion.norm_completionEquiv_le _ _ _ _ x

/-- The Hilbert norm is bounded above by the original auxiliary norm. -/
theorem norm_equiv_symm_le
    (x : UniformSpace.Completion (CompatibleWeakW22 I b F A μ rho δ hE)) :
    ‖(equiv I μ b F rho δ hE A).symm x‖ ≤ ‖x‖ :=
  QuadraticRenormCompletion.norm_completionEquiv_symm_le _ _ _ _ x

/-- Every Hilbert element is represented by an actual original weak function
when the weight is continuous and positive, by the already proved graph closedness. -/
theorem exists_representative (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (x : Space I μ b F rho δ hE A) :
    ∃ u : CompatibleWeakW22 I b F A μ rho δ hE, ofRaw I μ b F rho δ hE A u = x := by
  obtain ⟨u, hu⟩ := CompatibleWeakLaplacian.exists_representative I μ b F rho δ hE hrho hpos A
    (equiv I μ b F rho δ hE A x)
  exact ⟨u, (equiv I μ b F rho δ hE A).injective ((equiv_ofRaw I μ b F rho δ hE A u).trans hu)⟩

/-- The Hilbert inner product is the polarization of the exact covariant energy. -/
theorem inner_ofRaw (u v : CompatibleWeakW22 I b F A μ rho δ hE) :
    inner ℝ (ofRaw I μ b F rho δ hE A u) (ofRaw I μ b F rho δ hE A v) =
      (quadraticWeakNorm I μ b (u.1 + v.1) ^ 2 - quadraticWeakNorm I μ b (u.1 - v.1) ^ 2) / 4 := by
  have h := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℝ)
    (ofRaw I μ b F rho δ hE A u) (ofRaw I μ b F rho δ hE A v)
  rw [← map_add, ← map_sub, norm_ofRaw, norm_ofRaw] at h
  simpa only [RCLike.re_to_real, Submodule.coe_add, Submodule.coe_sub, sq] using h

end SteklovLean.CompatibleQuadraticHilbert

section AxiomCheck

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.seminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.seminorm

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.instInnerProductSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.instInnerProductSpace

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.ofRaw

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.norm_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.norm_ofRaw

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.norm_ofRaw_eq_sqrt_integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.norm_ofRaw_eq_sqrt_integrals

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.equiv

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.equiv_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.equiv_ofRaw

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.equiv_symm_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.equiv_symm_coe

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.norm_equiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.norm_equiv_le

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.norm_equiv_symm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.norm_equiv_symm_le

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.exists_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.exists_representative

/-- info: 'SteklovLean.CompatibleQuadraticHilbert.inner_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompatibleQuadraticHilbert.inner_ofRaw

end AxiomCheck
