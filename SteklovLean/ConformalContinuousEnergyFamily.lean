module

public import SteklovLean.ConformalCutoffPrincipalPoisson

@[expose] public section

/-!
# Literal continuous representatives of a linear Dirichlet-energy family

Compatible weak carriers may be selected independently for different energy
parameters.  Their retained local `L²` reading operators nevertheless agree:
they are continuous extensions of the same dense smooth-test reading.  Hence
a continuous linear family in the energy completion has one literal linear
family of globally continuous physical representatives, all vanishing on the
physical boundary.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.ConformalContinuousEnergyFamily

open ConformalCutoffPrincipalPoisson
open FullChartAffineWeakJet

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous linear family in the Dirichlet-energy completion, equipped
parameterwise with compatible weak physical carriers, has a literal linear
family of globally continuous zero-boundary representatives. -/
theorem exists_linear_continuous_zero_boundary_representatives
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : (𝓡∂ 2).transContinuousLinearEquiv e = I)
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    (load : V →ₗ[ℝ] (X → ℝ))
    (W : V →L[ℝ] DirichletEnergyCompletion.Space I
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)))
    (hfamily : ∀ c : V, ∃ (f : X → ℝ)
      (G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ),
      IsEnergyWeakZeroDirichletSolutionFor I e (load c) (W c) f G) :
    ∃ F : V →ₗ[ℝ] (X → ℝ),
      ∀ c : V,
        Continuous (F c) ∧
        (∀ x ∈ I.boundary X, F c x = 0) ∧
        ∃ (f : X → ℝ) (G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ),
          IsEnergyWeakZeroDirichletSolutionFor I e (load c) (W c) f G ∧
          f =ᵐ[Pointwise.riemannianMeasure (M := X) I
            (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F c := by
  classical
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  let K : {K : Set X // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  let f : V → X → ℝ := fun c ↦ Classical.choose (hfamily c)
  let G : ∀ c : V, ∀ x : X, TangentSpace I x →L[ℝ] ℝ :=
    fun c ↦ Classical.choose (Classical.choose_spec (hfamily c))
  have hsol (c : V) :
      IsEnergyWeakZeroDirichletSolutionFor I e (load c) (W c) (f c) (G c) :=
    Classical.choose_spec (Classical.choose_spec (hfamily c))
  let T : ∀ c : V, ∀ K : {K : Set X // IsCompact K},
      DirichletEnergyCompletion.Space I dA →L[ℝ] Lp ℝ 2 (dA.restrict K.val) :=
    fun c ↦ Classical.choose (hsol c).2
  have hTcore (c : V) (K : {K : Set X // IsCompact K})
      (test : DirichletEnergySeminorm.Test I dA) :
      T c K (test : DirichletEnergyCompletion.Space I dA) =
        EnergyTestLocalL2.reading I dA K.val K.property test :=
    (Classical.choose_spec (hsol c).2).1 K test
  have hTread (c : V) : ∀ K,
      f c =ᵐ[dA.restrict K.val]
        (T c K (W c) : X → ℝ) ∧ MemLp (f c) 2 (dA.restrict K.val) :=
    (Classical.choose_spec (hsol c).2).2.1
  have hTop (c : V) : T c K = T 0 K := by
    have hfun : (T c K : DirichletEnergyCompletion.Space I dA →
        Lp ℝ 2 (dA.restrict K.val)) = T 0 K := by
      apply (DirichletEnergyCompletion.dense_tests I dA).equalizer
        (T c K).continuous (T 0 K).continuous
      funext test
      exact (hTcore c K test).trans (hTcore 0 K test).symm
    exact ContinuousLinearMap.ext fun x ↦ congrFun hfun x
  have hread (c : V) : f c =ᵐ[dA] (T 0 K (W c) : X → ℝ) := by
    have h := (hTread c K).1
    rw [hTop c] at h
    simpa only [K, Measure.restrict_univ] using h
  have hrep (c : V) :=
    (hsol c).1.exists_global_continuous_zero_boundary I e hI
  let Fraw : V → X → ℝ := fun c ↦ Classical.choose (hrep c)
  have hFcont (c : V) : Continuous (Fraw c) :=
    (Classical.choose_spec (hrep c)).1
  have hfF (c : V) : f c =ᵐ[dA] Fraw c :=
    (Classical.choose_spec (hrep c)).2.1
  have hFzero (c : V) : ∀ x ∈ I.boundary X, Fraw c x = 0 :=
    (Classical.choose_spec (hrep c)).2.2
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := X) I b.addHaar b
  have continuous_eq_of_ae {u v : X → ℝ}
      (hu : Continuous u) (hv : Continuous v) (huv : u =ᵐ[dA] v) : u = v := by
    have heq : EqOn u v (Set.univ : Set X) :=
      dA.eqOn_open_of_ae_eq (ae_restrict_of_ae huv) isOpen_univ
        hu.continuousOn hv.continuousOn
    funext x
    exact heq (mem_univ x)
  have hFadd (c d : V) : Fraw (c + d) = Fraw c + Fraw d := by
    apply continuous_eq_of_ae (hFcont (c + d)) ((hFcont c).add (hFcont d))
    have hcoe : ∀ᵐ x ∂dA,
        ((T 0 K (W c) + T 0 K (W d) : Lp ℝ 2 (dA.restrict K.val)) : X → ℝ) x =
          (T 0 K (W c) : X → ℝ) x + (T 0 K (W d) : X → ℝ) x := by
      simpa only [K, Measure.restrict_univ] using
        ((Lp.coeFn_add (T 0 K (W c)) (T 0 K (W d))).mono
          fun x hx ↦ by simpa only [Pi.add_apply] using hx)
    filter_upwards [(hfF (c + d)).symm, hread (c + d),
      hread c, hread d, hfF c, hfF d, hcoe]
      with x hsumF hsumR hcR hdR hcF hdF hcoeX
    rw [hsumF, hsumR, W.map_add, map_add, hcoeX, ← hcR, ← hdR,
      Pi.add_apply, hcF, hdF]
  have hFsmul (a : ℝ) (c : V) : Fraw (a • c) = a • Fraw c := by
    apply continuous_eq_of_ae (hFcont (a • c)) ((hFcont c).const_smul a)
    have hcoe : ∀ᵐ x ∂dA,
        ((a • T 0 K (W c) : Lp ℝ 2 (dA.restrict K.val)) : X → ℝ) x =
          a • (T 0 K (W c) : X → ℝ) x := by
      simpa only [K, Measure.restrict_univ] using
        ((Lp.coeFn_smul a (T 0 K (W c))).mono
          fun x hx ↦ by simpa only [Pi.smul_apply] using hx)
    filter_upwards [(hfF (a • c)).symm, hread (a • c),
      hread c, hfF c, hcoe] with x hsmulF hsmulR hcR hcF hcoeX
    rw [hsmulF, hsmulR, W.map_smul, map_smul, hcoeX,
      ← hcR, Pi.smul_apply, hcF]
  let F : V →ₗ[ℝ] (X → ℝ) := {
    toFun := Fraw
    map_add' := hFadd
    map_smul' := hFsmul }
  refine ⟨F, ?_⟩
  intro c
  refine ⟨hFcont c, hFzero c, f c, G c, hsol c, ?_⟩
  exact hfF c

end SteklovLean.ConformalContinuousEnergyFamily

/-- info: 'SteklovLean.ConformalContinuousEnergyFamily.exists_linear_continuous_zero_boundary_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalContinuousEnergyFamily.exists_linear_continuous_zero_boundary_representatives
