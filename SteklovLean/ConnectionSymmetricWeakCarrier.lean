module

public import SteklovLean.ConnectionCompatibleWeakW22

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.ConnectionSymmetricWeakCarrier
open GenuineWeakW22 InvariantWeakW22
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)
  (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))

/-- Repair only exceptional Hessian values. Scalar, covector and every
coefficient array remain unchanged; the weak identities therefore retain
the same test functions and representatives. -/
theorem exists_symmetric (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure M)
    (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C)
    (hsym : ∀ᵐ p ∂ν, ∀ v w, u.hessian p v w = u.hessian p w v)
    (hw : ∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I (C.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I C n))
    (hg : ∀ n i, MemLp (u.gradientCoeff n i) 2 (ν.restrict (C.patch n)))
    (hh : ∀ n i j, MemLp (u.hessianCoeff n i j) 2 (ν.restrict (C.patch n)))
    (hgr : ∀ n, ∀ᵐ p ∂ν.restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (u.gradientCoeff n) p)
    (hhr : ∀ n, ∀ᵐ p ∂ν.restrict (C.patch n),
      u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p)
    (hconn : ConnectionCompatibleWeakW22.HasConnectionHessian I b Gamma ν C u) :
    ∃ v : WeakW22Raw I C,
      v.fn = u.fn ∧ v.gradient = u.gradient ∧
      v.gradientCoeff = u.gradientCoeff ∧ v.rawSecondCoeff = u.rawSecondCoeff ∧
      v.hessianCoeff = u.hessianCoeff ∧
      (∀ᵐ p ∂ν, v.hessian p = u.hessian p) ∧
      (∀ p x y, v.hessian p x y = v.hessian p y x) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) v.fn)
        (gradientCoeffChartReading I v n i) (rawSecondChartReading I v n i j)
        (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
      (∀ n i, MemLp (v.gradientCoeff n i) 2 (ν.restrict (C.patch n))) ∧
      (∀ n i j, MemLp (v.hessianCoeff n i j) 2 (ν.restrict (C.patch n))) ∧
      (∀ n, ∀ᵐ p ∂ν.restrict (C.patch n),
        v.gradient p = WeakCotangentGluing.localCotangentField I b (C.centres n) (v.gradientCoeff n) p) ∧
      (∀ n, ∀ᵐ p ∂ν.restrict (C.patch n),
        v.hessian p = localCovariant2Field I b (C.centres n) (v.hessianCoeff n) p) ∧
      ConnectionCompatibleWeakW22.HasConnectionHessian I b Gamma ν C v := by
  classical
  let v : WeakW22Raw I C := { u with hessian := fun p ↦
    if (∀ x y, u.hessian p x y = u.hessian p y x) then u.hessian p else 0 }
  have he : ∀ᵐ p ∂ν, v.hessian p = u.hessian p := by
    filter_upwards [hsym] with p hp
    exact if_pos hp
  refine ⟨v, rfl, rfl, rfl, rfl, rfl, he, ?_, hw, hg, hh, hgr, ?_, ?_⟩
  · intro p x y
    dsimp only [v]
    split_ifs with hp
    · exact hp x y
    · rfl
  · intro n
    filter_upwards [ae_restrict_of_ae he, hhr n] with p hp hr
    exact hp.trans hr
  · intro n
    filter_upwards [ae_restrict_of_ae he, hconn n] with p hp hl
    exact hp.trans hl

end SteklovLean.ConnectionSymmetricWeakCarrier

/-- info: 'SteklovLean.ConnectionSymmetricWeakCarrier.exists_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConnectionSymmetricWeakCarrier.exists_symmetric
