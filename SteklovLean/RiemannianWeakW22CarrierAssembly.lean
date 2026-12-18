module

public import SteklovLean.RiemannianCountableCoefficientWeakAtlas
public import SteklovLean.ConnectionSymmetricWeakCarrier
public import SteklovLean.WeightedWeakCarrierReadings

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianWeakW22CarrierAssembly
open GenuineWeakW22 InvariantWeakW22 InvariantFieldChartLimits
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- The complete intrinsic weak-W22 data carried by one countable atlas. -/
def IsCarrier (μ : Measure E) [μ.IsAddHaarMeasure] (f : M → ℝ)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C) : Prop :=
  u.fn = f ∧ u.gradient = G ∧
  (∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b), u.hessian p = A p) ∧
  (∀ p x y, u.hessian p x y = u.hessian p y x) ∧
  (∀ n, IsCompact (C.patch n)) ∧ (∀ p : M, ∃ n, C.patch n ∈ nhds p) ∧
  (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
    (ClosableManifold.chartRep I (C.centres n) u.fn)
    (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
    (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
  (∀ n i, MemLp (u.gradientCoeff n i) 2
    ((Pointwise.riemannianMeasure I μ b).restrict (C.patch n))) ∧
  (∀ n i j, MemLp (u.hessianCoeff n i j) 2
    ((Pointwise.riemannianMeasure I μ b).restrict (C.patch n))) ∧
  (∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
    u.gradient p = WeakCotangentGluing.localCotangentField I b
      (C.centres n) (u.gradientCoeff n) p) ∧
  (∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
    u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
  ConnectionCompatibleWeakW22.HasConnectionHessian I b
    (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) C u ∧
  ∀ (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2),
    (∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
      ((MS.mu1 I μ b rho delta).restrict (C.patch n))) ∧
    (∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
      ((MS.mu2 I μ b rho delta).restrict (C.patch n))) ∧
    (∀ n, ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b
        (C.centres n) (u.gradientCoeff n) p) ∧
    (∀ n, ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (C.patch n),
      u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
    AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) ∧
    AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta)

namespace IsCarrier

variable {μ : Measure E} [μ.IsAddHaarMeasure] {f : M → ℝ}
  {G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ}
  {Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ}
  {C : WeakW22Atlas (M := M) I} {u : WeakW22Raw I C}

omit [Nonempty M] in
theorem fn_eq (h : IsCarrier I b μ f G Q C u) : u.fn = f := h.1

omit [Nonempty M] in
theorem gradient_eq (h : IsCarrier I b μ f G Q C u) : u.gradient = G := h.2.1

omit [Nonempty M] in
theorem hessian_eq_ae (h : IsCarrier I b μ f G Q C u) :
    ∀ᵐ p ∂Pointwise.riemannianMeasure I μ b, u.hessian p = Q p := h.2.2.1

omit [Nonempty M] in
theorem symmetric (h : IsCarrier I b μ f G Q C u) :
    ∀ p x y, u.hessian p x y = u.hessian p y x := by
  rcases h with ⟨_, _, _, hsym, _⟩
  exact hsym

omit [Nonempty M] in
theorem cover (h : IsCarrier I b μ f G Q C u) :
    ∀ p : M, ∃ n, C.patch n ∈ nhds p := by
  rcases h with ⟨_, _, _, _, _, hcover, _⟩
  exact hcover

omit [Nonempty M] in
theorem weak_second (h : IsCarrier I b μ f G Q C u) :
    ∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I (C.centres n) u.fn)
      (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I C n) := by
  rcases h with ⟨_, _, _, _, _, _, hweak, _⟩
  exact hweak

omit [Nonempty M] in
theorem gradient_reconstruction (h : IsCarrier I b μ f G Q C u) :
    ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b
        (C.centres n) (u.gradientCoeff n) p := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hgr, _⟩
  exact hgr

omit [Nonempty M] in
theorem connection (h : IsCarrier I b μ f G Q C u) :
    ConnectionCompatibleWeakW22.HasConnectionHessian I b
      (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) C u := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hconn, _⟩
  exact hconn

omit [Nonempty M] in
theorem weighted (h : IsCarrier I b μ f G Q C u) :
    ∀ (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2),
      (∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
        ((MS.mu1 I μ b rho delta).restrict (C.patch n))) ∧
      (∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
        ((MS.mu2 I μ b rho delta).restrict (C.patch n))) ∧
      (∀ n, ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (C.patch n),
        u.gradient p = WeakCotangentGluing.localCotangentField I b
          (C.centres n) (u.gradientCoeff n) p) ∧
      (∀ n, ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (C.patch n),
        u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
      AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) ∧
      AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hweighted⟩
  exact hweighted

end IsCarrier

/-- Compatible compact weak neighborhoods assemble into a countable intrinsic
weak W22 carrier. Its physical coefficient bounds automatically provide all
weighted measurability and reconstruction slots. -/
theorem of_compatible_neighborhoods (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hsym : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b),
      ∀ v w, A p v w = A p w v)
    (hlocal : ∀ p : M, ∃ (c : M) (K S : Set E) (J : Fin 2 → Fin 2 → E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ 𝓝 p ∧
      IsOpen S ∧ K ∩ interior (range I) ⊆ S ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (J i j) (b i) (b j) S) ∧
      (∀ i, MemLp (fun q ↦ G q (chartFrameFib I c q (b i))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i))
        (chartFrameFib I c q (b j))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      u.fn = f ∧ u.gradient = G ∧
      (∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b), u.hessian p = A p) ∧
      (∀ p x y, u.hessian p x y = u.hessian p y x) ∧
      (∀ n, IsCompact (C.patch n)) ∧ (∀ p : M, ∃ n, C.patch n ∈ 𝓝 p) ∧
      (∀ n i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I (C.centres n) u.fn)
        (gradientCoeffChartReading I u n i) (rawSecondChartReading I u n i j)
        (b i) (b j) (WeakW22Atlas.testDomain I C n)) ∧
      (∀ n i, MemLp (u.gradientCoeff n i) 2
        ((Pointwise.riemannianMeasure I μ b).restrict (C.patch n))) ∧
      (∀ n i j, MemLp (u.hessianCoeff n i j) 2
        ((Pointwise.riemannianMeasure I μ b).restrict (C.patch n))) ∧
      (∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
        u.gradient p = WeakCotangentGluing.localCotangentField I b
          (C.centres n) (u.gradientCoeff n) p) ∧
      (∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
        u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
      ConnectionCompatibleWeakW22.HasConnectionHessian I b
        (RiemannianChartHessian.coefficients I) (Pointwise.riemannianMeasure I μ b) C u ∧
      ∀ (rho : M → ℝ) (delta : ℝ) (hE : Module.finrank ℝ E = 2),
        (∀ n i, AEStronglyMeasurable (u.gradientCoeff n i)
          ((MS.mu1 I μ b rho delta).restrict (C.patch n))) ∧
        (∀ n i j, AEStronglyMeasurable (u.hessianCoeff n i j)
          ((MS.mu2 I μ b rho delta).restrict (C.patch n))) ∧
        (∀ n, ∀ᵐ p ∂(MS.mu1 I μ b rho delta).restrict (C.patch n),
          u.gradient p = WeakCotangentGluing.localCotangentField I b
            (C.centres n) (u.gradientCoeff n) p) ∧
        (∀ n, ∀ᵐ p ∂(MS.mu2 I μ b rho delta).restrict (C.patch n),
          u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p) ∧
        AEStronglyMeasurable (invariantGradientNorm I u) (MS.mu1 I μ b rho delta) ∧
        AEStronglyMeasurable (invariantHessianNorm I hE u) (MS.mu2 I μ b rho delta) := by
  obtain ⟨C, u, huf, huG, huA, hcompact, hcover, hweak, hg, hh, hgr, hhr, hconn⟩ :=
    RiemannianCountableCoefficientWeakAtlas.of_compatible_neighborhoods I b μ
      (Pointwise.riemannianMeasure I μ b) f G A hA hlocal
  have hgrAE : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
      u.gradient p = WeakCotangentGluing.localCotangentField I b
        (C.centres n) (u.gradientCoeff n) p := fun n ↦
    ae_restrict_of_forall_mem (C.patch_measurable n) (hgr n)
  have hhrAE : ∀ n, ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).restrict (C.patch n),
      u.hessian p = localCovariant2Field I b (C.centres n) (u.hessianCoeff n) p := fun n ↦
    ae_restrict_of_forall_mem (C.patch_measurable n) (hhr n)
  have husym : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b),
      ∀ v w, u.hessian p v w = u.hessian p w v := by
    filter_upwards [hsym] with p hp
    rw [huA]
    exact hp
  obtain ⟨v, hvf, hvG, _hvgc, _hvraw, _hvhc, hvu, hvsym, hvweak, hvg, hvh,
      hvgr, hvhr, hvconn⟩ :=
    ConnectionSymmetricWeakCarrier.exists_symmetric I b
      (RiemannianChartHessian.coefficients I) μ (Pointwise.riemannianMeasure I μ b)
      C u husym hweak hg hh hgrAE hhrAE
        (hconn (Pointwise.riemannianMeasure I μ b))
  have hvA : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b), v.hessian p = A p := by
    filter_upwards [hvu] with p hp
    rw [hp, huA]
  refine ⟨C, v, hvf.trans huf, hvG.trans huG, hvA, hvsym, hcompact, hcover,
    hvweak, hvg, hvh, hvgr, hvhr, hvconn, ?_⟩
  · intro rho delta hE
    exact WeightedWeakCarrierReadings.weighted I b μ C v hvg hvh hvgr hvhr rho delta hE

/-- info: 'SteklovLean.RiemannianWeakW22CarrierAssembly.of_compatible_neighborhoods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW22CarrierAssembly.of_compatible_neighborhoods

/-- Packaged form of `of_compatible_neighborhoods`. -/
theorem exists_carrier (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hsym : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b),
      ∀ v w, A p v w = A p w v)
    (hlocal : ∀ p : M, ∃ (c : M) (K S : Set E) (J : Fin 2 → Fin 2 → E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ((extChartAt I c).symm '' K) ∈ nhds p ∧
      IsOpen S ∧ K ∩ interior (range I) ⊆ S ∧
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
        (ClosableManifold.chartRep I c f) (gradientFieldChartReading I b c G i)
        (J i j) (b i) (b j) S) ∧
      (∀ i, MemLp (fun q ↦ G q (chartFrameFib I c q (b i))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) ∧
      ∀ i j, MemLp (fun q ↦ A q (chartFrameFib I c q (b i))
        (chartFrameFib I c q (b j))) 2
        ((Pointwise.riemannianMeasure I μ b).restrict ((extChartAt I c).symm '' K))) :
    ∃ (C : WeakW22Atlas (M := M) I) (u : WeakW22Raw I C),
      IsCarrier I b μ f G A C u := by
  simpa only [IsCarrier] using
    of_compatible_neighborhoods I b μ f G A hA hsym hlocal

/-- info: 'SteklovLean.RiemannianWeakW22CarrierAssembly.exists_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakW22CarrierAssembly.exists_carrier

end SteklovLean.RiemannianWeakW22CarrierAssembly
