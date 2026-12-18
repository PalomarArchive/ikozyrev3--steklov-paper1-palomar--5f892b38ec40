module

public import SteklovLean.CompactInteriorChartNeighbourhood
public import SteklovLean.RiemannianHessianPhysicalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianInteriorHessianLocalRegularity
open WeakCorrectedHessianGluing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Pointwise original second weak patches give actual compact physical
neighbourhoods of every interior point where the SAME intrinsic Hessian is L2. -/
theorem of_patches (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (Hpatch : ∀ c ∈ I.interior M, ∃ S : Set E, IsOpen S ∧ extChartAt I c c ∈ S ∧
      ∃ J : Fin 2 → Fin 2 → E → ℝ, ∀ i j,
        WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ (ClosableManifold.chartRep I c f)
          (InvariantFieldChartLimits.gradientFieldChartReading I b c G i) (J i j) (b i) (b j) S) :
    RiemannianInteriorHessian.Represents I b μ f G A →
    ∀ c ∈ I.interior M, ∃ K : Set M, IsCompact K ∧ K ⊆ I.interior M ∧
      (∃ V : Set M, IsOpen V ∧ c ∈ V ∧ V ⊆ K) ∧
      MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE A)
        2 ((Pointwise.riemannianMeasure I μ b).restrict K) := by
  intro hA c hc
  obtain ⟨S, hS, hcS, J, Hweak⟩ := Hpatch c hc
  obtain ⟨U, hU, hcU, hlocal⟩ := RiemannianHessianPhysicalL2.on_compact I μ b hE f G A c J hS Hweak hA
  obtain ⟨K, hK, hKS, hKC, hKU, V, hV, hcV, hVK⟩ :=
    CompactInteriorChartNeighbourhood.exists_compact I c hc hS hcS hU hcU
  have hKT : K ⊆ (extChartAt I c).target := fun y hy ↦ (hKC hy).1
  refine ⟨(extChartAt I c).symm '' K,
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hKT), ?_,
    ⟨V, hV, hcV, hVK⟩, hlocal K hK hKS hKC hKU⟩
  rintro p ⟨y, hy, rfl⟩
  apply (BoundaryInteriorAtlas.mem_chartU_iff_isInteriorPoint I c _
    ((extChartAt I c).map_target (hKT hy))).mp
  rw [(extChartAt I c).right_inv (hKT hy)]
  exact hKC hy

end SteklovLean.RiemannianInteriorHessianLocalRegularity

/-- info: 'SteklovLean.RiemannianInteriorHessianLocalRegularity.of_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorHessianLocalRegularity.of_patches
