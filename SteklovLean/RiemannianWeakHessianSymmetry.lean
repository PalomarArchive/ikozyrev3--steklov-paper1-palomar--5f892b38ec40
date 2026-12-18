module

public import SteklovLean.RiemannianHessianPatchReading
public import SteklovLean.WeakSecondSymmetry

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology Manifold
namespace SteklovLean.RiemannianWeakHessianSymmetry
open ImmersionCoordinates WeakCorrectedHessianGluing InducedCorrectedHessianBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E)

/-- Weak coordinate symmetry transfers to the actual local physical tensor,
without assuming measurability of its symmetry predicate. -/
theorem local_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : M) (f : E → ℝ) (g : Fin 2 → E → ℝ) (J : Fin 2 → Fin 2 → E → ℝ)
    {S : Set E} (hS : IsOpen S)
    (hw : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ f (g i) (J i j) (b i) (b j) S) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (chartAt H c).source,
      extChartAt I c p ∈ S → ∀ v w,
        RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c g J p v w =
        RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c g J p w v := by
  have hc : ∀ᵐ y ∂μ, y ∈ S → y ∈ (extChartAt I c).target → ∀ v w : E,
      CovariantHessianTransition.correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (WeakCorrectedHessianTransition.basisBilinear b (fun i j ↦ J i j y))
        (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) c ((extChartAt I c).symm y)) v w =
      CovariantHessianTransition.correctedChartHessian
        (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (WeakCorrectedHessianTransition.basisBilinear b (fun i j ↦ J i j y))
        (InducedLeviChristoffelTransition.chartChristoffel
          (RiemannianLeviCivita.connection (M := M) I) c ((extChartAt I c).symm y)) w v := by
    filter_upwards [WeakSecondSymmetry.family μ b hS hw] with y hy hyS hyT v w
    simp only [CovariantHessianTransition.correctedChartHessian_apply]
    rw [WeakSecondSymmetry.basisBilinear_symm b _ (hy hyS) v w]
    change _ - (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (RiemannianChartHessian.coefficients I c ((extChartAt I c).symm y) v w) =
      _ - (WeakCotangentTransition.basisCovector b (fun i ↦ g i y))
        (RiemannianChartHessian.coefficients I c ((extChartAt I c).symm y) w v)
    rw [RiemannianChartHessian.coefficients_symm I c ((extChartAt I c).symm y)
      (by simpa only [extChartAt_source] using (extChartAt I c).map_target hyT) v w]
  have hp := RiemannianPhysicalHessianOverlap.ae_overlap I μ b c c (P := fun p ↦
    extChartAt I c p ∈ S → ∀ v w,
      RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c g J p v w =
      RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart (I := I) b c g J p w v) ?_
  · simpa only [inter_self] using hp
  · filter_upwards [ae_restrict_of_ae hc,
      ae_restrict_mem (measurableSet_ext_coord_change_target (I := I) c c)]
      with y hy hyT
    have ht := ext_coord_change_target_subset c c hyT
    intro hyS v w
    rw [(extChartAt I c).right_inv ht] at hyS
    unfold RiemannianWeakCorrectedHessianTransition.localCorrectedHessianFromChart
    rw [(extChartAt I c).right_inv ht]
    unfold GenuineWeakW22.chartCovariant2
    simp only [ContinuousLinearMap.comp_apply]
    exact hy hyS ht _ _

/-- The same glued original Hessian is symmetric AE in the physical interior. -/
theorem interior_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b).restrict (I.interior M),
      ∀ v w, A p v w = A p w v := by
  apply LocalAECountableCover.on_set
  intro p hp
  obtain ⟨c, r, hr, J, hU, hpU, hUi, hdom, hw, he⟩ := hA p hp
  let U := (extChartAt I c).source ∩ (extChartAt I c) ⁻¹' Metric.ball (extChartAt I c c) r
  refine ⟨U, hU, hpU, ?_⟩
  have hl := local_ae I b μ c (ClosableManifold.chartRep I c f)
    (InvariantFieldChartLimits.gradientFieldChartReading I b c G) J Metric.isOpen_ball hw
  have hlr := ae_restrict_of_ae_restrict_of_subset
    (show I.interior M ∩ U ⊆ (chartAt H c).source from fun x hx ↦ (hdom x hx.2).1) hl
  have her := ae_restrict_of_ae_restrict_of_subset
    (show I.interior M ∩ U ⊆ U from inter_subset_right) he
  have hur := ae_restrict_of_ae_restrict_of_subset
    (show I.interior M ∩ U ⊆ U from inter_subset_right)
    (ae_restrict_mem hU.measurableSet (μ := riemannianMeasure (M := M) I μ b))
  filter_upwards [hlr, her, hur] with x hx heq hxU v w
  rw [heq]
  exact hx (hdom x hxU).2.1 v w

/-- The zero-off-interior representative already selected by the original
solver is symmetric AE on the whole physical manifold. -/
theorem ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hz : ∀ p, p ∉ I.interior M → A p = 0) :
    ∀ᵐ p ∂(riemannianMeasure (M := M) I μ b), ∀ v w, A p v w = A p w v := by
  have hi := (ae_restrict_iff' (I.isOpen_interior (M := M) (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)).measurableSet).mp
    (interior_ae I b μ f G A hA)
  filter_upwards [hi] with p hp v w
  by_cases hpi : p ∈ I.interior M
  · exact hp hpi v w
  · rw [hz p hpi]
    rfl

/-- Replace only an AE-null exceptional set to obtain pointwise symmetry,
retaining the same scalar/covector weak semantics and all compact L2 bounds. -/
theorem exists_symmetric (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : M → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (A : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hA : RiemannianInteriorHessian.Represents I b μ f G A)
    (hz : ∀ p, p ∉ I.interior M → A p = 0)
    (hE : Module.finrank ℝ E = 2)
    (hL : ∀ K : Set M, IsCompact K →
      MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE A) 2
        ((riemannianMeasure (M := M) I μ b).restrict K)) :
    ∃ B : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
      (∀ p v w, B p v w = B p w v) ∧
      (∀ᵐ p ∂riemannianMeasure (M := M) I μ b, B p = A p) ∧
      RiemannianInteriorHessian.Represents I b μ f G B ∧
      (∀ p, p ∉ I.interior M → B p = 0) ∧
      ∀ K : Set M, IsCompact K →
        MemLp (intrinsicHessianHilbertSchmidtNorm (I := I) hE B) 2
          ((riemannianMeasure (M := M) I μ b).restrict K) := by
  classical
  let B : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
    fun p ↦ if (∀ v w, A p v w = A p w v) then A p else 0
  have he : ∀ᵐ p ∂riemannianMeasure (M := M) I μ b, B p = A p := by
    filter_upwards [ae I b μ f G A hA hz] with p hp
    exact if_pos hp
  refine ⟨B, ?_, he, ?_, ?_, ?_⟩
  · intro p v w
    dsimp only [B]
    split_ifs with hp
    · exact hp v w
    · rfl
  · intro p hp
    obtain ⟨c, r, hr, J, hU, hpU, hUi, hdom, hw, hread⟩ := hA p hp
    refine ⟨c, r, hr, J, hU, hpU, hUi, hdom, hw, ?_⟩
    filter_upwards [ae_restrict_of_ae he, hread] with x hx hxread
    exact hx.trans hxread
  · intro p hp
    dsimp only [B]
    split_ifs
    · exact hz p hp
    · rfl
  · intro K hK
    apply (hL K hK).ae_eq
    filter_upwards [ae_restrict_of_ae he] with p hp
    unfold intrinsicHessianHilbertSchmidtNorm
    dsimp only
    rw [hp]

end SteklovLean.RiemannianWeakHessianSymmetry

/-- info: 'SteklovLean.RiemannianWeakHessianSymmetry.local_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakHessianSymmetry.local_ae

/-- info: 'SteklovLean.RiemannianWeakHessianSymmetry.interior_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakHessianSymmetry.interior_ae

/-- info: 'SteklovLean.RiemannianWeakHessianSymmetry.ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakHessianSymmetry.ae

/-- info: 'SteklovLean.RiemannianWeakHessianSymmetry.exists_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianWeakHessianSymmetry.exists_symmetric
