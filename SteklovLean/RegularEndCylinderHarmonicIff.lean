module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndPoleHarmonicIff
public import SteklovLean.PunctureCylinderHarmonic

@[expose] public section

/-! # Arbitrary-function harmonicity on the whole original cylinder tail

The same original pole chart gives the true cylinder PDE for every C2 scalar function.
All previous pole conclusions and the pointwise physical iff are retained. The surjective
literal exponential covering also gives equivalence on the entire physical chart source.
-/
noncomputable section
open Set Filter Manifold InnerProductSpace Metric Bundle
open scoped ContDiff Topology Manifold ComplexConjugate Laplacian
namespace SteklovLean.RegularEndCylinderHarmonicIff
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndGraph RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndClosedTail RegularEndSmoothParametrization
open HorizontalConjugateMetric ExteriorPunctureChart PuncturedInverseRemainder

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- Original minimality constructs the pole chart and its actual scalar harmonicity equivalence
simultaneously. No harmonicity premise or completed weak input is supplied. -/
theorem exists_original_cylinder_harmonic_iff (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ p : OpenPartialHomeomorph M ℂ,
    ∃ ψ h₁ h₂ : ℂ → ℂ,
      ((∀ x, e x = coordinateMap u x) ∧ c = (physicalChart D).trans e ∧
      e.source = {x | sourceRadius D < ‖x‖} ∩ (coordinateMap u) ⁻¹' {y | targetRadius D < ‖y‖} ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧ c.target = e.target ∧
      {x | targetRadius D + valueConstant D < ‖x‖} ⊆ e.source ∧
      e.source ⊆ {x | D.R < ‖x‖ ∧ 1 < ‖x‖} ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      ContMDiffOn I 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 2 c c.source ∧
      ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 c.symm c.target ∧
      (∀ x : positiveExteriorBase D.R,
        HasFDerivAt u (RegularEndHorizontalClosedForm.horizontalConjugateForm D.f x.1) x.1) ∧
      (∀ x ∈ e.source,
        ‖e x - x‖ ≤ valueConstant D / ‖x‖ ∧
        0 < PlanarLocalInverse.jacobian polarCoordinateOrthonormalBasis.toBasis
          RegularEndHorizontalPeriod.firstHorizontal u x ∧
        0 < metricFactor D.f x ∧ ∀ a d,
          inner ℝ (fderiv ℝ e x a) (fderiv ℝ e x d) =
            metricFactor D.f x * graphPullbackMetric (fderiv ℝ D.f x) a d) ∧
      HarmonicOnNhd e.symm e.target ∧ HarmonicOnNhd (F.toFun ∘ c.symm) c.target ∧
      0 < (targetRadius D)⁻¹ ∧ (1 : ℂ) ≠ 0 ∧
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹} ∧
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      ψ 0 = 0 ∧ AnalyticOnNhd ℂ ψ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₁ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℂ h₂ (ball 0 (targetRadius D)⁻¹) ∧
      AnalyticOnNhd ℝ (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      HarmonicOnNhd (Function.update (remainder e) 0 0) (ball 0 (targetRadius D)⁻¹) ∧
      (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall 0 ((targetRadius D)⁻¹ / 2),
        ‖iteratedFDeriv ℝ n (Function.update (remainder e) 0 0) z‖ ≤ C) ∧
      (let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
       ∀ x : positiveExteriorBase D.R, x.1 ∈ e.source →
         0 < (‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           inner ℝ (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x a))
             (mvfderiv I p (D.chart x : M) (RegularEndTangentFrame.tangentFrame D x b)) =
             ((‖e x.1‖⁻¹) ^ 4 * metricFactor D.f x.1) *
               inner ℝ (RegularEndTangentFrame.tangentFrame D x a) (RegularEndTangentFrame.tangentFrame D x b)) ∧
      ∀ z ∈ p.target,
        p.symm z ∈ D.endSet ∧
        baseComplex (frameBase D (p.symm z)) = (1 : ℂ) / z + 0 + z * h₁ z + conj (z * h₂ z) ∧
        (remainder e z).re = 0 ∧ (ψ z).re = (remainder e z).im ∧
        remainder e z = z * h₁ z + conj (z * h₂ z) ∧
        ‖remainder e z‖ ≤ 2 * valueConstant D * ‖z‖ ∧
        DifferentiableAt ℝ (remainder e) z ∧
        ‖fderiv ℝ (remainder e) z‖ ≤ 8 * HorizontalConjugateError.errorConstant D ) ∧
      (let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
       ∀ (f : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) 2 f p.source → ∀ q ∈ p.source,
         CovariantHessian.laplacian I (ImmersionLeviCivita.inducedLeviConnection F) f q = 0 ↔
           (Δ (f ∘ p.symm)) (p q) = 0) ∧
      (let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
       ∀ (f : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) 2 f p.source →
       ∀ z : ℂ, Real.log (targetRadius D) < z.re →
         (CovariantHessian.laplacian I (ImmersionLeviCivita.inducedLeviConnection F)
           f (p.symm (Complex.exp (-z))) = 0 ↔
         fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ f (p.symm (Complex.exp (-w))))) z 1 1 +
         fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ f (p.symm (Complex.exp (-w))))) z
           Complex.I Complex.I = 0)) := by
  obtain ⟨u, e, c, p, ψ, h₁, h₂, hall, hiff⟩ :=
    RegularEndPoleHarmonicIff.exists_original_pole_harmonic_iff D hE hminimal
  refine ⟨u, e, c, p, ψ, h₁, h₂, hall, hiff, ?_⟩
  rcases hall with ⟨heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu,
    hm, hH, hphysical, hT, hpole, hpf, hpi, hps, hpt, hphysTail, hpc, hpic,
    hψ0, hψa, h₁a, h₂a, hreg, hhar, hbounds, hmetric, hrest⟩
  dsimp only at hiff ⊢
  intro f hf z hz
  have hz' : Complex.exp (-z) ∈ p.target := by
    rw [hpt]
    change z ∈ (fun w : ℂ ↦ Complex.exp (-w)) ⁻¹'
      {w : ℂ | w ≠ 0 ∧ ‖w‖ < (targetRadius D)⁻¹}
    rw [PunctureCylinderHarmonic.preimage_disk (inv_pos.mp hT)]
    exact hz
  have hflat := hiff f hf (p.symm (Complex.exp (-z))) (p.map_target hz')
  rw [p.right_inv hz'] at hflat
  have hu : ContDiffOn ℝ 2 (f ∘ p.symm) p.target :=
    (hf.comp hpic (fun w hw ↦ p.map_target hw)).contDiffOn
  have hcover := PunctureCylinderHarmonic.laplacian_zero_iff
    (hu.contDiffAt (p.open_target.mem_nhds hz'))
  rw [PunctureCylinderHarmonic.cylinder_laplacian] at hcover
  exact hflat.trans hcover.symm

/-- Global equivalence on the entire chart source and entire cylinder tail, using the proved
surjectivity of the literal cover. The scalar function is chosen after the physical chart. -/
theorem exists_original_global_harmonic_iff (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ p : OpenPartialHomeomorph M ℂ,
      p.target = {w : ℂ | w ≠ 0 ∧ ‖w‖ < (targetRadius D)⁻¹} ∧
      p.source ⊆ D.endSet ∧
      {q | q ∈ D.endSet ∧ targetRadius D + valueConstant D < frameRadius D q} ⊆ p.source ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      (fun z : ℂ ↦ p.symm (Complex.exp (-z))) ''
        {z : ℂ | Real.log (targetRadius D) < z.re} = p.source ∧
      (let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
       let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
       ∀ (f : M → ℝ), ContMDiffOn I 𝓘(ℝ, ℝ) 2 f p.source →
         ((∀ q ∈ p.source,
           CovariantHessian.laplacian I (ImmersionLeviCivita.inducedLeviConnection F) f q = 0) ↔
         ∀ z : ℂ, Real.log (targetRadius D) < z.re →
           fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ f (p.symm (Complex.exp (-w))))) z 1 1 +
           fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ f (p.symm (Complex.exp (-w))))) z
             Complex.I Complex.I = 0)) := by
  obtain ⟨u, e, c, p, ψ, h₁, h₂, hall, hiff, hcyl⟩ :=
    exists_original_cylinder_harmonic_iff D hE hminimal
  rcases hall with ⟨heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu,
    hm, hH, hphysical, hT, hpole, hpf, hpi, hps, hpt, hphysTail, hpc, hpic,
    hψ0, hψa, h₁a, h₂a, hreg, hhar, hbounds, hmetric, hrest⟩
  have hcover := PunctureCylinderHarmonic.cover_image p (inv_pos.mp hT) hpt
  refine ⟨p, hpt, ?_, hphysTail, hpc, hpic, hcover, ?_⟩
  · rw [hps, hcs]
    exact inter_subset_left
  · dsimp only at hcyl ⊢
    intro f hf
    constructor
    · intro h z hz
      apply (hcyl f hf z hz).mp
      apply h
      rw [← hcover]
      exact ⟨z, hz, rfl⟩
    · intro h q hq
      rw [← hcover] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      exact (hcyl f hf z hz).mpr (h z hz)

end SteklovLean.RegularEndCylinderHarmonicIff

/-- info: 'SteklovLean.RegularEndCylinderHarmonicIff.exists_original_cylinder_harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCylinderHarmonicIff.exists_original_cylinder_harmonic_iff

/-- info: 'SteklovLean.RegularEndCylinderHarmonicIff.exists_original_global_harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCylinderHarmonicIff.exists_original_global_harmonic_iff
