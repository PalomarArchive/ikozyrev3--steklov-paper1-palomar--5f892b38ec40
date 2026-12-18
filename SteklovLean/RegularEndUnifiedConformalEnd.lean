module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import SteklovLean.RegularEndCylinderHarmonicIff
public import SteklovLean.RegularEndPhysicalAsymptotics
public import SteklovLean.RegularEndConformalCylinder
public import SteklovLean.RegularEndCylinderIdentification

@[expose] public section

/-! # One original chart with all components of the conformal-end normal form

Original minimality selects the geometric witnesses once. The pole normal form, arbitrary
physical harmonicity iff, growing cylinder metric and every mixed physical coordinate error
are then proved for those same witnesses. The two literal physical cylinder parametrizations
are identified explicitly. The carrier remains the original R3 regular graph end; the full
article-level regular-end constructor and higher-codimension scope are separate obligations.
-/
noncomputable section
open Set Filter Manifold InnerProductSpace Metric Bundle
open scoped ContDiff Topology Manifold ComplexConjugate Laplacian RealInnerProductSpace
namespace SteklovLean.RegularEndUnifiedConformalEnd
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open ImmersionPullbackMetric RegularEndGraph RegularEndConformalEmbedding RegularEndConjugateAsymptotics
open RegularEndPhysicalChart RegularEndClosedTail RegularEndSmoothParametrization
open HorizontalConjugateMetric ExteriorPunctureChart PuncturedInverseRemainder ReciprocalRemainderMap
open RegularEndPhysicalAsymptotics PolarReciprocalCoordinate PolarTailDerivatives
open RegularEndConformalCylinder RegularEndCartesianParametrization ExteriorCylinderCover

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- All currently proved conformal-end conclusions hold simultaneously for one original
physical chart, constructed from original minimality, with every analytic correction derived. -/
theorem exists_unified_conformal_end (D : ExteriorRegularGraphEnd F)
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
           Complex.I Complex.I = 0)) ∧
      (0 < targetRadius D ∧
      (let U := {p : WithLp 2 (ℝ × ℝ) | Real.log (targetRadius D) < (WithLp.ofLp p).1}
       ContDiffOn ℝ 2 (coverMap e) U ∧
       ContMDiffOn 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I 2 (cartesianParam D ∘ coverMap e) U ∧
       ContDiffOn ℝ 1 (cylinderFactor D e) U ∧
       (coverMap e) '' U = e.source ∧
       (∀ t θ : ℝ,
         (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ + 2 * Real.pi)) =
           (cartesianParam D ∘ coverMap e) (WithLp.toLp 2 (t, θ))) ∧
       (∀ p ∈ U,
         (cartesianParam D ∘ coverMap e) p ∈ D.endSet ∧
         Real.exp (2 * (WithLp.ofLp p).1) ≤ cylinderFactor D e p ∧
         cylinderFactor D e p ≤ 2 * Real.exp (2 * (WithLp.ofLp p).1) ∧
         0 < cylinderFactor D e p ∧
         frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ≤ Real.exp (WithLp.ofLp p).1 ∧
         Real.exp (WithLp.ofLp p).1 ≤ 3 * frameRadius D ((cartesianParam D ∘ coverMap e) p) / 2 ∧
         |(WithLp.ofLp p).1 - Real.log (frameRadius D ((cartesianParam D ∘ coverMap e) p))| ≤
           2 * valueConstant D / (frameRadius D ((cartesianParam D ∘ coverMap e) p)) ^ 2 ∧
         ∀ a b : WithLp 2 (ℝ × ℝ),
           graphPullbackMetric (fderiv ℝ D.f (coverMap e p))
             (fderiv ℝ (coverMap e) p a) (fderiv ℝ (coverMap e) p b) =
               cylinderFactor D e p * inner ℝ a b) ∧
       (let metric := pullbackContMDiffRiemannianMetric F
        letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨metric.toRiemannianMetric⟩
        ∀ p ∈ U, ∀ a b : WithLp 2 (ℝ × ℝ),
          inner ℝ
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p a)
            (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) I (cartesianParam D ∘ coverMap e) p b) =
              cylinderFactor D e p * inner ℝ a b))) ∧
      (∀ z : ℂ, p.symm (Complex.exp (-z)) =
        (cartesianParam D ∘ coverMap e) (baseComplex.symm z)) ∧
    ∃ a : OpenPartialHomeomorph ℂ ℂ, ∃ ε δ S₀ : ℝ,
      ((∀ z, a z = coord (Function.update (remainder e) 0 0) z) ∧
      a 0 = 0 ∧ a.symm 0 = 0 ∧ 0 < ε ∧ 0 < δ ∧ 0 < S₀ ∧
      ball 0 ε ⊆ a.source ∧ ball 0 δ ⊆ a.target ∧
      AnalyticOnNhd ℝ a (ball 0 ε) ∧ AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧
      HasFDerivAt a.symm (ContinuousLinearMap.id ℝ ℂ) 0 ∧
      (let Q := fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)
       AnalyticOnNhd ℝ Q (ball 0 δ) ∧ Q 0 = 0 ∧
       HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0 ∧
       (∀ ξ ∈ ball 0 δ, a.symm ξ = ξ * (1 + Q ξ)) ∧
       (∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖Q ξ‖ ≤ C * ‖ξ‖ ^ 2 ∧ ‖fderiv ℝ Q ξ‖ ≤ C * ‖ξ‖ ∧
         ‖a.symm ξ - ξ‖ ≤ C * ‖ξ‖ ^ 3) ∧
       ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ closedBall 0 (δ / 2),
         ‖iteratedFDeriv ℝ n a.symm ξ‖ ≤ C ∧ ‖iteratedFDeriv ℝ n Q ξ‖ ≤ C) ∧
      ∀ q ∈ D.endSet, S₀ < frameRadius D q →
        q ∈ p.source ∧ p q ∈ a.source ∧
        (baseComplex (frameBase D q))⁻¹ ∈ ball 0 (δ / 2) ∧
        a (p q) = (baseComplex (frameBase D q))⁻¹ ∧
        a.symm ((baseComplex (frameBase D q))⁻¹) = p q) ∧
    ∃ L : ℂ → ℂ, ∃ θ : ℝ → ℝ → ℝ, ∃ ρ S : ℝ,
      (L = LogarithmicCorrection.correction
        (fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)) ∧
      0 < δ ∧ 0 < ρ ∧ ρ < δ ∧ 0 < S ∧ D.R ≤ S ∧ 1 ≤ S ∧ 2 / ρ ≤ S ∧
      AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧ AnalyticOnNhd ℝ L (ball 0 ρ) ∧
      L 0 = 0 ∧ HasFDerivAt L (0 : ℂ →L[ℝ] ℂ) 0 ∧
      (∀ r φ : ℝ, θ r φ = φ - (L (reciprocal r φ)).im) ∧
      (∀ r φ : ℝ, θ r (φ + 2 * Real.pi) = θ r φ + 2 * Real.pi) ∧
      (∀ r : ℝ, S < r → ∀ φ : ℝ,
        physicalPoint D r φ ∈ D.endSet ∧ frameRadius D (physicalPoint D r φ) = r ∧
        physicalPoint D r φ ∈ p.source ∧ punctureReading D p r φ = a.symm (reciprocal r φ) ∧
        cylinderTime D p r φ = Real.log r - (L (reciprocal r φ)).re ∧
        punctureReading D p r φ = Complex.exp (-(cylinderTime D p r φ : ℂ) - (θ r φ : ℂ) * Complex.I)) ∧
      ∀ k ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, S < r → ∀ φ : ℝ,
        |mixedPartial (fun s ψ ↦ cylinderTime D p s ψ - Real.log s) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        |mixedPartial (fun s ψ ↦ θ s ψ - ψ) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        ‖mixedPartial (fun s ψ ↦ punctureReading D p s ψ - reciprocal s ψ) k ℓ r φ‖ ≤ C / r ^ (k + 2)) ∧
      (∀ r : ℝ, S < r → ∀ φ : ℝ,
        Real.log (targetRadius D) < cylinderTime D p r φ ∧
        physicalPoint D r φ = (cartesianParam D ∘ coverMap e)
          (baseComplex.symm ((cylinderTime D p r φ : ℂ) + (θ r φ : ℂ) * Complex.I))) := by
  obtain ⟨u, e, c, p, ψ, h₁, h₂, hall, hiff, hcyl⟩ :=
    RegularEndCylinderHarmonicIff.exists_original_cylinder_harmonic_iff D hE hminimal
  have hfull := hall
  rcases hall with ⟨heq, hceq, hes, het, hcs, hct, htail, hs, he, hi, hcc, hcci, hdu,
    hm, hH, hphysical, hR, hpole, hpf, hpi, hps, hpt, hphysTail, hpc, hpic,
    hψ0, hψa, h₁a, h₂a, hreg, hhar, hbounds, hmetric, hrest⟩
  have hident := RegularEndCylinderIdentification.puncture_cylinder_eq D e c p hceq hpi
  refine ⟨u, e, c, p, ψ, h₁, h₂, hfull, hiff, hcyl, ?_, hident, ?_⟩
  · exact cylinder_for_chart D e het he hi hs
      (fun x hx ↦ by rw [hes] at hx; exact hx.1)
      (fun x hx ↦ (hm x hx).1) (fun x hx ↦ (hm x hx).2.2.2)
  · have hreading (z : ℂ) (hz : z ∈ p.target) :
        baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z := by
      obtain ⟨_, hh, _, _, hf, _⟩ := hrest z hz
      rw [hh, hf, one_div, add_zero]
      ring
    obtain ⟨a, ε, δ, S₀, hinv⟩ := RegularEndReciprocalCoordinate.exists_inverse_for_chart
      D e p hR hpt hphysTail hreg hreading (fun z hz ↦ (hrest z hz).2.2.2.2.2.1)
    have hinvFull := hinv
    rcases hinv with ⟨ha, ha0, hai0, hε, hδ, hS₀, has, hat, haa, hia, hid, hQ, htailInv⟩
    obtain ⟨hQa, hQ0, hQd, hQfac, _, _⟩ := hQ
    obtain ⟨L, θ, ρ, S, hasym⟩ := exists_asymptotics_for_chart D e p a δ S₀ hai0 hδ hS₀
      hia hid ⟨hQa, hQ0, hQd, hQfac⟩ htailInv
    refine ⟨a, ε, δ, S₀, hinvFull, L, θ, ρ, S, hasym, ?_⟩
    rcases hasym with ⟨hL, _, hρ, hρδ, hS, hSD, hS1, hSρ, _, hLa, hL0, hLd,
      hθ, hperiod, hpoints, hdecay⟩
    intro r hr φ
    have hptData := hpoints r hr φ
    let z : ℂ := (cylinderTime D p r φ : ℂ) + (θ r φ : ℂ) * Complex.I
    have hzexp : p (physicalPoint D r φ) = Complex.exp (-z) := by
      calc
        _ = Complex.exp (-(cylinderTime D p r φ : ℂ) - (θ r φ : ℂ) * Complex.I) :=
          hptData.2.2.2.2.2
        _ = Complex.exp (-z) := congrArg Complex.exp (by dsimp only [z]; ring)
    have hzt : Complex.exp (-z) ∈ p.target := hzexp ▸ p.map_source hptData.2.2.1
    have hzcyl : Real.log (targetRadius D) < z.re := by
      rw [hpt] at hzt
      change z ∈ (fun w : ℂ ↦ Complex.exp (-w)) ⁻¹'
        {w : ℂ | w ≠ 0 ∧ ‖w‖ < (targetRadius D)⁻¹} at hzt
      rwa [PunctureCylinderHarmonic.preimage_disk (inv_pos.mp hR)] at hzt
    refine ⟨by simpa [z] using hzcyl, ?_⟩
    rw [← hident z, ← hzexp, p.left_inv hptData.2.2.1]

end SteklovLean.RegularEndUnifiedConformalEnd

/-- info: 'SteklovLean.RegularEndUnifiedConformalEnd.exists_unified_conformal_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndUnifiedConformalEnd.exists_unified_conformal_end
