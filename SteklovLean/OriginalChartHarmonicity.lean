module

public import SteklovLean.ConstructedMinimalOriginalChart
public import SteklovLean.ConformalPaperF1

@[expose] public section

/-! Harmonic original coordinates from the actual metric of the inverse parametrization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter
open scoped ContDiff Topology RealInnerProductSpace Laplacian
namespace SteklovLean.OriginalChartHarmonicity
open ImmersionCoordinates ImmersionInducedMetric ImmersionPullbackMetric
open ImmersionMinimalCoordinates ImmersionLeviCivita
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I)

/-- The actual immersion differential factors through the actual inverse-chart
parametrization, by differentiating its identity on the open chart source. -/
theorem differential_factorization (p : OpenPartialHomeomorph M ℂ)
    (hs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ p p.source)
    {q : M} (hq : q ∈ p.source)
    (hψ : DifferentiableAt ℝ (F.toFun ∘ p.symm) (p q)) :
    ambientDifferential F q =
      (fderiv ℝ (F.toFun ∘ p.symm) (p q)).comp (mvfderiv I p q) := by
  have heq : ((F.toFun ∘ p.symm) ∘ p) =ᶠ[𝓝 q] F.toFun := by
    filter_upwards [p.open_source.mem_nhds hq] with x hx
    simp only [Function.comp_apply,p.left_inv hx]
  have hd := mfderiv_comp q hψ.mdifferentiableAt
    ((hs.contMDiffAt (p.open_source.mem_nhds hq)).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq,mfderiv_eq_fderiv] at hd
  exact hd

/-- The inverse parametrization metric gives the forward intrinsic metric
with its reciprocal factor. Both metrics are those of the original immersion. -/
theorem forward_metric (p : OpenPartialHomeomorph M ℂ)
    (hs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ p p.source)
    (factor : ℂ → ℝ) (hfactor : ∀ z ∈ p.target, 0 < factor z)
    (hψ : ∀ z ∈ p.target, DifferentiableAt ℝ (F.toFun ∘ p.symm) z)
    (hm : ∀ z ∈ p.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ p.symm) z u) (fderiv ℝ (F.toFun ∘ p.symm) z v) =
        factor z * inner ℝ u v)
    {q : M} (hq : q ∈ p.source) (u v : TangentSpace I q) :
    inner ℝ (mvfderiv I p q u) (mvfderiv I p q v) =
      (factor (p q))⁻¹ * pullbackInner F q u v := by
  have ht := p.map_source hq
  have hd := differential_factorization F p hs hq (hψ _ ht)
  have h := hm (p q) ht (mvfderiv I p q u) (mvfderiv I p q v)
  rw [pullbackInner_apply,hd]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h,← mul_assoc,inv_mul_cancel₀ (hfactor _ ht).ne',one_mul]

/-- Minimality gives harmonic coordinate readings in any genuine smooth chart
whose actual inverse immersion has the stated positive conformal metric. -/
theorem harmonic_coordinates (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)
    (hE : Module.finrank ℝ E = 2) (p : OpenPartialHomeomorph M ℂ)
    (hs : ContMDiffOn I 𝓘(ℝ,ℂ) ∞ p p.source)
    (hi : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ p.symm p.target)
    (factor : ℂ → ℝ) (hfactor : ∀ z ∈ p.target, 0 < factor z)
    (hm : ∀ z ∈ p.target, ∀ u v : ℂ,
      inner ℝ (fderiv ℝ (F.toFun ∘ p.symm) z u) (fderiv ℝ (F.toFun ∘ p.symm) z v) =
        factor z * inner ℝ u v)
    (hminimal : ∀ q ∈ p.source, PointwiseMinimalAt F hE q) :
    ∀ i : Fin 3, InnerProductSpace.HarmonicOnNhd
      (F.immersionCoordinate i ∘ p.symm) p.target := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ ↦ rfl⟩
  have hψ : ContDiffOn ℝ ∞ (F.toFun ∘ p.symm) p.target :=
    (hF.contMDiffOn.comp hi (fun _ hz ↦ p.map_target hz)).contDiffOn
  have hforward (q : M) (hq : q ∈ p.source) (u v : TangentSpace I q) :
      inner ℝ (mvfderiv I p q u) (mvfderiv I p q v) =
        (factor (p q))⁻¹ * inner ℝ u v := by
    exact forward_metric F p hs factor hfactor
      (fun z hz ↦ (hψ.contDiffAt (p.open_target.mem_nhds hz)).differentiableAt (by simp)) hm hq u v
  intro i
  have hscalar : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.immersionCoordinate i) :=
    (ambientCoordinate i).contMDiff.comp hF
  have hread : ContDiffOn ℝ ∞ (F.immersionCoordinate i ∘ p.symm) p.target :=
    (hscalar.contMDiffOn.comp hi (fun _ hz ↦ p.map_target hz)).contDiffOn
  intro z hz
  refine ⟨(hread.contDiffAt (p.open_target.mem_nhds hz)).of_le (by simp),?_⟩
  filter_upwards [p.open_target.mem_nhds hz] with y hy
  have hq := p.map_target hy
  have hzero := coordinateLaplacian_eq_zero_of_pointwiseMinimalAt F hE i
    (p.symm y) (hminimal _ hq)
  have hflat := (ConformalPaperF1.laplacian_eq_zero_iff_flat I
    (inducedLeviConnection F) (inducedLeviConnection_metric F) (inducedLeviConnection_torsion_eq_zero F)
    p (hs.of_le (by simp)) (hi.of_le (by simp))
    (fun q ↦ factor (p q)) (fun q hq ↦ hfactor _ (p.map_source hq)) hforward
    Complex.orthonormalBasisOneI (F.immersionCoordinate i)
    (hscalar.contMDiffOn.of_le (by simp)) hq).mp hzero
  change (Δ (F.immersionCoordinate i ∘ p.symm)) y = 0
  simpa only [p.right_inv hy] using hflat

end SteklovLean.OriginalChartHarmonicity
/-- info: 'SteklovLean.OriginalChartHarmonicity.differential_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartHarmonicity.differential_factorization
/-- info: 'SteklovLean.OriginalChartHarmonicity.forward_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartHarmonicity.forward_metric

/-- info: 'SteklovLean.OriginalChartHarmonicity.harmonic_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.OriginalChartHarmonicity.harmonic_coordinates
