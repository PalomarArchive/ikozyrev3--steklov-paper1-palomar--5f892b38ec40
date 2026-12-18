module

public import SteklovLean.FinitePunctureConformalMetricOverlap
public import SteklovLean.ConformalPunctureCoordinateOverlap

@[expose] public section

/-!
# The metric identity for an actual puncture-chart transition

Two puncture charts that read the same surface metric conformally induce the
Euclidean conformal pullback identity for their literal transition map.  This
module proves the missing manifold chain-rule step; no transition derivative
or plane metric identity is supplied as an extra hypothesis.
-/

noncomputable section

open Bundle Filter Metric Set Topology ChartedSpace IsManifold Manifold
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.ConformalPunctureChartTransitionMetric

open FinitePunctureConformalMetricOverlap
open ConformalPunctureCoordinateOverlap

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

private theorem mdifferentiableAt_of_contMDiffOn
    {E H E' H' N N' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace N'] [ChartedSpace H' N']
    {f : N → N'} {s : Set N} (hs : IsOpen s)
    (hf : ContMDiffOn I I' 1 f s) {x : N} (hx : x ∈ s) :
    MDifferentiableAt I I' f x :=
  ((hf x hx).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
    (hs.mem_nhds hx)

/-- The differential of an actual partial-homeomorphism chart followed by
the differential of its inverse is the identity on chart vectors. -/
theorem mfderiv_apply_mfderiv_symm
    (p : OpenPartialHomeomorph M ℂ)
    (hp : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1 p p.source)
    (hpInv : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      p.symm p.target)
    {z : ℂ} (hz : z ∈ p.target) (u : ℂ) :
    mvfderiv (𝓡∂ 2) p (p.symm z)
        (mfderiv (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
          p.symm z u) = u := by
  have hq : p.symm z ∈ p.source := p.map_target hz
  have hpAt : MDifferentiableAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
      p (p.symm z) :=
    mdifferentiableAt_of_contMDiffOn p.open_source hp hq
  have hpInvAt : MDifferentiableAt (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
      p.symm z :=
    mdifferentiableAt_of_contMDiffOn p.open_target hpInv hz
  have heq : (p ∘ p.symm : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (p.open_target.mem_nhds hz)
      (fun y hy ↦ p.right_inv hy)
  have hchain := mfderiv_comp z hpAt hpInvAt
  have hid :
      mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
          (p ∘ p.symm : ℂ → ℂ) z =
        mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
          (id : ℂ → ℂ) z :=
    heq.mfderiv_eq
  rw [hchain, mfderiv_eq_fderiv, fderiv_id] at hid
  have happ := DFunLike.congr_fun hid u
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (NormedSpace.fromTangentSpace (p (p.symm z))) happ

/-- The derivative of the literal transition `p' ∘ p⁻¹` is the
composition of the two actual manifold derivatives. -/
theorem fderiv_transition_apply
    (p p' : OpenPartialHomeomorph M ℂ)
    (hpInv : ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      p.symm p.target)
    (hp' : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      p' p'.source)
    {z : ℂ} (hz : z ∈ p.target) (hoverlap : p.symm z ∈ p'.source)
    (u : ℂ) :
    fderiv ℝ (fun y ↦ p' (p.symm y)) z u =
      mvfderiv (𝓡∂ 2) p' (p.symm z)
        (mfderiv (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
          p.symm z u) := by
  have hpInvAt : MDifferentiableAt (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
      p.symm z :=
    mdifferentiableAt_of_contMDiffOn p.open_target hpInv hz
  have hp'At : MDifferentiableAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ)
      p' (p.symm z) :=
    mdifferentiableAt_of_contMDiffOn p'.open_source hp' hoverlap
  have hchain := mfderiv_comp z hp'At hpInvAt
  rw [mfderiv_eq_fderiv] at hchain
  have happ := DFunLike.congr_fun hchain u
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (NormedSpace.fromTangentSpace (p' (p.symm z))) happ

/-- Two actual conformal puncture charts for the same Riemannian metric give
the precise punctured-plane identity consumed by the analytic transition-germ
theorem. -/
theorem transition_metric_identity
    (p p' : J → OpenPartialHomeomorph M ℂ)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      (p l).symm (p l).target)
    (hp' : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p' l) (p' l).source)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu nu : J → ℂ → ℝ)
    (hmu : IsConformalPunctureMetric p g mu)
    (hnu : IsConformalPunctureMetric p' g nu)
    (l : J) {z : ℂ} (hz : z ∈ (p l).target)
    (hoverlap : (p l).symm z ∈ (p' l).source) (u v : ℂ) :
    mu l z * inner ℝ u v =
      nu l (p' l ((p l).symm z)) *
        inner ℝ
          (fderiv ℝ (fun y ↦ p' l ((p l).symm y)) z u)
          (fderiv ℝ (fun y ↦ p' l ((p l).symm y)) z v) := by
  let q := (p l).symm z
  let a := mfderiv (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
    (p l).symm z u
  let b := mfderiv (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2)
    (p l).symm z v
  have hq : q ∈ (p l).source := (p l).map_target hz
  have hzback : p l q = z := (p l).right_inv hz
  have hfirst := hmu l q hq a b
  have hsecond := hnu l q hoverlap a b
  rw [hzback,
    mfderiv_apply_mfderiv_symm (p l) (hp l) (hpInv l) hz u,
    mfderiv_apply_mfderiv_symm (p l) (hp l) (hpInv l) hz v] at hfirst
  rw [hsecond] at hfirst
  rw [fderiv_transition_apply (p l) (p' l) (hpInv l) (hp' l) hz hoverlap u,
    fderiv_transition_apply (p l) (p' l) (hpInv l) (hp' l) hz hoverlap v]
  exact hfirst.symm

/-- A smooth extension through zero of the literal transition between two
actual conformal puncture charts has the required holomorphic or
antiholomorphic transition germ.  The conformal factors are evaluated only
off zero and may therefore be singular at the added point. -/
theorem conformalTransitionGerm_of_actual_chart_transition
    (p p' : J → OpenPartialHomeomorph M ℂ)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      (p l).symm (p l).target)
    (hp' : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p' l) (p' l).source)
    (gSurf : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu nu : J → ℂ → ℝ)
    (hmuMetric : IsConformalPunctureMetric p gSurf mu)
    (hnuMetric : IsConformalPunctureMetric p' gSurf nu)
    (l : J) (change inv : ℂ → ℂ)
    (hzero : change 0 = 0) (hsmooth : ContDiffAt ℝ 1 change 0)
    (hinvDiff : DifferentiableAt ℝ inv (change 0))
    (hinv : inv ∘ change =ᶠ[𝓝 (0 : ℂ)] id)
    (htarget : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (p l).target)
    (hoverlap : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (p l).symm z ∈ (p' l).source)
    (hchange : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      change =ᶠ[𝓝 z] (fun y ↦ p' l ((p l).symm y)))
    (hmu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < mu l z)
    (hnu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < nu l (change z)) :
    ConformalTransitionGerm change := by
  have hmetric : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ u v : ℂ,
      mu l z * inner ℝ u v =
        nu l (change z) *
          inner ℝ (fderiv ℝ change z u) (fderiv ℝ change z v) := by
    filter_upwards [htarget, hoverlap, hchange] with z hz hzover hlocal
    have hvalue : change z = p' l ((p l).symm z) := hlocal.self_of_nhds
    have hderiv : fderiv ℝ change z =
        fderiv ℝ (fun y ↦ p' l ((p l).symm y)) z :=
      hlocal.fderiv_eq
    intro u v
    simpa [hvalue, hderiv] using
      transition_metric_identity p p' hp hpInv hp' gSurf mu nu
        hmuMetric hnuMetric l hz hzover u v
  exact conformalTransitionGerm_of_punctured_metric_pullback_of_leftInverse
    change inv hzero hsmooth hinvDiff hinv (mu l) (fun z ↦ nu l (change z))
      hmu hnu hmetric

/-- Family-level constructor for the exact overlap object used by coordinate
invariance.  All analytic orientation data are derived from the two actual
metric readings.  The remaining inputs are topological/smooth overlap facts:
the two extensions fix zero, agree locally with the literal chart
transitions, and are inverse on small disks. -/
def conformalCoordinateGermOverlap_of_actual_charts
    (order : J → ℕ) (p p' : J → OpenPartialHomeomorph M ℂ)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      (p l).symm (p l).target)
    (hp' : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) 1
      (p' l) (p' l).source)
    (hp'Inv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) 1
      (p' l).symm (p' l).target)
    (gSurf : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu nu : J → ℂ → ℝ)
    (hmuMetric : IsConformalPunctureMetric p gSurf mu)
    (hnuMetric : IsConformalPunctureMetric p' gSurf nu)
    (toFun invFun : J → ℂ → ℂ)
    (htoZero : ∀ l, toFun l 0 = 0) (hinvZero : ∀ l, invFun l 0 = 0)
    (htoSmooth : ∀ l, ContDiffAt ℝ 1 (toFun l) 0)
    (hinvSmooth : ∀ l, ContDiffAt ℝ 1 (invFun l) 0)
    (R S : J → ℝ) (hR : ∀ l, 0 < R l) (hS : ∀ l, 0 < S l)
    (hleft : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} →
      invFun l (toFun l z) = z)
    (hright : ∀ l z, z ∈ ball (0 : ℂ) (S l) \ {0} →
      toFun l (invFun l z) = z)
    (hpTarget : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (p l).target)
    (hp'Target : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (p' l).target)
    (htoOverlap : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (p l).symm z ∈ (p' l).source)
    (hinvOverlap : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      (p' l).symm z ∈ (p l).source)
    (htoEq : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      toFun l =ᶠ[𝓝 z] (fun y ↦ p' l ((p l).symm y)))
    (hinvEq : ∀ l, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      invFun l =ᶠ[𝓝 z] (fun y ↦ p l ((p' l).symm y)))
    (hmuPos : ∀ l z, z ∈ (p l).target → 0 < mu l z)
    (hnuPos : ∀ l z, z ∈ (p' l).target → 0 < nu l z) :
    ConformalCoordinateGermOverlap order := by
  have hleftEventually (l : J) :
      invFun l ∘ toFun l =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (hR l)] with z hz
    by_cases hz0 : z = 0
    · subst z
      simp [Function.comp_apply, htoZero l, hinvZero l]
    · exact hleft l z ⟨hz, by simpa using hz0⟩
  have hrightEventually (l : J) :
      toFun l ∘ invFun l =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (hS l)] with z hz
    by_cases hz0 : z = 0
    · subst z
      simp [Function.comp_apply, htoZero l, hinvZero l]
    · exact hright l z ⟨hz, by simpa using hz0⟩
  have hmu (l : J) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < mu l z :=
    (hpTarget l).mono (fun z hz ↦ hmuPos l z hz)
  have hnu (l : J) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < nu l z :=
    (hp'Target l).mono (fun z hz ↦ hnuPos l z hz)
  have hnuTo (l : J) :
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < nu l (toFun l z) := by
    filter_upwards [htoOverlap l, htoEq l] with z hzover hlocal
    rw [hlocal.self_of_nhds]
    exact hnuPos l _ ((p' l).map_source hzover)
  have hmuInv (l : J) :
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < mu l (invFun l z) := by
    filter_upwards [hinvOverlap l, hinvEq l] with z hzover hlocal
    rw [hlocal.self_of_nhds]
    exact hmuPos l _ ((p l).map_source hzover)
  refine
    { toFun := toFun
      invFun := invFun
      to_conformal := ?_
      inv_conformal := ?_
      left_inv := ⟨R, hR, hleft⟩
      right_inv := ⟨S, hS, hright⟩ }
  · intro l
    exact conformalTransitionGerm_of_actual_chart_transition
      p p' hp hpInv hp' gSurf mu nu hmuMetric hnuMetric l
      (toFun l) (invFun l) (htoZero l) (htoSmooth l)
      (by simpa [htoZero l] using
        (hinvSmooth l).differentiableAt one_ne_zero)
      (hleftEventually l) (hpTarget l) (htoOverlap l) (htoEq l)
      (hmu l) (hnuTo l)
  · intro l
    exact conformalTransitionGerm_of_actual_chart_transition
      p' p hp' hp'Inv hp gSurf nu mu hnuMetric hmuMetric l
      (invFun l) (toFun l) (hinvZero l) (hinvSmooth l)
      (by simpa [hinvZero l] using
        (htoSmooth l).differentiableAt one_ne_zero)
      (hrightEventually l) (hp'Target l) (hinvOverlap l) (hinvEq l)
      (hnu l) (hmuInv l)

end SteklovLean.ConformalPunctureChartTransitionMetric

section AxiomCheck

open SteklovLean.ConformalPunctureChartTransitionMetric

/-- info: 'SteklovLean.ConformalPunctureChartTransitionMetric.transition_metric_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transition_metric_identity

/-- info: 'SteklovLean.ConformalPunctureChartTransitionMetric.conformalTransitionGerm_of_actual_chart_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalTransitionGerm_of_actual_chart_transition

/-- info: 'SteklovLean.ConformalPunctureChartTransitionMetric.conformalCoordinateGermOverlap_of_actual_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conformalCoordinateGermOverlap_of_actual_charts

end AxiomCheck
