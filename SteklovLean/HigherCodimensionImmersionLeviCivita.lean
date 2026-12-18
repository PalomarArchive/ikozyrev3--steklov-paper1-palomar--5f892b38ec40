module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionPullbackMetric
public import SteklovLean.GlobalLeviCandidate

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# The Levi--Civita connection of an immersed surface

A genuine C² immersion induces a C¹ Riemannian metric.  On a smooth finite-dimensional
second-countable Hausdorff source manifold, the existing chart-partition construction therefore
produces a metric-compatible, torsion-free tangent connection whose action on smooth sections is
continuous.  No C³ immersion or C² metric is required.
-/

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.HigherCodimensionImmersionLeviCivita

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- A C² immersion of a smooth finite-dimensional source admits a continuous
metric-compatible, torsion-free tangent connection for its induced C¹ metric.  The final clause
is the pointwise uniqueness statement available for differentiable sections. -/
theorem exists_inducedLeviConnection (F : C2Immersion n (M := M) I) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    ∃ cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p),
      cov.ContMDiffCovariantDerivative 0 ∧
      TangentContorsion.TangentMetricCompatible cov ∧
      cov.torsion = 0 ∧
      ∀ (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)),
        TangentContorsion.TangentMetricCompatible cov' →
        cov'.torsion = 0 →
        ∀ {x : M} {σ : (x : M) → TangentSpace I x},
          MDiffAt (T% σ) x → cov σ x = cov' σ x := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨chi, hcont, -, -, hsub, hlf, hsum⟩ :=
    PartGlue.exists_chartPartition (M := M) I
  let cov := GlobalLeviCandidate.ofPartition I chi hsub hlf hsum
  refine ⟨cov, ?_, ?_, ?_, ?_⟩
  · exact GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum
  · exact GlobalLeviCandidate.ofPartition_metric I chi hsub hlf hsum
  · exact GlobalLeviCandidate.ofPartition_torsion_eq_zero I chi hsub hlf hsum
  · intro cov' hmetric' htorsion' x σ hσ
    exact GlobalLeviCandidate.ofPartition_agree_at
      I chi hsub hlf hsum cov' hmetric' htorsion' hσ

/-- A choice of the induced metric-compatible, torsion-free connection. -/
def inducedLeviConnection (F : C2Immersion n (M := M) I) :
    CovariantDerivative I E (fun p : M ↦ TangentSpace I p) :=
  (exists_inducedLeviConnection F).choose

theorem inducedLeviConnection_contMDiff_zero (F : C2Immersion n (M := M) I) :
    (inducedLeviConnection F).ContMDiffCovariantDerivative 0 :=
  (exists_inducedLeviConnection F).choose_spec.1

theorem inducedLeviConnection_metric (F : C2Immersion n (M := M) I) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨g.toRiemannianMetric⟩
    TangentContorsion.TangentMetricCompatible (inducedLeviConnection F) :=
  (exists_inducedLeviConnection F).choose_spec.2.1

theorem inducedLeviConnection_torsion_eq_zero (F : C2Immersion n (M := M) I) :
    (inducedLeviConnection F).torsion = 0 :=
  (exists_inducedLeviConnection F).choose_spec.2.2.1

theorem inducedLeviConnection_agree_at
    (F : C2Immersion n (M := M) I)
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' :
      let g := pullbackContMDiffRiemannianMetric F
      letI : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
        ⟨g.toRiemannianMetric⟩
      TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {x : M} {σ : (x : M) → TangentSpace I x} (hσ : MDiffAt (T% σ) x) :
    inducedLeviConnection F σ x = cov' σ x :=
  (exists_inducedLeviConnection F).choose_spec.2.2.2 cov' hmetric' htorsion' hσ

end SteklovLean.HigherCodimensionImmersionLeviCivita

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.exists_inducedLeviConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.exists_inducedLeviConnection

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_contMDiff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_contMDiff_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_metric

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_torsion_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_torsion_eq_zero

/-- info: 'SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_agree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionLeviCivita.inducedLeviConnection_agree_at

end AxiomCheck
