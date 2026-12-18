module

public import SteklovLean.GlobalLeviCandidate

@[expose] public section

/-!
# Levi--Civita connection of an intrinsic Riemannian metric

The existing chart-partition construction is independent of any immersion.
For an installed `C¹` Riemannian metric it supplies a continuous,
metric-compatible and torsion-free tangent connection.  This file packages
that construction as the canonical intrinsic connection used by the conformal
Paper 1 development.
-/

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianLeviCivita

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- An intrinsic `C¹` metric admits a continuous metric-compatible,
torsion-free tangent connection, unique on differentiable sections. -/
theorem exists_connection :
    ∃ cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p),
      cov.ContMDiffCovariantDerivative 0 ∧
      TangentContorsion.TangentMetricCompatible cov ∧
      cov.torsion = 0 ∧
      ∀ (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)),
        TangentContorsion.TangentMetricCompatible cov' →
        cov'.torsion = 0 →
        ∀ {x : M} {sigma : (x : M) → TangentSpace I x},
          MDiffAt (T% sigma) x → cov sigma x = cov' sigma x := by
  obtain ⟨chi, hcont, -, -, hsub, hlf, hsum⟩ :=
    PartGlue.exists_chartPartition (M := M) I
  let cov := GlobalLeviCandidate.ofPartition I chi hsub hlf hsum
  refine ⟨cov, ?_, ?_, ?_, ?_⟩
  · exact GlobalLeviCandidate.ofPartition_contMDiffCovariantDerivative_zero_of_smooth
      I chi hcont hsub hlf hsum
  · exact GlobalLeviCandidate.ofPartition_metric I chi hsub hlf hsum
  · exact GlobalLeviCandidate.ofPartition_torsion_eq_zero I chi hsub hlf hsum
  · intro cov' hmetric' htorsion' x sigma hsigma
    exact GlobalLeviCandidate.ofPartition_agree_at
      I chi hsub hlf hsum cov' hmetric' htorsion' hsigma

/-- A fixed intrinsic Levi--Civita connection. -/
def connection : CovariantDerivative I E (fun p : M ↦ TangentSpace I p) :=
  (exists_connection I).choose

theorem connection_contMDiff_zero :
    (connection (M := M) I).ContMDiffCovariantDerivative 0 :=
  (exists_connection (M := M) I).choose_spec.1

theorem connection_metric :
    TangentContorsion.TangentMetricCompatible (connection (M := M) I) :=
  (exists_connection (M := M) I).choose_spec.2.1

theorem connection_torsion_eq_zero : (connection (M := M) I).torsion = 0 :=
  (exists_connection (M := M) I).choose_spec.2.2.1

/-- Pointwise Levi--Civita uniqueness on a differentiable section. -/
theorem connection_agree_at
    (cov' : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hmetric' : TangentContorsion.TangentMetricCompatible cov')
    (htorsion' : cov'.torsion = 0)
    {x : M} {sigma : (x : M) → TangentSpace I x}
    (hsigma : MDiffAt (T% sigma) x) :
    connection (M := M) I sigma x = cov' sigma x :=
  (exists_connection (M := M) I).choose_spec.2.2.2 cov' hmetric' htorsion' hsigma

end SteklovLean.RiemannianLeviCivita

section AxiomCheck

/-- info: 'SteklovLean.RiemannianLeviCivita.exists_connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianLeviCivita.exists_connection

/-- info: 'SteklovLean.RiemannianLeviCivita.connection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianLeviCivita.connection

/-- info: 'SteklovLean.RiemannianLeviCivita.connection_agree_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianLeviCivita.connection_agree_at

end AxiomCheck
