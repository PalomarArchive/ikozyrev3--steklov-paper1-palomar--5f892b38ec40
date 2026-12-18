module

public import SteklovLean.BoundaryInteriorAtlas
public import SteklovLean.LeviCompatibleWeakW22

@[expose] public section

/-!
# Weak representative gluing across a null-volume physical boundary

Interior chart compatibility is enough to glue on the full chart-source cover:
the previous module proves that both covers have the same restricted weighted
volume measures. Scalar measurability and dependent tensor equality are kept
separate. The original manifold, including its boundary, is retained throughout.

The actual Levi-Hessian condition on the full raw atlas is equivalent to testing
it on the honest interior patches. This does not extend weak integration-by-parts
test domains or construct the completed Sobolev carrier or its boundary trace.
-/

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace SteklovLean.BoundaryWeakGluing

open BoundaryInteriorAtlas GenuineWeakW22 LeviCompatibleWeakW22
open WeakRepresentativeGluing InducedCorrectedHessianBundle WeakCorrectedHessianGluing
open ImmersionCoordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)

/-- A predicate verified almost everywhere on every interior patch holds
almost everywhere globally, with no all-points interior-cover premise. -/
theorem ae_of_interior_readings (w : M → ℝ≥0∞) {P : M → Prop}
    (h : ∀ n, ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      (C.interiorPatch I n), P p) :
    ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w, P p := by
  have hall : ∀ᵐ p ∂(Pointwise.riemannianMeasure I μ b).withDensity w,
      ∀ n, p ∈ C.interiorPatch I n → P p :=
    ae_all_iff.mpr (fun n ↦
      (ae_restrict_iff' (C.isOpen_interiorPatch I n).measurableSet).mp (h n))
  filter_upwards [hall, C.ae_cover_interior I μ b w] with p hp hcover
  obtain ⟨n, hn⟩ := hcover
  exact hp n hn

/-- Scalar/vector representatives known only almost-everywhere measurably on
interior patches admit one measurable global representative. Its chart readings
are valid on the full sources with the physical boundary retained. -/
theorem exists_measurable_glue_of_interior
    {B : Type*} [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B]
    (w : M → ℝ≥0∞) (f : ℕ → M → B)
    (hf : ∀ n, AEStronglyMeasurable (f n)
      (((Pointwise.riemannianMeasure I μ b).withDensity w).restrict (C.interiorPatch I n)))
    (hcompat : ∀ n m, f n =ᵐ[
      ((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (C.interiorPatch I n ∩ C.interiorPatch I m)] f m) :
    ∃ g : M → B, Measurable g ∧ ∀ n,
      g =ᵐ[((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        ((C.fullAtlas I).patch n)] f n := by
  apply exists_measurable_ae_glue_of_restrict
    ((Pointwise.riemannianMeasure I μ b).withDensity w) (C.fullAtlas I).patch f
    (C.fullAtlas I).patch_measurable
  · intro n
    rw [← C.restrict_interiorPatch_eq_fullAtlas I μ b w n]
    exact hf n
  · exact (C.fullAtlas I).cover
  · intro n m
    rw [← C.restrict_interiorOverlap_eq_fullAtlas I μ b w n m]
    exact hcompat n m

/-- Choose the first full chart for a dependent fibre-valued field. No
measurable structure on the total tensor bundle is presumed. -/
def dependentInteriorGlue {Fiber : M → Type*} (f : ∀ (_n : ℕ) (p : M), Fiber p) :
    ∀ p : M, Fiber p :=
  dependentFirstCoverGlue (C.fullAtlas I).patch f (C.fullAtlas I).cover

/-- Almost-everywhere compatibility on the interior overlaps gives the
dependent field's correct readings on every full chart source. -/
theorem dependentInteriorGlue_ae_eq_full
    {Fiber : M → Type*} (w : M → ℝ≥0∞) (f : ∀ (_n : ℕ) (p : M), Fiber p)
    (hcompat : ∀ n m, ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      (C.interiorPatch I n ∩ C.interiorPatch I m), f n p = f m p) (n : ℕ) :
    ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
      ((C.fullAtlas I).patch n), dependentInteriorGlue I C f p = f n p := by
  apply dependentFirstCoverGlue_ae_eq_restrict _ _ _ (C.fullAtlas I).patch_measurable
    (C.fullAtlas I).cover
  intro n m
  rw [← C.restrict_interiorOverlap_eq_fullAtlas I μ b w n m]
  exact hcompat n m

variable [T2Space M]

/-- The retained connection equation on the full raw atlas can be proved from
honest interior-chart readings alone. This is an equality-of-representatives
statement; weak test-support extension remains a separate obligation. -/
theorem hasLeviHessian_iff_interior
    (F : C2Immersion (M := M) I) (w : M → ℝ≥0∞)
    (u : WeakW22Raw I (C.fullAtlas I)) :
    HasLeviHessian I b F ((Pointwise.riemannianMeasure I μ b).withDensity w)
        (C.fullAtlas I) u ↔
      ∀ n, ∀ᵐ p ∂((Pointwise.riemannianMeasure I μ b).withDensity w).restrict
        (C.interiorPatch I n),
        u.hessian p = localCorrectedHessian F b (C.centres n)
          (u.gradientCoeff n) (u.rawSecondCoeff n) p := by
  constructor
  · intro h n
    rw [C.restrict_interiorPatch_eq_fullAtlas I μ b w n]
    exact h n
  · intro h n
    have hn := h n
    rw [C.restrict_interiorPatch_eq_fullAtlas I μ b w n] at hn
    exact hn

/-- info: 'SteklovLean.BoundaryWeakGluing.ae_of_interior_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_of_interior_readings

/-- info: 'SteklovLean.BoundaryWeakGluing.exists_measurable_glue_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_measurable_glue_of_interior

/-- info: 'SteklovLean.BoundaryWeakGluing.dependentInteriorGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dependentInteriorGlue

/-- info: 'SteklovLean.BoundaryWeakGluing.dependentInteriorGlue_ae_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dependentInteriorGlue_ae_eq_full

/-- info: 'SteklovLean.BoundaryWeakGluing.hasLeviHessian_iff_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasLeviHessian_iff_interior


end SteklovLean.BoundaryWeakGluing
