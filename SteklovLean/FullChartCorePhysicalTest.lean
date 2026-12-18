module

public import SteklovLean.FullChartPhysicalScalarPullback
public import SteklovLean.FullChartCoreAreaPair

@[expose] public section

/-! # Constructing local Green tests from actual physical C1 functions
The old compact core chooses one smooth coordinate cutoff inside the old
unit domain. Every physical C1 function supported in that core then gives
a compact C1-within test with exactly the original values and derivatives.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCorePhysicalTest
open FullChartPhysicalScalarPullback FullChartCenteredAreaMeasure FullChartCoreAreaPair
open FullChartCoreDomain FullChartAffineWeakJet AffineHaarWeakTransport
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover HalfSpaceW22Extension
open HalfSpaceW22SeamClosure HalfSpaceWithinGreen FullChartBoundaryPullbackApprox

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "c" => C.centres P.chartIndex

local notation "D" => planeTarget e P.modelPoint c

/-- The original compact core expressed in the old centered coordinates. -/
def coreCoordinates : Set CoordinatePlane := T '' (extChartAt I c '' P.core)

theorem isCompact_coreCoordinates : IsCompact (coreCoordinates e C P) :=
  (P.compact_core.image_of_continuousOn ((continuousOn_extChartAt c).mono
    P.core_subset_source)).image (T).continuous

/-- Geometry chooses this cutoff before the physical test function. -/
theorem exists_core_cutoff :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ domain e C P ∧ ∀ q ∈ P.core, χ (T (extChartAt I c q)) = 1 := by
  have hK := isCompact_coreCoordinates e C P
  have hKD : coreCoordinates e C P ⊆ domain e C P := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact reading_mem_domain e C P hq
  obtain ⟨K, hKc, hKK, hKD'⟩ := exists_compact_between hK (isOpen_domain e C P) hKD
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, CoordinatePlane) (n := ⊤) hK.isClosed hKK
  have hχK : tsupport (χ : CoordinatePlane → ℝ) ⊆ K := by
    apply closure_minimal _ hKc.isClosed
    intro y hy
    by_contra hn
    exact hy (hχzero y hn)
  refine ⟨χ, χ.contMDiff.contDiff, hKc.of_isClosed_subset (isClosed_tsupport _) hχK,
    hχK.trans hKD', ?_⟩
  intro q hq
  exact (eventually_nhdsSet_iff_forall.mp hχone _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩).self_of_nhds

/-- If an additional open coordinate set contains the whole physical core,
the geometric cutoff can be chosen inside both that set and the chart domain.
This is the support control needed when a local Green identity is available
only on a prescribed coordinate neighborhood. -/
theorem exists_core_cutoff_in_open {U : Set CoordinatePlane} (hU : IsOpen U)
    (hKU : coreCoordinates e C P ⊆ U) :
    ∃ χ : CoordinatePlane → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ domain e C P ∩ U ∧
      ∀ q ∈ P.core, χ (T (extChartAt I c q)) = 1 := by
  have hK := isCompact_coreCoordinates e C P
  have hKD : coreCoordinates e C P ⊆ domain e C P := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact reading_mem_domain e C P hq
  have hKDU : coreCoordinates e C P ⊆ domain e C P ∩ U := fun y hy ↦
    ⟨hKD hy, hKU hy⟩
  obtain ⟨K, hKc, hKK, hKDU'⟩ :=
    exists_compact_between hK ((isOpen_domain e C P).inter hU) hKDU
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, CoordinatePlane) (n := ⊤)
      hK.isClosed hKK
  have hχK : tsupport (χ : CoordinatePlane → ℝ) ⊆ K := by
    apply closure_minimal _ hKc.isClosed
    intro y hy
    by_contra hn
    exact hy (hχzero y hn)
  refine ⟨χ, χ.contMDiff.contDiff,
    hKc.of_isClosed_subset (isClosed_tsupport _) hχK, hχK.trans hKDU', ?_⟩
  intro q hq
  exact (eventually_nhdsSet_iff_forall.mp hχone _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩).self_of_nhds

/-- Localize the original physical reading using the geometric coordinate cutoff. -/
def localizedRead (χ : CoordinatePlane → ℝ) (f : M → ℝ) (y : CoordinatePlane) : ℝ :=
  χ y * read e P.modelPoint c f y

/-- C1 regularity is needed only within the physical closed half-plane. -/
theorem contDiffOn_localizedRead {χ : CoordinatePlane → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχD : tsupport χ ⊆ domain e C P) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ContDiffOn ℝ 1 (localizedRead e C P χ f) upperHalfPlane := by
  intro y hy
  by_cases hs : y ∈ tsupport χ
  · exact hχ.contDiffAt.contDiffWithinAt.mul
      (contDiffWithinAt_read e P.modelPoint c P.modelPoint_mem_frontier hf
        (core_upper_mem_target e C P (hχD hs) hy))
  · have he : χ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hs
    apply ContDiffAt.contDiffWithinAt
    apply (show ContDiffAt ℝ 1 (fun _ : CoordinatePlane ↦ (0 : ℝ)) y from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [he] with v hv
    simp only [localizedRead, hv, zero_mul]

/-- For a core-supported physical function the cutoff disappears on the full target. -/
theorem localizedRead_eq_on_target {χ : CoordinatePlane → ℝ}
    (hχone : ∀ q ∈ P.core, χ (T (extChartAt I c q)) = 1)
    {f : M → ℝ} (hfS : tsupport f ⊆ P.core) :
    EqOn (localizedRead e C P χ f) (read e P.modelPoint c f) D := by
  intro y hy
  have ht := inverse_mem_target e P.modelPoint c hy
  by_cases hp : (extChartAt I c).symm ((T).symm y) ∈ P.core
  · have h1 := hχone _ hp
    rw [(extChartAt I c).right_inv ht, Homeomorph.apply_symm_apply] at h1
    simp only [localizedRead, h1, one_mul]
  · have h0 : f ((extChartAt I c).symm ((T).symm y)) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hfS h))
    simp only [localizedRead, FullChartPhysicalScalarPullback.read, h0, mul_zero]

/-- The equality of physical readings is a within germ, so all derivatives
are the actual manifold differential, with no leftover cutoff term. -/
theorem withinPartial_localizedRead {χ : CoordinatePlane → ℝ}
    (hχone : ∀ q ∈ P.core, χ (T (extChartAt I c q)) = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfS : tsupport f ⊆ P.core)
    {y : CoordinatePlane} (hy : y ∈ D) (i : Fin 2) :
    withinPartial (localizedRead e C P χ f) i y =
      ChartDirectionalDerivative.D I (halfSpaceBasis e) c i f ((extChartAt I c).symm ((T).symm y)) := by
  have hT : Tendsto ((T).symm : CoordinatePlane → E) (𝓝[upperHalfPlane] y)
      (𝓝[range I] ((T).symm y)) := (T).symm.continuous.continuousWithinAt.tendsto_nhdsWithin
    (fun v hv ↦ uncenter_mem_range e P.modelPoint P.modelPoint_mem_frontier hv)
  have ht := hT (extChartAt_target_mem_nhdsWithin_of_mem (inverse_mem_target e P.modelPoint c hy))
  have he : localizedRead e C P χ f =ᶠ[𝓝[upperHalfPlane] y] read e P.modelPoint c f := by
    filter_upwards [ht] with v hv
    exact localizedRead_eq_on_target e C P hχone hfS
      ⟨(T).symm v, hv, Homeomorph.apply_symm_apply T v⟩
  have hU := planeTarget_subset_upper e C P hy
  rw [withinPartial, he.fderivWithin_eq_of_mem hU]
  exact withinPartial_read e P.modelPoint c P.modelPoint_mem_frontier hf hy hU i

/-- Every actual C1 physical function supported in the old core supplies an
admissible local Green test and exact physical value and derivative readings. -/
theorem exists_test {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfS : tsupport f ⊆ P.core) :
    ∃ φ : CoordinatePlane → ℝ, ContDiffOn ℝ 1 φ upperHalfPlane ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ domain e C P ∧ EqOn φ (read e P.modelPoint c f) D ∧
      ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
        ChartDirectionalDerivative.D I (halfSpaceBasis e) c i f ((extChartAt I c).symm ((T).symm y)) := by
  obtain ⟨χ, hχ, hχc, hχD, hχone⟩ := exists_core_cutoff e C P
  refine ⟨localizedRead e C P χ f, contDiffOn_localizedRead e C P (hχ.of_le (by norm_num)) hχD hf,
    hχc.mul_right, tsupport_mul_subset_left.trans hχD, localizedRead_eq_on_target e C P hχone hfS, ?_⟩
  intro y hy i
  exact withinPartial_localizedRead e C P hχone hf hfS hy i

/-- The physical core test with its ambient coordinate support additionally
confined to an arbitrary open set containing the core coordinates. -/
theorem exists_test_in_open {U : Set CoordinatePlane} (hU : IsOpen U)
    (hKU : coreCoordinates e C P ⊆ U) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfS : tsupport f ⊆ P.core) :
    ∃ φ : CoordinatePlane → ℝ, ContDiffOn ℝ 1 φ upperHalfPlane ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ domain e C P ∩ U ∧ EqOn φ (read e P.modelPoint c f) D ∧
      ∀ y ∈ D, ∀ i : Fin 2, withinPartial φ i y =
        ChartDirectionalDerivative.D I (halfSpaceBasis e) c i f
          ((extChartAt I c).symm ((T).symm y)) := by
  obtain ⟨χ, hχ, hχc, hχDU, hχone⟩ := exists_core_cutoff_in_open e C P hU hKU
  refine ⟨localizedRead e C P χ f,
    contDiffOn_localizedRead e C P (hχ.of_le (by norm_num))
      (hχDU.trans inter_subset_left) hf,
    hχc.mul_right, tsupport_mul_subset_left.trans hχDU,
    localizedRead_eq_on_target e C P hχone hfS, ?_⟩
  intro y hy i
  exact withinPartial_localizedRead e C P hχone hf hfS hy i

end SteklovLean.FullChartCorePhysicalTest

/-- info: 'SteklovLean.FullChartCorePhysicalTest.coreCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.coreCoordinates

/-- info: 'SteklovLean.FullChartCorePhysicalTest.isCompact_coreCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.isCompact_coreCoordinates

/-- info: 'SteklovLean.FullChartCorePhysicalTest.exists_core_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.exists_core_cutoff

/-- info: 'SteklovLean.FullChartCorePhysicalTest.localizedRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.localizedRead

/-- info: 'SteklovLean.FullChartCorePhysicalTest.contDiffOn_localizedRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.contDiffOn_localizedRead

/-- info: 'SteklovLean.FullChartCorePhysicalTest.localizedRead_eq_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.localizedRead_eq_on_target

/-- info: 'SteklovLean.FullChartCorePhysicalTest.withinPartial_localizedRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.withinPartial_localizedRead

/-- info: 'SteklovLean.FullChartCorePhysicalTest.exists_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.exists_test

/-- info: 'SteklovLean.FullChartCorePhysicalTest.exists_core_cutoff_in_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.exists_core_cutoff_in_open

/-- info: 'SteklovLean.FullChartCorePhysicalTest.exists_test_in_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCorePhysicalTest.exists_test_in_open
