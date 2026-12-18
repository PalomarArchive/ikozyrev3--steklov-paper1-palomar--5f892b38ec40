module

public import SteklovLean.FullChartFinitePhysicalTests

@[expose] public section

/-! # Actual compact physical test partitions
Interior chart localization comes from compactness and the original atlas.
A compact boundary cutoff, selected before the test, separates a compact test
into a boundary-neighborhood part and a part supported in the manifold interior.
-/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology BigOperators
namespace SteklovLean.PhysicalCompactTestPartition
open BoundaryInteriorAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

/-- A compact physical support in the interior constructs finitely many C1
pieces in the original atlas, with exact reconstruction and compact support. -/
theorem exists_interior_localization (C : CountableChartCover (M := M) I)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hfc : HasCompactSupport f)
    (hfI : tsupport f ⊆ I.interior M) :
    ∃ s : Finset ℕ, ∃ ψ : s → M → ℝ,
      (∀ i, ContMDiff I 𝓘(ℝ, ℝ) 1 (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ C.interiorPatch I i) ∧
      ∀ p, ∑ i, ψ i p = f p := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcover : tsupport f ⊆ ⋃ n, C.interiorPatch I n := by
    intro p hp
    obtain ⟨n, hn⟩ := C.cover p
    exact mem_iUnion.mpr ⟨n, hn, hfI hp⟩
  obtain ⟨s, hs⟩ := hfc.elim_finite_subcover (C.interiorPatch I) (C.isOpen_interiorPatch I) hcover
  have hs' : tsupport f ⊆ ⋃ i : s, C.interiorPatch I i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨his, hpi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hpi⟩
  obtain ⟨weights, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport f)
    (fun i : s ↦ C.interiorPatch I i) (fun i ↦ C.isOpen_interiorPatch I i) hs'
  refine ⟨s, fun i p ↦ weights i p * f p, ?_, ?_⟩
  · intro i
    exact ⟨((weights i).contMDiff.of_le (by norm_num)).mul hf, hfc.mul_left,
      tsupport_mul_subset_left.trans (hw i)⟩
  · intro p
    rw [← Finset.sum_mul]
    by_cases hp : p ∈ tsupport f
    · have hone : ∑ i, weights i p = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using weights.sum_eq_one hp
      rw [hone, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]

/-- Geometry constructs one compact smooth cutoff before all physical tests.
Its two test pieces are compact C1, with the first supported in U and the
second supported in the manifold interior. They reconstruct f everywhere. -/
theorem exists_boundary_interior_split (hboundary : IsCompact (I.boundary M))
    {U : Set M} (hU : IsOpen U) (hBU : I.boundary M ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ p, χ p ∈ Icc 0 1) ∧
      (∀ᶠ p in 𝓝ˢ (I.boundary M), χ p = 1) ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f → HasCompactSupport f →
        ContMDiff I 𝓘(ℝ, ℝ) 1 (fun p ↦ χ p * f p) ∧
        HasCompactSupport (fun p ↦ χ p * f p) ∧ tsupport (fun p ↦ χ p * f p) ⊆ U ∧
        ContMDiff I 𝓘(ℝ, ℝ) 1 (fun p ↦ (1 - χ p) * f p) ∧
        HasCompactSupport (fun p ↦ (1 - χ p) * f p) ∧
        tsupport (fun p ↦ (1 - χ p) * f p) ⊆ I.interior M ∧
        ∀ p, χ p * f p + (1 - χ p) * f p = f p := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hBK, hKU⟩ := exists_compact_between hboundary hU hBU
  obtain ⟨χ, hχone, hχzero, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hboundary.isClosed hBK
  have hχK : tsupport (χ : M → ℝ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hn
    exact hp (hχzero p hn)
  have hχc : HasCompactSupport (χ : M → ℝ) := hK.of_isClosed_subset (isClosed_tsupport _) hχK
  refine ⟨χ, χ.contMDiff, hχc, hχK.trans hKU, hχrange, hχone, ?_⟩
  intro f hf hfc
  refine ⟨(χ.contMDiff.of_le (by norm_num)).mul hf, hfc.mul_left,
    tsupport_mul_subset_left.trans (hχK.trans hKU),
    (contMDiff_const.sub (χ.contMDiff.of_le (by norm_num))).mul hf, hfc.mul_left, ?_, ?_⟩
  · rw [← I.compl_boundary]
    intro p hp hpb
    have he : (fun q ↦ (1 - χ q) * f q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp hχone p hpb] with q hq
      rw [hq, sub_self, zero_mul]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  · intro p
    ring

end SteklovLean.PhysicalCompactTestPartition

/-- info: 'SteklovLean.PhysicalCompactTestPartition.exists_interior_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCompactTestPartition.exists_interior_localization

/-- info: 'SteklovLean.PhysicalCompactTestPartition.exists_boundary_interior_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalCompactTestPartition.exists_boundary_interior_split
