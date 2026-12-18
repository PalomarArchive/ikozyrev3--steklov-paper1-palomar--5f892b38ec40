module

public import SteklovLean.FullChartPlanePullbackJet
public import SteklovLean.WeakDerivativeLimits
public import SteklovLean.HalfSpaceWithinTraceLimit

@[expose] public section

/-!
# Genuine weak derivatives of the physical chart pullback

The seven proven interior limits satisfy the original distributional
identities. Weak uniqueness then identifies their derivative slots from
an equality of scalar readings on an open subset of the physical interior.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPlanePullbackWeak

open FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds FullChartPlaneTransitionL2
open FullChartPlanePullbackJet HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWithinGreen HalfSpaceWithinApprox HalfSpaceInwardMollifier WeakDeriv WeakDerivativeLimits

private theorem local_memLp {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) {K : Set CoordinatePlane}
    (hK : K ⊆ openUpperHalfPlane) : MemLp f 2 (volume.restrict K) :=
  hf.mono_measure (Measure.restrict_mono (hK.trans open_upper_subset) (le_refl volume))

private theorem local_convergence {s : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    TendstoLocallyL2 volume openUpperHalfPlane s f := by
  intro K _ hKU
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ h
  intro n
  apply ENNReal.toReal_mono ((hs n).sub hf).eLpNorm_ne_top
  exact eLpNorm_mono_measure _
    (Measure.restrict_mono (hKU.trans open_upper_subset) (le_refl volume))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

include hz hw in
/-- The literal compactly localized scalar pullback is an L² function on
the whole upper half-plane, with no lower-half-plane integrability premise. -/
theorem localizedPullback_memLp {χ f : CoordinatePlane → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) :
    MemLp (localizedPullback e z w c d χ f) 2 (volume.restrict upperHalfPlane) := by
  let K : Set CoordinatePlane := tsupport χ ∩ upperHalfPlane
  have hK : IsCompact K := hχc.inter_right isClosed_upper
  have hc : MemLp χ ⊤ (volume.restrict K) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
    exact memLp_top_of_bound (hχ.continuousOn.aestronglyMeasurable hK.measurableSet) B
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hB x hx)
  have hm : MemLp (localizedPullback e z w c d χ f) 2 (volume.restrict K) :=
    hc.fun_mul (r := 2) (memLp_pullback e z w c d hz hw hK hχU hf)
  have hi : MemLp (K.indicator (localizedPullback e z w c d χ f)) 2
      (volume.restrict upperHalfPlane) := by
    apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
    rwa [Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr (show K ⊆ upperHalfPlane from inter_subset_right)]
  apply hi.ae_eq
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  by_cases hxs : x ∈ K
  · exact indicator_of_mem hxs _
  · have hzero := image_eq_zero_of_notMem_tsupport (fun ht ↦ hxs ⟨ht, hx⟩)
    simp only [indicator_of_notMem hxs, localizedPullback, hzero, zero_mul]

include hz hw in
/-- The actual transformed expressions satisfy both weak distributional
identities, as consequences of the already proved seven-component convergence. -/
theorem pullback_weakSecond {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 volume (localizedPullback e z w c d χ f)
      (firstPullback e z w c d χ f g i) (secondPullback e z w c d χ f g h i j)
      (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane := by
  let P := fun n ↦ localizedPullback e z w c d χ (A.seq n)
  have hP : ∀ n, ContDiffOn ℝ 2 (P n) upperHalfPlane := fun n ↦
    contDiffOn_localizedPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU
  have hPc := fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)
  have h0 := fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
    (hP n).continuousOn (hPc n) 2
  have h1 := fun n k ↦ memLp_withinPartial ((hP n).of_le (by norm_num)) (hPc n) k 2
  have h2 := fun n k l ↦ memLp_withinPartial (contDiffOn_withinPartial (hP n) k)
    (hasCompactSupport_withinPartial (hPc n) k) l 2
  have hf := localizedPullback_memLp e z w c d hz hw hχ.continuous hχc hχU A.value_memLp
  have hg := firstPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp i
  have hh := secondPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp A.second_memLp i j
  apply weakSecond_of_tendstoLocallyL2 volume
    (fun n ↦ ⟨weak_second (hP n) i j, fun K _ hKU ↦
      ⟨local_memLp (h0 n) hKU, local_memLp (h1 n i) hKU, local_memLp (h2 n i j) hKU⟩⟩)
    (fun K _ hKU ↦ ⟨local_memLp hf hKU, local_memLp hg hKU, local_memLp hh hKU⟩)
  · apply local_convergence h0 hf
    exact localizedPullback_tendsto e z w c d hz hw hχ.continuous hχc hχU
      (fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
        (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2)
      A.value_memLp A.tendsto_value
  · exact local_convergence (fun n ↦ h1 n i) hg
      (interiorApprox_first_tendsto e z w c d hz hw hχ hχc hχU A i)
  · exact local_convergence (fun n ↦ h2 n i j) hh
      (interiorApprox_second_tendsto e z w c d hz hw hχ hχc hχU A i j)

include hz hw in
/-- An equality of scalar readings determines both transformed weak
slots locally. Derivative compatibility is proved by weak uniqueness. -/
theorem pullback_jet_unique_of_value {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) {U : Set CoordinatePlane} (hU : IsOpen U)
    (hUup : U ⊆ openUpperHalfPlane) {f' g' h' : CoordinatePlane → ℝ}
    (i j : Fin 2)
    (H' : HasWeakSecondLineDerivAtOnLocallyL2 volume f' g' h'
      (coordinateAxis i) (coordinateAxis j) U)
    (he : ∀ᵐ x ∂volume, x ∈ U → localizedPullback e z w c d χ f x = f' x) :
    (∀ᵐ x ∂volume, x ∈ U → firstPullback e z w c d χ f g i x = g' x) ∧
      (∀ᵐ x ∂volume, x ∈ U → secondPullback e z w c d χ f g h i j x = h' x) := by
  have H := (pullback_weakSecond e z w c d hz hw hχ hχc hχU A i j).restrict hUup
  have Hnew : HasWeakSecondLineDerivAtOnLocallyL2 volume f'
      (firstPullback e z w c d χ f g i) (secondPullback e z w c d χ f g h i j)
      (coordinateAxis i) (coordinateAxis j) U := by
    refine ⟨⟨H.1.1.congr_ae_on he (.of_forall fun _ _ ↦ rfl), H.1.2⟩, ?_⟩
    intro K hK hKU
    exact ⟨(H'.2 K hK hKU).1, (H.2 K hK hKU).2⟩
  exact Hnew.unique_on hU H'


private def zeroUpper (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ := upperHalfPlane.indicator f

private theorem zeroUpper_memLp {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) : MemLp (zeroUpper f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).mpr hf

private theorem norm_sub_zeroUpper (s f : CoordinatePlane → ℝ) :
    eLpNorm (fun x ↦ s x - zeroUpper f x) 2 (volume.restrict upperHalfPlane) =
      eLpNorm (fun x ↦ s x - f x) 2 (volume.restrict upperHalfPlane) := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [show zeroUpper f x = f x from indicator_of_mem hx f]

include hz hw in
/-- A genuine globally smooth compact approximation of the transformed
weak jet is constructed from its proved weak identities. No transformed
approximation or boundary trace is supplied. -/
def pullbackInteriorApprox {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) :
    InteriorApprox (localizedPullback e z w c d χ f) (firstPullback e z w c d χ f g)
      (secondPullback e z w c d χ f g h) := by
  let P := localizedPullback e z w c d χ f
  let G := firstPullback e z w c d χ f g
  let H := secondPullback e z w c d χ f g h
  have h0 := localizedPullback_memLp e z w c d hz hw hχ.continuous hχc hχU A.value_memLp
  have h1 := firstPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp
  have h2 := secondPullback_memLp e z w c d hz hw hχ hχc hχU A.value_memLp A.first_memLp A.second_memLp
  have hPc := hasCompactSupport_localizedPullback e z w c d hχc f
  have hPz : HasCompactSupport (zeroUpper P) := by
    refine HasCompactSupport.intro hPc ?_
    intro x hx
    by_cases hxu : x ∈ upperHalfPlane
    · rw [show zeroUpper P x = P x from indicator_of_mem hxu P]
      exact image_eq_zero_of_notMem_tsupport hx
    · exact indicator_of_notMem hxu P
  have HW : ∀ i j, HasWeakSecondLineDerivAtOn volume (zeroUpper P) (zeroUpper (G i))
      (zeroUpper (H i j)) (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane := by
    intro i j
    have Hweak := (pullback_weakSecond e z w c d hz hw hχ hχc hχU A i j).1
    refine ⟨Hweak.1.congr_on ?_ ?_, Hweak.2.congr_on ?_ ?_⟩ <;>
      exact fun x hx ↦ (indicator_of_mem (open_upper_subset hx) _).symm
  let B := HalfSpaceInwardMollifier.interiorApprox (zeroUpper_memLp h0) hPz
    (fun i ↦ zeroUpper_memLp (h1 i)) (fun i j ↦ zeroUpper_memLp (h2 i j)) HW
  exact {
    seq := B.seq
    seq_contDiff := B.seq_contDiff
    seq_hasCompactSupport := B.seq_hasCompactSupport
    value_memLp := h0
    first_memLp := h1
    second_memLp := h2
    tendsto_value := B.tendsto_value.congr fun n ↦ congrArg ENNReal.toReal (norm_sub_zeroUpper _ _)
    tendsto_first := fun i ↦ (B.tendsto_first i).congr fun n ↦ congrArg ENNReal.toReal (norm_sub_zeroUpper _ _)
    tendsto_second := fun i j ↦ (B.tendsto_second i j).congr fun n ↦
      congrArg ENNReal.toReal (norm_sub_zeroUpper _ _) }

include hz hw in
/-- Literal values of the original pulled-back smooth sequence converge
to the actual weak value trace of the constructed transformed jet. -/
theorem pullback_valueTrace_limit {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ localizedPullback e z w c d χ (A.seq n) (boundaryPoint t) -
      HalfSpaceBoundaryLimits.valueTrace (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A) t)
        2 volume).toReal) atTop (𝓝 0) := by
  apply HalfSpaceWithinTraceLimit.literal_value_tendsto
    (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A)
    (fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU)
    (fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n))
  · exact localizedPullback_tendsto e z w c d hz hw hχ.continuous hχc hχU
      (fun n ↦ memLp_restrict_of_continuousOn (μ := volume) isClosed_upper
        (A.seq_contDiff n).continuous.continuousOn (A.seq_hasCompactSupport n) 2)
      A.value_memLp A.tendsto_value
  · exact interiorApprox_first_tendsto e z w c d hz hw hχ hχc hχU A 0

include hz hw in
/-- The first literal boundary readings of that same sequence converge
to the constructed transformed jet's actual first weak traces. -/
theorem pullback_firstTrace_limit {χ f : CoordinatePlane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {g : Fin 2 → CoordinatePlane → ℝ} {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : InteriorApprox f g h) (i : Fin 2) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦
      HalfSpaceWithinGreen.withinPartial (localizedPullback e z w c d χ (A.seq n)) i (boundaryPoint t) -
        HalfSpaceBoundaryLimits.firstTrace (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A) i t)
          2 volume).toReal) atTop (𝓝 0) := by
  exact HalfSpaceWithinTraceLimit.literal_first_tendsto
    (pullbackInteriorApprox e z w c d hz hw hχ hχc hχU A)
    (fun n ↦ contDiffOn_localizedPullback e z w c d hz hχ ((A.seq_contDiff n).of_le (by norm_num)) hχU)
    (fun n ↦ hasCompactSupport_localizedPullback e z w c d hχc (A.seq n)) i
    (interiorApprox_first_tendsto e z w c d hz hw hχ hχc hχU A i)
    (interiorApprox_second_tendsto e z w c d hz hw hχ hχc hχU A i 0)

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.localizedPullback_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedPullback_memLp

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.pullback_weakSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_weakSecond

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.pullback_jet_unique_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_jet_unique_of_value

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.pullbackInteriorApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullbackInteriorApprox

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.pullback_valueTrace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_valueTrace_limit

/-- info: 'SteklovLean.FullChartPlanePullbackWeak.pullback_firstTrace_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_firstTrace_limit

end SteklovLean.FullChartPlanePullbackWeak
