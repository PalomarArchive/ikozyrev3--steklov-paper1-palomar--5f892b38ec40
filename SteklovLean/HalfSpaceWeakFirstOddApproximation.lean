module

public import SteklovLean.HalfSpaceWeakFirstOddExtension
public import SteklovLean.OddSmoothApproximation
public import SteklovLean.AllDirections

@[expose] public section

/-!
# Zero-boundary smoothing of first-order half-space data

Zero trace first-order data are extended oddly, smoothed on the whole plane,
and projected back to odd parity.  The result is a genuine
`HalfSpaceWeakFirstApprox.Approx` whose smooth compact sequence vanishes
pointwise on the boundary.  No second weak derivative is used.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstOddApproximation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceWeakFirstApprox HalfSpaceWeakFirstTrace HalfSpaceWeakTraceOperator
open HalfSpaceDirichletOddExtension HalfSpaceWeakFirstOddExtension
open OddSmoothApproximation

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- One smooth compact odd approximation of a compactly supported zero-trace
first-order jet. -/
theorem exists_smooth_compact_odd_firstApprox
    (data : Approx f g) (htrace : trace data = (0 : L2bd))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue f x = 0 ∧ ∀ i, oddExtendFirst g i x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ x, x 0 = 0 → v x = 0) ∧
      eLpNorm (v - oddExtendValue f) 2 volume < ENNReal.ofReal ε ∧
      ∀ i, eLpNorm
        ((fun x ↦ fderiv ℝ v x (coordinateAxis i)) - oddExtendFirst g i)
        2 volume < ENNReal.ofReal ε := by
  let u := oddExtendValue f
  let d := fun i ↦ oddExtendFirst g i
  let uc := K.indicator u
  let dc := fun i ↦ K.indicator (d i)
  have hu0 : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K → u x = 0 :=
    hz.mono fun x hx hnot ↦ (hx hnot).1
  have hd0 (i : Fin 2) :
      ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K → d i x = 0 :=
    hz.mono fun x hx hnot ↦ (hx hnot).2 i
  have hueq : u =ᵐ[volume] uc :=
    ae_eq_indicator_of_zero_ae_outside hu0
  have hdeq (i : Fin 2) : d i =ᵐ[volume] dc i :=
    ae_eq_indicator_of_zero_ae_outside (hd0 i)
  have hu : MemLp u 2 volume := memLp_oddJetExtension 0 data.value_memLp
  have hd (i : Fin 2) : MemLp (d i) 2 volume :=
    memLp_oddJetExtension (normalMultiplicity₁ i) (data.first_memLp i)
  have huc : MemLp uc 2 volume := hu.ae_eq hueq
  have hdc (i : Fin 2) : MemLp (dc i) 2 volume := (hd i).ae_eq (hdeq i)
  have hweak (i : Fin 2) :
      WeakDeriv.HasWeakLineDerivAt volume uc (dc i) (coordinateAxis i) :=
    (odd_global_weak_first data htrace i).congr hueq (hdeq i)
  have hucs : HasCompactSupport uc :=
    HasCompactSupport.intro hK (fun x hx ↦ indicator_of_notMem hx _)
  obtain ⟨w, hwSmooth, hwCompact, -, hwValue, hwFirst⟩ :=
    AllDirections.exists_smooth_approx_supported_of_weakDeriv_forall
      (E := CoordinatePlane) (μ := (volume : Measure CoordinatePlane))
      (ι := Fin 2) isOpen_univ huc hdc hweak hucs (subset_univ _) hε
  have hwValue' : eLpNorm (w - u) 2 volume < ENNReal.ofReal ε := by
    rw [← eLpNorm_congr_ae ((EventuallyEq.refl _ w).sub hueq.symm)]
    exact hwValue
  have hwFirst' (i : Fin 2) : eLpNorm
      ((fun x ↦ fderiv ℝ w x (coordinateAxis i)) - d i) 2 volume <
        ENNReal.ofReal ε := by
    rw [← eLpNorm_congr_ae ((EventuallyEq.refl _
      (fun x ↦ fderiv ℝ w x (coordinateAxis i))).sub (hdeq i).symm)]
    exact hwFirst i
  have hwLp : MemLp w 2 volume :=
    hwSmooth.continuous.memLp_of_hasCompactSupport hwCompact
  have hwdLp (i : Fin 2) : MemLp
      (fun x ↦ fderiv ℝ w x (coordinateAxis i)) 2 volume :=
    (EuclideanClosable.contDiff_fderiv_apply hwSmooth (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hwCompact
          (coordinateAxis i))
  refine ⟨oddPart w, contDiff_oddPart hwSmooth,
    hasCompactSupport_oddPart hwCompact,
    fun x hx ↦ oddPart_eq_zero_of_normal_eq_zero w hx, ?_, ?_⟩
  · exact (eLpNorm_oddPart_sub_le_of_ae_odd one_le_two
      ((hwLp.sub hu).aestronglyMeasurable)
      (oddExtendValue_comp_normalReflection_ae f)).trans_lt hwValue'
  · intro i
    rw [show (fun x ↦ fderiv ℝ (oddPart w) x (coordinateAxis i)) =
        parityPart (reflectionSign i)
          (fun x ↦ fderiv ℝ w x (coordinateAxis i)) by
      funext x
      exact fderiv_oddPart_apply (hwSmooth.of_le (by norm_num)) x i]
    exact (eLpNorm_parityPart_sub_le_of_ae_parity one_le_two
      (enorm_reflectionSign i) (reflectionSign_sq i)
      ((hwdLp i |>.sub (hd i)).aestronglyMeasurable)
      (oddExtendFirst_comp_normalReflection_ae g i)).trans_lt (hwFirst' i)

/-- A compactly supported zero-trace first-order jet has one smooth compact
approximating sequence whose members vanish literally on the boundary. -/
theorem exists_boundary_zero_approx
    (data : Approx f g) (htrace : trace data = (0 : L2bd))
    {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      oddExtendValue f x = 0 ∧ ∀ i, oddExtendFirst g i x = 0) :
    ∃ A : Approx f g, ∀ n t, A.seq n (boundaryPoint t) = 0 := by
  classical
  have hrate (n : ℕ) : 0 < (1 / (n + 1 : ℝ)) := by positivity
  choose v hvSmooth hvCompact hvBoundary hvValue hvFirst using
    fun n ↦ exists_smooth_compact_odd_firstApprox data htrace hK hz (hrate n)
  have hconv {s : ℕ → CoordinatePlane → ℝ} {q qe : CoordinatePlane → ℝ}
      (heq : ∀ x ∈ upperHalfPlane, qe x = q x)
      (ha : ∀ n, eLpNorm (s n - qe) 2 volume <
        ENNReal.ofReal (1 / (n + 1 : ℝ))) :
      Tendsto (fun n ↦ (eLpNorm (s n - q) 2
        (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    · intro n
      have he : eLpNorm (s n - q) 2 (volume.restrict upperHalfPlane) =
          eLpNorm (s n - qe) 2 (volume.restrict upperHalfPlane) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        simp only [Pi.sub_apply, heq x hx]
      have hle : eLpNorm (s n - q) 2 (volume.restrict upperHalfPlane) ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
        rw [he]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (ha n).le
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      simpa only [ENNReal.toReal_ofReal (hrate n).le] using hr
    · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let A : Approx f g :=
    { seq := v
      seq_contDiff := hvSmooth
      seq_hasCompactSupport := hvCompact
      value_memLp := data.value_memLp
      first_memLp := data.first_memLp
      tendsto_value := hconv
        (fun x hx ↦ oddJetExtension_of_mem_upper 0 f hx) hvValue
      tendsto_first := fun i ↦ hconv
        (fun x hx ↦ oddJetExtension_of_mem_upper
          (normalMultiplicity₁ i) (g i) hx) (fun n ↦ hvFirst n i) }
  refine ⟨A, ?_⟩
  intro n t
  exact hvBoundary n (boundaryPoint t) (by simp [boundaryPoint])

end SteklovLean.HalfSpaceWeakFirstOddApproximation

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceWeakFirstOddApproximation.exists_smooth_compact_odd_firstApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstOddApproximation.exists_smooth_compact_odd_firstApprox

/-- info: 'SteklovLean.HalfSpaceWeakFirstOddApproximation.exists_boundary_zero_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstOddApproximation.exists_boundary_zero_approx

end AxiomCheck
