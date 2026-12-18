module

public import SteklovLean.FixedHessianZeroTraceGreenPatch
public import SteklovLean.RiemannianBoundaryNormalReading

@[expose] public section

/-!
# Local physical conormal of a zero-trace fixed-Hessian packet

The Green first traces are global line `L²` functions.  On every compact
interval contained in the physical boundary parameter domain, the genuine
unit-conormal coefficients are bounded.  Their contraction therefore gives
an `L²` physical conormal reading of the same Green data.  No Robin boundary
equation or prescribed boundary load is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFixedZeroTraceConormal

open FullChartAffineWeakJet FullChartBoundaryParameter
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianChartConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]

/-- The genuine outward unit-conormal contraction of the two first traces
of one local Green witness. -/
def reading (c : M) (z : E) {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H) (t : ℝ) : ℝ :=
  ∑ j, conormalCoeff (I e) (b e) c j (physicalPoint e z c t) * Q.firstTrace j t

/-- The compact Green witness, its zero value trace near the centered
boundary point, and the locally `L²` physical unit-conormal contraction of
the same first traces. -/
def GreenConormalOn (c : M) (z : E)
    (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (z₀ : CoordinatePlane) (s : ℝ) : Prop :=
  ∃ (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane),
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Metric.ball z₀ s ∧ IsOpen O ∧ z₀ ∈ O ∧
    O ⊆ Metric.ball z₀ s ∧ (∀ x ∈ O, χ x = 1) ∧
    ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
      let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
      let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
        (coordinateAxis i) (coordinateAxis j)
      ∃ Q : UpperGreenW22Data (fun x ↦ χ x * v x) q r,
        (∀ i, tsupport (q i) ⊆ tsupport χ) ∧
        (∀ i j, tsupport (r i j) ⊆ tsupport χ) ∧
        (∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → Q.valueTrace t = 0) ∧
        (∀ (K : Set ℝ), IsCompact K → K ⊆ parameterDomain e z c →
          MemLp (reading e c z Q) 2 (volume.restrict K)) ∧
        ∃ ε : ℝ, 0 < ε ∧
          Icc (-ε) ε ⊆ parameterDomain e z c ∧
          (∀ t ∈ Icc (-ε) ε, boundaryPoint t ∈ O) ∧
          MemLp (reading e c z Q) 2 (volume.restrict (Icc (-ε) ε))

/-- The Green and physical-conormal fields for a cutoff and unit region
which have already been selected.  Unlike `GreenConormalOn`, this predicate
does not existentially reselect either geometric object after `v` and `J`
are supplied. -/
def GreenConormalWithFixedCutoff (c : M) (z : E)
    (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane) : Prop :=
  ∃ H : Fin 2 → Fin 2 → CoordinatePlane → ℝ,
    let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
      (coordinateAxis i) (coordinateAxis j)
    ∃ Q : UpperGreenW22Data (fun x ↦ χ x * v x) q r,
      (∀ i, tsupport (q i) ⊆ tsupport χ) ∧
      (∀ i j, tsupport (r i j) ⊆ tsupport χ) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → Q.valueTrace t = 0) ∧
      (∀ (K : Set ℝ), IsCompact K → K ⊆ parameterDomain e z c →
        MemLp (reading e c z Q) 2 (volume.restrict K)) ∧
      ∃ ε : ℝ, 0 < ε ∧
        Icc (-ε) ε ⊆ parameterDomain e z c ∧
        (∀ t ∈ Icc (-ε) ε, boundaryPoint t ∈ O) ∧
        MemLp (reading e c z Q) 2 (volume.restrict (Icc (-ε) ε))

/-- On a compact interval inside the valid physical boundary chart, the
unit-conormal contraction of arbitrary Green first traces belongs to `L²`.
The boundedness is derived from the actual `C¹` Riemannian metric. -/
theorem reading_memLp_on (c : M) (z : E)
    (hz : z ∈ frontier (range (I e)))
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Q : UpperGreenW22Data f J H) {K : Set ℝ}
    (hK : IsCompact K) (hKD : K ⊆ parameterDomain e z c) :
    MemLp (reading e c z Q) 2 (volume.restrict K) := by
  apply memLp_finsetSum
  intro j _
  have hc : ContinuousOn
      (fun t ↦ conormalCoeff (I e) (b e) c j (physicalPoint e z c t)) K := by
    intro t ht
    have hp := contMDiffAt_conormalCoeff (I e) (b e) c (physicalPoint e z c t)
      (physicalPoint_mem_source e z c (hKD ht)) j
    exact (hp.comp t (contMDiffAt_physicalPoint e z c hz (hKD ht))).contDiffAt
      |>.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have hcoeff : MemLp
      (fun t ↦ conormalCoeff (I e) (b e) c j (physicalPoint e z c t)) ∞
      (volume.restrict K) :=
    memLp_top_of_bound (hc.aestronglyMeasurable hK.measurableSet) B
      ((ae_restrict_mem hK.measurableSet).mono fun t ht ↦ hB t ht)
  exact hcoeff.fun_mul ((Q.firstTrace_memLp j).restrict K)

/-- A prescribed cutoff inside the fixed regularity ball produces the full
Green-conormal packet for every later zero-trace fixed-Hessian field. -/
theorem green_conormal_with_fixed_cutoff (c : M) (z : E)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) c).target)
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (hz₀ : z₀ = 0)
    (hH2 : OriginalCenteredFixedHessian.OnBall v J z₀ s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn
      v (fun _ ↦ 0) z₀ s)
    (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball z₀ s)
    (O : Set CoordinatePlane) (hO : IsOpen O) (hz₀O : z₀ ∈ O)
    (hOs : O ⊆ Metric.ball z₀ s) (hone : ∀ x ∈ O, χ x = 1) :
    GreenConormalWithFixedCutoff e c z v J χ O := by
  have hgreen := FixedHessianZeroTraceGreenPatch.green_of_fixed_cutoff
    hH2 htrace χ hχ hχc hχs O hO hOs hone
  obtain ⟨H, Q, hq, hr, hvalue⟩ := hgreen
  have hzeroDomain : (0 : ℝ) ∈ parameterDomain e z c := by
    change linePoint e z 0 ∈ (extChartAt (I e) c).target
    simpa [linePoint] using hzT
  let U := (boundaryPoint ⁻¹' O) ∩ parameterDomain e z c
  have hU : IsOpen U :=
    (hO.preimage HalfSpaceWeakTraceOperator.continuous_boundaryPoint).inter
      (isOpen_parameterDomain e z c hz)
  have hbzero : boundaryPoint (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hzeroU : (0 : ℝ) ∈ U := by
    refine ⟨?_, hzeroDomain⟩
    change boundaryPoint 0 ∈ O
    rw [hbzero, ← hz₀]
    exact hz₀O
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp (hU.mem_nhds hzeroU)
  let ε := d / 2
  have hε : 0 < ε := half_pos hd
  have hI : Icc (-ε) ε ⊆ U := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero]
    have habs : |t| ≤ ε := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
    exact lt_of_le_of_lt habs (half_lt_self hd)
  have hID : Icc (-ε) ε ⊆ parameterDomain e z c := fun _ ht ↦ (hI ht).2
  have hIO : ∀ t ∈ Icc (-ε) ε, boundaryPoint t ∈ O := fun _ ht ↦ (hI ht).1
  refine ⟨H, Q, hq, hr, hvalue, ?_, ε, hε, hID, hIO, ?_⟩
  · intro K hK hKD
    exact reading_memLp_on e c z hz Q hK hKD
  · exact reading_memLp_on e c z hz Q isCompact_Icc hID

/-- Forgetting that the cutoff was prescribed recovers the original
existential interface without changing any analytic witness. -/
theorem GreenConormalWithFixedCutoff.to_greenConormalOn
    (c : M) (z : E)
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball z₀ s)
    (hO : IsOpen O) (hz₀O : z₀ ∈ O)
    (hOs : O ⊆ Metric.ball z₀ s) (hone : ∀ x ∈ O, χ x = 1)
    (h : GreenConormalWithFixedCutoff e c z v J χ O) :
    GreenConormalOn e c z v J z₀ s := by
  rcases h with ⟨H, Q, hq, hr, hvalue, hreading, hinterval⟩
  exact ⟨χ, O, hχ, hχc, hχs, hO, hz₀O, hOs, hone,
    H, Q, hq, hr, hvalue, hreading, hinterval⟩

/-- A fixed-Hessian packet with zero value trace has compact Green data and,
on every compact valid boundary interval, the actual metric unit-conormal
reading of those same data is `L²`. -/
theorem exists_green_conormal (c : M) (z : E)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) c).target)
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (hz₀ : z₀ = 0)
    (hs : 0 < s) (hH2 : OriginalCenteredFixedHessian.OnBall v J z₀ s)
    (htrace : OriginalRobinFixedH2Regularity.FirstTraceOn v (fun _ ↦ 0) z₀ s) :
    GreenConormalOn e c z v J z₀ s := by
  obtain ⟨χ, O, hrest⟩ :=
    FixedHessianZeroTraceGreenPatch.exists_green hs hH2 htrace
  have hχ := hrest.1
  have hχc := hrest.2.1
  have hχs := hrest.2.2.1
  have hO := hrest.2.2.2.1
  have hz₀O := hrest.2.2.2.2.1
  have hOs := hrest.2.2.2.2.2.1
  have hone := hrest.2.2.2.2.2.2.1
  have hgreen := hrest.2.2.2.2.2.2.2
  obtain ⟨H, Q, hq, hr, hvalue⟩ := hgreen
  have hzeroDomain : (0 : ℝ) ∈ parameterDomain e z c := by
    change linePoint e z 0 ∈ (extChartAt (I e) c).target
    simpa [linePoint] using hzT
  let U := (boundaryPoint ⁻¹' O) ∩ parameterDomain e z c
  have hU : IsOpen U :=
    (hO.preimage HalfSpaceWeakTraceOperator.continuous_boundaryPoint).inter
      (isOpen_parameterDomain e z c hz)
  have hbzero : boundaryPoint (0 : ℝ) = 0 := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hzeroU : (0 : ℝ) ∈ U := by
    refine ⟨?_, hzeroDomain⟩
    change boundaryPoint 0 ∈ O
    rw [hbzero, ← hz₀]
    exact hz₀O
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp (hU.mem_nhds hzeroU)
  let ε := d / 2
  have hε : 0 < ε := half_pos hd
  have hI : Icc (-ε) ε ⊆ U := by
    intro t ht
    apply hball
    rw [Real.dist_eq, sub_zero]
    have habs : |t| ≤ ε := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
    exact lt_of_le_of_lt habs (half_lt_self hd)
  have hID : Icc (-ε) ε ⊆ parameterDomain e z c := fun _ ht ↦ (hI ht).2
  have hIO : ∀ t ∈ Icc (-ε) ε, boundaryPoint t ∈ O := fun _ ht ↦ (hI ht).1
  refine ⟨χ, O, hχ, hχc, hχs, hO, hz₀O, hOs, hone, H, Q, hq, hr, hvalue, ?_,
    ε, hε, hID, hIO, ?_⟩
  · intro K hK hKD
    exact reading_memLp_on e c z hz Q hK hKD
  · exact reading_memLp_on e c z hz Q isCompact_Icc hID

end SteklovLean.RiemannianFixedZeroTraceConormal

/-- info: 'SteklovLean.RiemannianFixedZeroTraceConormal.reading_memLp_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceConormal.reading_memLp_on

/-- info: 'SteklovLean.RiemannianFixedZeroTraceConormal.exists_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceConormal.exists_green_conormal

/-- info: 'SteklovLean.RiemannianFixedZeroTraceConormal.GreenConormalWithFixedCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceConormal.GreenConormalWithFixedCutoff

/-- info: 'SteklovLean.RiemannianFixedZeroTraceConormal.green_conormal_with_fixed_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceConormal.green_conormal_with_fixed_cutoff

/-- info: 'SteklovLean.RiemannianFixedZeroTraceConormal.GreenConormalWithFixedCutoff.to_greenConormalOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTraceConormal.GreenConormalWithFixedCutoff.to_greenConormalOn
