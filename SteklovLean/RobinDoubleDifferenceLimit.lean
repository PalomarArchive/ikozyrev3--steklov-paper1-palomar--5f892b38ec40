module

public import SteklovLean.BoundaryLineDifferenceConvergence
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.RobinDoubleDifferenceLimit
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- Robin double-difference equations pass from a common C2 approximation
to the weak first jet and its actual L2 boundary trace at every fixed step.
Both boundary terms survive. No second weak derivative or H1 regularity of
the boundary trace is required by this limit passage. -/
theorem equation (A : Fin 2 → CoordinatePlane → ℝ) (m r : ℝ → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hm : MemLp m 2 volume) (hr : MemLp r 2 volume)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {u : ℝ → ℝ}
    (hfreg : ∀ n, ContDiffOn ℝ 2 (f n) upperHalfPlane) (hfc : ∀ n, HasCompactSupport (f n))
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (hu : MemLp u 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (f n) i x - J i x) 2 ν).toReal)
      atTop (𝓝 0))
    (htb : Tendsto (fun n ↦ (eLpNorm (fun t ↦ f n (boundaryPoint t) - u t) 2 volume).toReal)
      atTop (𝓝 0)) (a : ℝ)
    (H : ∀ n, let φ := difference (fun x ↦ (η x)^2 * difference (f n) a x) (-a)
      (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * withinPartial φ i x) +
        (∫ t, m t * φ (boundaryPoint t)) = ∫ t, r t * φ (boundaryPoint t)) :
    let c := fun x ↦ (η x)^2
    let W := fun i ↦ difference (fun x ↦ c x * difference (J i) a x +
      fderiv ℝ c x (coordinateAxis i) * difference g a x) (-a)
    let q := BoundaryLineDifference.difference (fun t ↦ (η (boundaryPoint t))^2 *
      BoundaryLineDifference.difference u a t) (-a)
    Integrable (fun x ↦ ∑ i : Fin 2, A i x * W i x) ν ∧
    Integrable (fun t ↦ m t * q t) volume ∧
    Integrable (fun t ↦ r t * q t) volume ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * W i x) +
      (∫ t, m t * q t) = ∫ t, r t * q t := by
  intro c W q
  let φ := fun n ↦ difference (fun x ↦ (η x)^2 * difference (f n) a x) (-a)
  let qn := fun n ↦ BoundaryLineDifference.difference (fun t ↦ (η (boundaryPoint t))^2 *
    BoundaryLineDifference.difference (fun s ↦ f n (boundaryPoint s)) a t) (-a)
  have hc : ContDiff ℝ 1 c := (hη.pow 2).of_le (by norm_num)
  have hcc : HasCompactSupport c := by
    have h : HasCompactSupport (fun x ↦ η x * η x) := hηc.mul_left (f := η)
    simpa only [c, pow_two] using h
  have hct : MemLp c ⊤ ν := hc.continuous.memLp_top_of_hasCompactSupport hcc ν
  have hcb : MemLp (fun t ↦ (η (boundaryPoint t))^2) ⊤ volume :=
    memLp_boundary hc.continuous.continuousOn hcc ⊤
  have hd (i : Fin 2) (n : ℕ) := memLp_withinPartial ((hfreg n).of_le (by norm_num)) (hfc n) i 2
  have hdc (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ c x (coordinateAxis i)) ⊤ ν :=
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hcc.fderiv_apply ℝ (coordinateAxis i)) ν
  have hW (i : Fin 2) : MemLp (W i) 2 ν :=
    memLp ((hct.fun_mul (memLp (hJ i) a)).add ((hdc i).fun_mul (memLp hg a))) (-a)
  have hfirst (i : Fin 2) := HalfSpaceDoubleDifferenceConvergence.first c hc hcc hfreg i
    hf hg (hd i) (hJ i) ht (htd i) a
  have hfn (n : ℕ) := memLp_boundary (hfreg n).continuousOn (hfc n) 2
  obtain ⟨hq, hqn, hqt⟩ := BoundaryLineDifferenceConvergence.cutoff hcb hfn hu htb a
  have hreading (n : ℕ) (t : ℝ) : φ n (boundaryPoint t) = qn n t := by
    simp only [φ, qn, BoundaryLineDifference.boundary_reading]
  have hn (i : Fin 2) (n : ℕ) : Integrable (fun x ↦ A i x * withinPartial (φ n) i x) ν :=
    (hA i).integrable_mul ((hfirst i).1 n)
  have hi (i : Fin 2) : Integrable (fun x ↦ A i x * W i x) ν := (hA i).integrable_mul (hW i)
  have hp (i : Fin 2) : Tendsto (fun n ↦ ∫ x, A i x * withinPartial (φ n) i x ∂ν) atTop
      (𝓝 (∫ x, A i x * W i x ∂ν)) := by
    simpa only [mul_comm] using HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      (hA i) (hfirst i).1 (hW i) (hfirst i).2
  have hmass : Tendsto (fun n ↦ ∫ t, m t * qn n t) atTop (𝓝 (∫ t, m t * q t)) := by
    have h : Tendsto (fun n ↦ ∫ t, qn n t * m t) atTop (𝓝 (∫ t, q t * m t)) :=
      HalfSpaceGreenDensityTransfer.integral_mul_tendsto hm hqn hq hqt
    simpa only [mul_comm] using h
  have hload : Tendsto (fun n ↦ ∫ t, r t * qn n t) atTop (𝓝 (∫ t, r t * q t)) := by
    have h : Tendsto (fun n ↦ ∫ t, qn n t * r t) atTop (𝓝 (∫ t, q t * r t)) :=
      HalfSpaceGreenDensityTransfer.integral_mul_tendsto hr hqn hq hqt
    simpa only [mul_comm] using h
  have he (n : ℕ) : ((∫ x, A 0 x * withinPartial (φ n) 0 x ∂ν) +
      ∫ x, A 1 x * withinPartial (φ n) 1 x ∂ν) + (∫ t, m t * qn n t) =
        ∫ t, r t * qn n t := by
    have h := H n
    change (∫ x, ∑ i : Fin 2, A i x * withinPartial (φ n) i x ∂ν) +
      (∫ t, m t * φ n (boundaryPoint t)) = ∫ t, r t * φ n (boundaryPoint t) at h
    simp only [Fin.sum_univ_two, hreading] at h
    rw [integral_add (hn 0 n) (hn 1 n)] at h
    exact h
  have hlim := tendsto_nhds_unique (((hp 0).add (hp 1)).add hmass)
    (hload.congr (fun n ↦ (he n).symm))
  have hb : Integrable (fun x ↦ A 0 x * W 0 x + A 1 x * W 1 x) ν := (hi 0).add (hi 1)
  refine ⟨by simpa only [Fin.sum_univ_two] using hb,
    hm.integrable_mul hq, hr.integrable_mul hq, ?_⟩
  simp only [Fin.sum_univ_two]
  rw [integral_add (hi 0) (hi 1)]
  exact hlim

end SteklovLean.RobinDoubleDifferenceLimit

/-- info: 'SteklovLean.RobinDoubleDifferenceLimit.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinDoubleDifferenceLimit.equation
