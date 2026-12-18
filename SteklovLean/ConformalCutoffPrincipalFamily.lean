module

public import SteklovLean.FinitePunctureStandingGeometry
public import SteklovLean.FinitePunctureSupportCap
public import SteklovLean.HigherOrderPuncturePrincipalParts
public import SteklovLean.ConformalGlobalAdmissibleSpace
public import SteklovLean.ConformalSmoothHarmonicSpace
public import SteklovLean.ConformalPunctureCoordinateGerms
public import SteklovLean.ConformalPaperF1
public import SteklovLean.FinitePunctureConformalHarmonicity

@[expose] public section

/-!
# Literal simultaneous cutoff principal parts

The cutoff packets used to compactify the metric also give the cutoffs needed
for the principal parts of harmonic functions.  This file constructs the
resulting literal function on the original surface.  Because the end sources
are disjoint, its reading in a sufficiently small puncture disk is exactly the
prescribed principal part at that end.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Filter InnerProductSpace Manifold Metric Set Topology
open scoped Bundle ContDiff Laplacian Manifold RealInnerProductSpace

namespace SteklovLean.ConformalCutoffPrincipalFamily

open ConformalGlobalAdmissibleSpace
open ConformalPaperF1
open ConformalPunctureCoordinateGerms
open ConformalVariableOrderAsymptoticData
open ConformalVariableOrderPunctureAdmissibility
open FinitePunctureCutoffFamily
open FinitePunctureStandingGeometry
open FinitePunctureSupportCap
open FinitePunctureTopology
open FinitePunctureValueGluing
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open RiemannianCoordinateLaplacian
open HigherOrderPuncturePrincipalParts

variable {M J : Type*} [TopologicalSpace M] [Fintype J]

attribute [local instance] Classical.propDecidable

/-- One cutoff principal part, extended by zero off its end chart. -/
def singleCutoffPrincipal (order : J → ℕ)
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J) (c : Fin (2 * order l + 1) → ℝ) (q : M) : ℝ :=
  if q ∈ (p l).source then
    (data l).χ (p l q) * principalPart (order l) c (p l q)
  else 0

/-- Simultaneous cutoff principal parts at every end, as an actual linear
family of functions on the original surface. -/
def cutoffPrincipal (order : J → ℕ)
    (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    Coefficients J order →ₗ[ℝ] (M → ℝ) where
  toFun c q := ∑ l, singleCutoffPrincipal order p data l (c l) q
  map_add' c d := by
    classical
    funext q
    simp only [Pi.add_apply]
    calc
      ∑ l, singleCutoffPrincipal order p data l (c l + d l) q =
          ∑ l, (singleCutoffPrincipal order p data l (c l) q +
            singleCutoffPrincipal order p data l (d l) q) := by
        apply Finset.sum_congr rfl
        intro l _
        simp only [singleCutoffPrincipal]
        split_ifs
        · rw [principalPart_add]
          simp only [Pi.add_apply]
          ring
        · simp
      _ = _ := Finset.sum_add_distrib
  map_smul' a c := by
    classical
    funext q
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [singleCutoffPrincipal]
    split_ifs
    · rw [principalPart_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      simp only [RingHom.id_apply]
      ring
    · simp

theorem singleCutoffPrincipal_other_end_eq_zero
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    {l k : J} (hlk : k ≠ l) (c : Fin (2 * order k + 1) → ℝ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (R l) \ {0}) :
    singleCutoffPrincipal order p data k c ((p l).symm z) = 0 := by
  have hzTarget : z ∈ (p l).target := by simpa [htarget l] using hz
  have hsource : (p l).symm z ∈ (p l).source := (p l).symm.map_source hzTarget
  have hnot : (p l).symm z ∉ (p k).source := by
    intro hk
    exact Set.disjoint_left.1 (hdisj hlk) hk hsource
  simp [singleCutoffPrincipal, hnot]

/-- In the inner disk where the cutoff is one, the simultaneous global
family reads as precisely the requested principal part. -/
theorem chartReadings_cutoffPrincipal_eq_principalPart
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (r l) \ {0}) :
    chartReadings p (cutoffPrincipal order p data c) l z =
      principalPart (order l) (c l) z := by
  have hrlR : r l < R l := (data l).inner_radius_lt.trans (data l).support_radius_lt
  have hzR : z ∈ ball (0 : ℂ) (R l) \ {0} :=
    ⟨ball_subset_ball hrlR.le hz.1, hz.2⟩
  have hzTarget : z ∈ (p l).target := by simpa [htarget l] using hzR
  have hsource : (p l).symm z ∈ (p l).source := (p l).symm.map_source hzTarget
  rw [chartReadings_apply]
  change (∑ k, singleCutoffPrincipal order p data k (c k) ((p l).symm z)) = _
  rw [Finset.sum_eq_single l]
  · rw [singleCutoffPrincipal]
    simp only [hsource, ↓reduceIte]
    rw [(p l).right_inv hzTarget]
    have hzClosed : z ∈ closedBall (0 : ℂ) (r l) :=
      mem_closedBall'.2 (mem_ball'.1 hz.1).le
    rw [(data l).one_near_inner.self_of_nhdsSet z hzClosed, one_mul]
  · intro k _ hkl
    exact singleCutoffPrincipal_other_end_eq_zero order p htarget hdisj data
      hkl (c k) hzR
  · simp

/-- On the whole puncture chart the literal global family is the local
cutoff times the requested principal part. -/
theorem chartReadings_cutoffPrincipal_eq_mul
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R l) \ {0}) :
    chartReadings p (cutoffPrincipal order p data c) l z =
      (data l).χ z * principalPart (order l) (c l) z := by
  have hzTarget : z ∈ (p l).target := by simpa [htarget l] using hz
  have hsource : (p l).symm z ∈ (p l).source := (p l).symm.map_source hzTarget
  rw [chartReadings_apply]
  change (∑ k, singleCutoffPrincipal order p data k (c k) ((p l).symm z)) = _
  rw [Finset.sum_eq_single l]
  · rw [singleCutoffPrincipal]
    simp only [hsource, ↓reduceIte]
    rw [(p l).right_inv hzTarget]
  · intro k _ hkl
    exact singleCutoffPrincipal_other_end_eq_zero order p htarget hdisj data
      hkl (c k) hz
  · simp

/-- The literal cutoff family already has the prescribed coefficients on
the positive inner radii.  Its remainder there is identically zero. -/
theorem hasCoefficients_cutoffPrincipal
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
    HasCoefficients order r (chartReadings p (cutoffPrincipal order p data c)) c := by
  intro l
  refine ⟨0, ?_⟩
  intro z hz
  rw [chartReadings_cutoffPrincipal_eq_principalPart order p htarget hdisj data c l hz]
  simp

/-- Compactness of an annulus enlarges the exact inner-disk reading to the
full puncture radii used in the article. -/
theorem hasCoefficients_cutoffPrincipal_full_radius
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ}
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisj : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (hr : ∀ l, 0 < r l) (c : Coefficients J order) :
    HasCoefficients order R
      (chartReadings p (cutoffPrincipal order p data c)) c := by
  intro l
  let s : ℝ := r l / 2
  let K : Set ℂ := closedBall (0 : ℂ) (R l) \ ball (0 : ℂ) s
  let f : ℂ → ℝ := fun z ↦
    (data l).χ z * principalPart (order l) (c l) z -
      principalPart (order l) (c l) z
  have hs : 0 < s := half_pos (hr l)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) (R l)).diff isOpen_ball
  have hzero : ∀ z ∈ K, z ≠ 0 := by
    intro z hz hz0
    subst z
    exact hz.2 (by simpa [s, mem_ball] using hs)
  have hf : ContinuousOn f K := by
    apply ContinuousOn.sub
    · apply ContinuousOn.mul (data l).contDiff_χ.continuous.continuousOn
      intro z hz
      exact (harmonicAt_principalPart (order l) (c l) (hzero z hz)).1
        |>.continuousAt.continuousWithinAt
    · intro z hz
      exact (harmonicAt_principalPart (order l) (c l) (hzero z hz)).1
        |>.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 0, ?_⟩
  intro z hz
  by_cases hzr : z ∈ ball (0 : ℂ) (r l)
  · rw [chartReadings_cutoffPrincipal_eq_principalPart order p htarget hdisj
      data c l ⟨hzr, hz.2⟩]
    simp only [sub_self, abs_zero]
    exact le_max_right C 0
  · have hzK : z ∈ K := by
      refine ⟨mem_closedBall'.2 (mem_ball'.1 hz.1).le, ?_⟩
      intro hzs
      exact hzr (ball_subset_ball (by dsimp only [s]; linarith [hr l]) hzs)
    have hb : |f z| ≤ C := by
      simpa [Real.norm_eq_abs] using hC z hzK
    rw [chartReadings_cutoffPrincipal_eq_mul order p htarget hdisj data c l hz]
    have hb' : |(data l).χ z * principalPart (order l) (c l) z -
        principalPart (order l) (c l) z| ≤ C := by
      simpa only [f] using hb
    exact hb'.trans (le_max_left C 0)

/-- The simultaneous cutoff principal part vanishes wherever no end chart
is active; in particular this applies on the physical boundary. -/
theorem cutoffPrincipal_eq_zero_of_not_mem_sources
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) {q : M}
    (hq : ∀ l, q ∉ (p l).source) :
    cutoffPrincipal order p data c q = 0 := by
  change (∑ l, singleCutoffPrincipal order p data l (c l) q) = 0
  apply Finset.sum_eq_zero
  intro l _
  simp [singleCutoffPrincipal, hq l]

/-- Each zero-extended cutoff principal part is globally smooth.  At points of
the end source this is the ordinary chain rule.  Outside the source, the
closed filled support cap supplies a neighborhood on which the extension is
identically zero. -/
theorem contMDiff_singleCutoffPrincipal
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (l : J) (c : Fin (2 * order l + 1) → ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (singleCutoffPrincipal order p data l c) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  have hclosed : IsClosed (range (filledSupportMap p R r ρ data l)) :=
    isClosed_range_filledSupportMap p R r ρ geom.radius_pos data l inferInstance
  intro q
  by_cases hq : q ∈ (p l).source
  · have hpAt : ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) q :=
      (hp l).contMDiffAt ((p l).open_source.mem_nhds hq)
    have hzTarget : p l q ∈ (p l).target := (p l).map_source hq
    have hz0 : p l q ≠ 0 := by
      rw [geom.target_eq l] at hzTarget
      simpa using hzTarget.2
    have hlocal : ContDiffAt ℝ ∞
        (fun z ↦ (data l).χ z * principalPart (order l) c z) (p l q) :=
      (data l).contDiff_χ.contDiffAt.mul
        (contDiffAt_principalPart_top (order l) c hz0)
    have hcomp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        ((fun z ↦ (data l).χ z * principalPart (order l) c z) ∘ p l) q :=
      hlocal.contMDiffAt.comp q hpAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(p l).open_source.mem_nhds hq] with y hy
    simp [singleCutoffPrincipal, hy]
  · have hnotCap : ofOriginal q ∉ range (filledSupportMap p R r ρ data l) := by
      rw [ofOriginal_mem_range_filledSupportMap_iff p R r ρ geom.target_eq data]
      exact fun hactive ↦ hq hactive.1
    have hopen : IsOpen
        ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
          (range (filledSupportMap p R r ρ data l))ᶜ) :=
      hclosed.isOpen_compl.preimage
        (continuous_ofOriginal p R geom.radius_pos)
    have hqopen : q ∈
        ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
          (range (filledSupportMap p R r ρ data l))ᶜ) := hnotCap
    have hconst : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        (fun _ : M ↦ (0 : ℝ)) q := contMDiffAt_const
    apply hconst.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hqopen] with y hy
    have hnotActive : ¬ FinitePunctureGlobalMetric.IsActiveEnd p data y l := by
      intro hactive
      exact hy (ofOriginal_mem_range_filledSupportMap_iff
        p R r ρ geom.target_eq data l y |>.2 hactive)
    by_cases hys : y ∈ (p l).source
    · have hnotSupport : p l y ∉ tsupport (data l).χ :=
        fun hs ↦ hnotActive ⟨hys, hs⟩
      simp [singleCutoffPrincipal, hys,
        image_eq_zero_of_notMem_tsupport hnotSupport]
    · simp [singleCutoffPrincipal, hys]

/-- The simultaneous finite cutoff family is globally smooth, so its physical
Laplacian is a literal smooth-source candidate for the Poisson correction. -/
theorem contMDiff_cutoffPrincipal
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (cutoffPrincipal order p data c) := by
  change ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
    (fun q ↦ ∑ l, singleCutoffPrincipal order p data l (c l) q)
  exact ContMDiff.sum fun l _ ↦
    contMDiff_singleCutoffPrincipal order p geom hp data l (c l)

/-- The literal boundary restriction of every cutoff principal family is
zero, using the compact-core separation of the physical boundary from all
end sources. -/
theorem boundaryRestriction_cutoffPrincipal_eq_zero
    [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
    ConformalSmoothHarmonicSpace.boundaryRestriction (𝓡∂ 2)
      (cutoffPrincipal order p data c) = 0 := by
  funext x
  exact cutoffPrincipal_eq_zero_of_not_mem_sources order p data c fun l hsource ↦
    Set.disjoint_left.1 (geom.endSourcesAvoidBoundary l) x.property hsource

/-- On the inner end region, where the cutoff is identically one, the
physical intrinsic Laplacian of the literal cutoff family vanishes.  Thus
its Poisson load is supported away from every added puncture. -/
theorem intrinsicLaplacian_cutoffPrincipal_eq_zero_of_mem_inner
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) {q : M}
    (hq : q ∈ (p l).source) (hqInner : p l q ∈ ball (0 : ℂ) (r l)) :
    intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
      (cutoffPrincipal order p data c) q = 0 := by
  let g1 := metricAtOne g
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff, fun _ _ _ ↦ rfl⟩
  have hzTarget : p l q ∈ (p l).target := (p l).map_source hq
  have hz0 : p l q ≠ 0 := by
    rw [geom.target_eq l] at hzTarget
    simpa using hzTarget.2
  have hsmooth := contMDiff_cutoffPrincipal order p geom hp data c
  have hpull :
      (cutoffPrincipal order p data c) ∘ (p l).symm =ᶠ[𝓝 (p l q)]
        principalPart (order l) (c l) := by
    have hopen : IsOpen (ball (0 : ℂ) (r l) \ {0}) :=
      IsOpen.sdiff Metric.isOpen_ball isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hqInner, by simpa using hz0⟩] with z hz
    exact chartReadings_cutoffPrincipal_eq_principalPart
      order p geom.target_eq geom.source_disjoint data c l hz
  change CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
      (cutoffPrincipal order p data c) q = 0
  apply principalPart_intrinsic_laplacian_eq_zero (𝓡∂ 2)
    (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_metric (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) (𝓡∂ 2))
    (p l) ((hp l).of_le (by simp)) ((hpInv l).of_le (by simp))
    (fun x ↦ μ l (p l x))
    (fun x hx ↦ (data l).mu_pos (by
      have htarget := (p l).map_source hx
      rw [geom.target_eq l] at htarget
      exact htarget))
    (fun x hx ↦ by
      intro v w
      have hμpos : 0 < μ l (p l x) := (data l).mu_pos (by
        have htarget := (p l).map_source hx
        rw [geom.target_eq l] at htarget
        exact htarget)
      change inner ℝ (mvfderiv (𝓡∂ 2) (p l) x v)
          (mvfderiv (𝓡∂ 2) (p l) x w) =
        (μ l (p l x))⁻¹ * g.inner x v w
      rw [hconformal l x hx v w]
      field_simp [hμpos.ne'])
    Complex.orthonormalBasisOneI (cutoffPrincipal order p data c)
    (hsmooth.contMDiffOn.of_le (by simp)) (order l) (c l) hq hz0 hpull

end SteklovLean.ConformalCutoffPrincipalFamily

section AxiomCheck

open SteklovLean.ConformalCutoffPrincipalFamily

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.chartReadings_cutoffPrincipal_eq_principalPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadings_cutoffPrincipal_eq_principalPart

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.chartReadings_cutoffPrincipal_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chartReadings_cutoffPrincipal_eq_mul

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.hasCoefficients_cutoffPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCoefficients_cutoffPrincipal

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.hasCoefficients_cutoffPrincipal_full_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCoefficients_cutoffPrincipal_full_radius

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.cutoffPrincipal_eq_zero_of_not_mem_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffPrincipal_eq_zero_of_not_mem_sources

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.contMDiff_singleCutoffPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_singleCutoffPrincipal

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.contMDiff_cutoffPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiff_cutoffPrincipal

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.boundaryRestriction_cutoffPrincipal_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryRestriction_cutoffPrincipal_eq_zero

/-- info: 'SteklovLean.ConformalCutoffPrincipalFamily.intrinsicLaplacian_cutoffPrincipal_eq_zero_of_mem_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intrinsicLaplacian_cutoffPrincipal_eq_zero_of_mem_inner

end AxiomCheck
