module

public import SteklovLean.HalfSpaceLocalFluxConormal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceLocalFluxDivergence
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
local notation "ν" => volume.restrict upperHalfPlane

/-- The full divergence of the metric flux, with ordered Hessian slots
and the actual within derivative of every coefficient. -/
def divergence (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) : ℝ :=
  ∑ i, ∑ j, (A i j x * H j i x + withinPartial (A i j) i x * J j x)

/-- The local flux divergence depends only on the coefficient germs at the
evaluation point. -/
theorem divergence_eq_of_eventuallyEq
    (A B : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane)
    (hAB : ∀ i j, A i j =ᶠ[𝓝 x] B i j) :
    divergence A J H x = divergence B J H x := by
  have hv (i j : Fin 2) : A i j x = B i j x := (hAB i j).eq_of_nhds
  have hd (i j k : Fin 2) :
      withinPartial (A i j) k x = withinPartial (B i j) k x := by
    unfold withinPartial
    rw [(hAB i j).fderivWithin_eq_of_nhds]
  simp only [divergence, hv, hd]

/-- Interior harmonicity of the same Green fields forces the full flux
divergence to vanish locally, also in the closed-half-plane measure. No
boundary condition or vanishing-source premise is needed. -/
theorem of_interior_equation {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ openUpperHalfPlane →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) = 0) :
    ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = 0 := by
  have hDij (i j : Fin 2) : MemLp
      (fun x ↦ A i j x * H j i x + withinPartial (A i j) i x * J j x) 2 ν :=
    ((memLp_restrict_of_continuousOn isClosed_upper (hA i j).continuousOn (hAc i j) ⊤).fun_mul
      (G.second_memLp j i)).add
      ((memLp_withinPartial (hA i j) (hAc i j) i ⊤).fun_mul (G.first_memLp j))
  have hDL : MemLp (divergence A J H) 2 ν := by
    refine MemLp.ae_eq (Eventually.of_forall (fun x ↦ ?_))
      (((hDij 0 0).add (hDij 0 1)).add ((hDij 1 0).add (hDij 1 1)))
    simp only [divergence, Fin.sum_univ_two, Pi.add_apply]
  have hdiv : ∀ᵐ x ∂ν, x ∈ U ∩ openUpperHalfPlane → divergence A J H x = 0 := by
    apply (hU.inter HalfSpaceWithinApprox.isOpen_upper).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hDL.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    have hz (t : ℝ) : φ (boundaryPoint t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      have hh := (hs ht).2
      change 0 < (boundaryPoint t) 0 at hh
      simp [boundaryPoint] at hh
    have hg := HalfSpaceC1FluxGreen.flux_green G hA (hφ.of_le (by norm_num)).contDiffOn hc
    have hp := he φ hφ hc hs
    simp only [hz, mul_zero, Finset.sum_const_zero, integral_zero, neg_zero, zero_sub] at hg
    have hd : (∫ x, divergence A J H x * φ x ∂ν) = 0 := by
      simp only [divergence, Finset.sum_mul]
      linarith only [hp, hg]
    simpa only [smul_eq_mul, mul_comm] using hd
  have hup : ∀ᵐ x ∂ν, x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [hdiv, hup] with x hx hxu hxU
  exact hx ⟨hxU, hxu⟩

/-- A local weak Poisson equation identifies the full divergence of the
same Green fields with the negative of its bulk source.  The conclusion is
valid in closed-half-plane measure, including the boundary null set. -/
theorem of_interior_poisson_equation {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ openUpperHalfPlane →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        ∫ x, R x * φ x ∂ν) :
    ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x := by
  have hDij (i j : Fin 2) : MemLp
      (fun x ↦ A i j x * H j i x + withinPartial (A i j) i x * J j x) 2 ν :=
    ((memLp_restrict_of_continuousOn isClosed_upper (hA i j).continuousOn (hAc i j) ⊤).fun_mul
      (G.second_memLp j i)).add
      ((memLp_withinPartial (hA i j) (hAc i j) i ⊤).fun_mul (G.first_memLp j))
  have hDL : MemLp (divergence A J H) 2 ν := by
    refine MemLp.ae_eq (Eventually.of_forall (fun x ↦ ?_))
      (((hDij 0 0).add (hDij 0 1)).add ((hDij 1 0).add (hDij 1 1)))
    simp only [divergence, Fin.sum_univ_two, Pi.add_apply]
  have hsum : MemLp (fun x ↦ divergence A J H x + R x) 2 ν := hDL.add hR
  have hdiv : ∀ᵐ x ∂ν, x ∈ U ∩ openUpperHalfPlane →
      divergence A J H x + R x = 0 := by
    apply (hU.inter HalfSpaceWithinApprox.isOpen_upper).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hsum.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    have hz (t : ℝ) : φ (boundaryPoint t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      have hh := (hs ht).2
      change 0 < (boundaryPoint t) 0 at hh
      simp [boundaryPoint] at hh
    have hg := HalfSpaceC1FluxGreen.flux_green G hA
      (hφ.of_le (by norm_num)).contDiffOn hc
    have hp := he φ hφ hc hs
    simp only [hz, mul_zero, Finset.sum_const_zero, integral_zero, neg_zero, zero_sub] at hg
    have hDi : Integrable (fun x ↦ divergence A J H x * φ x) ν :=
      hDL.integrable_mul (memLp_restrict_of_continuousOn isClosed_upper
        hφ.continuous.continuousOn hc 2)
    have hRi : Integrable (fun x ↦ R x * φ x) ν :=
      hR.integrable_mul (memLp_restrict_of_continuousOn isClosed_upper
        hφ.continuous.continuousOn hc 2)
    have hDexpand : (∫ x, divergence A J H x * φ x ∂ν) =
        ∫ x, ∑ i, ∑ j,
          (A i j x * H j i x + withinPartial (A i j) i x * J j x) * φ x ∂ν := by
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp only [divergence, Finset.sum_mul]
    have hzero : (∫ x, (divergence A J H x + R x) * φ x ∂ν) = 0 := by
      rw [show (fun x ↦ (divergence A J H x + R x) * φ x) =
          (fun x ↦ divergence A J H x * φ x + R x * φ x) by
            funext x; ring,
        integral_add hDi hRi]
      rw [hDexpand]
      linarith only [hp, hg]
    simpa only [smul_eq_mul, mul_comm] using hzero
  have hup : ∀ᵐ x ∂ν, x ∈ openUpperHalfPlane := by
    rw [← restrict_openUpperHalfPlane_eq_upperHalfPlane]
    exact ae_restrict_mem measurableSet_openUpperHalfPlane
  filter_upwards [hdiv, hup] with x hx hxu hxU
  have h := hx ⟨hxU, hxu⟩
  linarith only [h]

/-- Once the local flux divergence is known in `L²`, Green's formula extends
to every compact `C¹` test whose upper-half-plane support stays in the
equation domain.  The test may have arbitrary support below the boundary,
which is invisible to all three half-plane integrals. -/
theorem green_of_divergence_upperSupport {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (R : CoordinatePlane → ℝ) {U : Set CoordinatePlane}
    (hdiv : ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ∩ upperHalfPlane ⊆ U) :
    (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
      (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
        φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν := by
  have hgreen := HalfSpaceC1FluxGreen.flux_green G hA hφ hφc
  let D : CoordinatePlane → ℝ := fun x ↦ divergence A J H x
  have hDexpand : (fun x ↦ D x * φ x) = fun x ↦
      ∑ i, ∑ j, (A i j x * H j i x + withinPartial (A i j) i x * J j x) * φ x := by
    funext x
    simp only [D, divergence, Finset.sum_mul]
  have hbulk : (∫ x, D x * φ x ∂ν) = -∫ x, R x * φ x ∂ν := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hdiv, ae_restrict_mem measurableSet_upperHalfPlane]
      with x hx hxupper
    by_cases hxU : x ∈ U
    · dsimp only [D]
      rw [hx hxU]
      ring
    · have hz : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht ↦ hxU (hφU ⟨ht, hxupper⟩))
      simp only [hz, mul_zero, neg_zero]
  have hboundary :
      (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
        φ (boundaryPoint t)) =
      -(∫ t, ∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t *
        φ (boundaryPoint t)) := by
    calc
      _ = ∫ t, -(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t *
          φ (boundaryPoint t)) := by
        apply integral_congr_ae
        exact .of_forall fun t ↦ by
          simp only [← Finset.sum_mul, neg_mul]
      _ = _ := integral_neg _
  rw [← hDexpand] at hgreen
  rw [hbulk] at hgreen
  rw [hboundary]
  linarith only [hgreen]

/-- Compatibility wrapper for tests whose entire support lies in the
equation domain. -/
theorem green_of_divergence {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (R : CoordinatePlane → ℝ) {U : Set CoordinatePlane}
    (hdiv : ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
      (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
        φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν := by
  exact green_of_divergence_upperSupport G A hA R hdiv hφ hφc
    (fun _ hx ↦ hφU hx.1)

/-- The sourced divergence identity and the corresponding local Green
formula for tests which may meet the boundary.  The boundary integrand is
the outward signed normal-row reading of the very same Green first traces. -/
theorem green_of_interior_poisson_equation {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ openUpperHalfPlane →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        ∫ x, R x * φ x ∂ν) :
    (∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x) ∧
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
          φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν := by
  have hdiv := of_interior_poisson_equation G A hA hAc R hR hU he
  refine ⟨hdiv, ?_⟩
  intro φ hφ hφc hφU
  exact green_of_divergence G A hA R hdiv
    (hφ.of_le (by norm_num)).contDiffOn hφc hφU

/-- An interior Poisson equation supplies the zero-Dirichlet weak equation
for compact smooth tests which may meet the boundary.  Only the portion of
the test support in the closed upper half-plane must lie in the equation
domain. -/
theorem zeroBoundary_of_interior_poisson_equation {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ openUpperHalfPlane →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        ∫ x, R x * φ x ∂ν) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J j x *
        fderiv ℝ φ x (coordinateAxis i) ∂ν) =
        ∫ x, R x * φ x ∂ν := by
  have hdiv := of_interior_poisson_equation G A hA hAc R hR hU he
  intro φ hφ hφc hzero hφU
  have hg := green_of_divergence_upperSupport G A hA R hdiv
    (hφ.of_le (by norm_num)).contDiffOn hφc hφU
  have hboundary :
      (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
        φ (boundaryPoint t)) = 0 := by
    apply integral_eq_zero_of_ae
    exact .of_forall fun t ↦ by simp [hzero t]
  rw [hboundary, zero_add] at hg
  calc
    _ = ∫ x, ∑ i, ∑ j, A i j x * J j x *
          withinPartial φ i x ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
      apply Finset.sum_congr rfl
      intro i _
      rw [withinPartial,
        (hφ.differentiable (by simp) x).fderivWithin
          (uniqueDiffOn_upper x hx)]
    _ = _ := hg

/-- A whole-plane presentation of the interior equation can be fed directly
to the zero-boundary half-plane interface.  Compact interior tests and their
first derivatives vanish off the open upper half-plane, so restricting both
integrals loses no information. -/
theorem zeroBoundary_of_fullPlane_interior_poisson_equation
    {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U ∩ openUpperHalfPlane →
      (∫ x, ∑ i, ∑ j, A i j x * J j x *
        fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x * φ x) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J j x *
        fderiv ℝ φ x (coordinateAxis i) ∂ν) =
        ∫ x, R x * φ x ∂ν := by
  apply zeroBoundary_of_interior_poisson_equation G A hA hAc R hR hU
  intro φ hφ hφc hφU
  have heq := he φ hφ hφc hφU
  have henergyZero (x : CoordinatePlane) (hx : x ∉ upperHalfPlane) :
      (∑ i, ∑ j, A i j x * J j x *
        fderiv ℝ φ x (coordinateAxis i)) = 0 := by
    have hxt : x ∉ tsupport φ := fun ht ↦ hx
      (le_of_lt (show 0 < x 0 from (hφU ht).2))
    rw [fderiv_of_notMem_tsupport ℝ hxt]
    simp
  have hsourceZero (x : CoordinatePlane) (hx : x ∉ upperHalfPlane) :
      R x * φ x = 0 := by
    have hxt : x ∉ tsupport φ := fun ht ↦ hx
      (le_of_lt (show 0 < x 0 from (hφU ht).2))
    rw [image_eq_zero_of_notMem_tsupport hxt, mul_zero]
  calc
    _ = ∫ x, ∑ i, ∑ j, A i j x * J j x *
          fderiv ℝ φ x (coordinateAxis i) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
      apply Finset.sum_congr rfl
      intro i _
      rw [withinPartial,
        (hφ.differentiable (by simp) x).fderivWithin (uniqueDiffOn_upper x hx)]
    _ = ∫ x, ∑ i, ∑ j, A i j x * J j x *
          fderiv ℝ φ x (coordinateAxis i) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero henergyZero
    _ = ∫ x, R x * φ x := heq
    _ = ∫ x, R x * φ x ∂ν :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsourceZero).symm

/-- A full sourced Green formula already contains the interior Poisson
equation: for tests supported in the open half-plane its boundary term
vanishes.  Hence it determines the local flux divergence. -/
theorem of_green_formula {f : CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (hAc : ∀ i j, HasCompactSupport (A i j))
    (R : CoordinatePlane → ℝ) (hR : MemLp R 2 ν)
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (hgreen : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * J j x * withinPartial φ i x ∂ν) =
        (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * G.firstTrace j t)) *
          φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν) :
    ∀ᵐ x ∂ν, x ∈ U → divergence A J H x = -R x := by
  apply of_interior_poisson_equation G A hA hAc R hR hU
  intro φ hφ hφc hφU
  have hg := hgreen φ hφ hφc (hφU.trans inter_subset_left)
  have hz (t : ℝ) : φ (boundaryPoint t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hopen := (hφU ht).2
    change 0 < (boundaryPoint t) 0 at hopen
    simp [boundaryPoint] at hopen
  simpa only [hz, mul_zero, integral_zero, zero_add] using hg

end SteklovLean.HalfSpaceLocalFluxDivergence

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.divergence

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.divergence_eq_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.divergence_eq_of_eventuallyEq

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.of_interior_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.of_interior_equation

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.of_interior_poisson_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.of_interior_poisson_equation

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.green_of_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.green_of_divergence

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.green_of_divergence_upperSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.green_of_divergence_upperSupport

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.green_of_interior_poisson_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.green_of_interior_poisson_equation

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.zeroBoundary_of_interior_poisson_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.zeroBoundary_of_interior_poisson_equation

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation

/-- info: 'SteklovLean.HalfSpaceLocalFluxDivergence.of_green_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalFluxDivergence.of_green_formula
