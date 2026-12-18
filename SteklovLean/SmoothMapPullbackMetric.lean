module

public import SteklovLean.ImmersionPullbackMetric

@[expose] public section

/-!
# Smooth pullback bilinear forms for manifold maps

This is the local, non-immersive part of `ImmersionPullbackMetric`: a
`C^(m+1)` map into a real inner-product space has a `C^m` pullback Euclidean
bilinear form.  Injectivity is deliberately separate, so the result applies
directly to atlas charts on their sources.
-/

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Function Manifold Set
open scoped Bundle ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.SmoothMapPullbackMetric

open ImmersionPullbackMetric

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Pull back the Euclidean bilinear form using the manifold derivative of
an arbitrary map. -/
def mapPullbackInner (f : M → G) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let T := tangentModelEquiv (I := I) p
  let L : E →L[ℝ] G := (mvfderiv I f p).comp T.symm.toContinuousLinearMap
  let B : E →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp
    (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) L L
  let innerArrow : (TangentSpace I p →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    T.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  (T.arrowCongr innerArrow).symm B

@[simp]
theorem mapPullbackInner_apply (f : M → G) (p : M)
    (v w : TangentSpace I p) :
    mapPullbackInner (I := I) f p v w =
      inner ℝ (mvfderiv I f p v) (mvfderiv I f p w) := by
  simp [mapPullbackInner]

/-- The derivative of `f` in the fixed tangent coordinates based at `p₀`. -/
def mapDifferentialInCoordinates (f : M → G) (p₀ p : M) : E →L[ℝ] G :=
  inTangentCoordinates I 𝓘(ℝ, G) id f
    (fun q ↦ mfderiv I 𝓘(ℝ, G) f q) p₀ p

/-- The pullback form in a fixed tangent trivialization. -/
def mapPullbackInnerInCoordinates (f : M → G) (p₀ p : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp
    (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ)
    (mapDifferentialInCoordinates (I := I) f p₀ p)
    (mapDifferentialInCoordinates (I := I) f p₀ p)

theorem mapPullbackInner_trivializationAt (f : M → G) (p₀ p : M)
    (hp : p ∈ (trivializationAt E (TangentSpace I) p₀).baseSet) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
      p₀ ⟨p, mapPullbackInner (I := I) f p⟩).2 =
        mapPullbackInnerInCoordinates (I := I) f p₀ p := by
  have hpChart : p ∈ (chartAt H p₀).source := by
    simpa [TangentSpace] using hp
  have hpInner : p ∈
      (trivializationAt (E →L[ℝ] ℝ)
        (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀).baseSet := by
    simp [hom_trivializationAt_baseSet, hpChart]
  ext v w
  rw [hom_trivializationAt_apply]
  change
    ((ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀ p p₀ p
        (mapPullbackInner (I := I) f p)) v) w =
      mapPullbackInnerInCoordinates (I := I) f p₀ p v w
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    ℝ (trivializationAt (E →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀) hpInner]
  rw [hom_trivializationAt_apply]
  simp [mapPullbackInnerInCoordinates, mapDifferentialInCoordinates,
    mapPullbackInner, tangentModelEquiv, ContinuousLinearMap.inCoordinates,
    inTangentCoordinates, mvfderiv]
  rfl

/-- On an open set, a `C^(m+1)` map has a `C^m` pullback bilinear-form
section.  This includes `m = ∞`, since `∞ + 1 = ∞`. -/
theorem contMDiffOn_mapPullbackInner
    {m n : WithTop ℕ∞} (f : M → G) {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, G) n f U)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p
        (mapPullbackInner (I := I) f p)) U := by
  intro p₀ hp₀
  have hfAt : ContMDiffAt I 𝓘(ℝ, G) n f p₀ :=
    (hf p₀ hp₀).contMDiffAt (hU.mem_nhds hp₀)
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] G) m
      (mapDifferentialInCoordinates (I := I) f p₀) p₀ :=
    hfAt.mfderiv_const hmn
  have hmetric : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] E →L[ℝ] ℝ)) m
      (mapPullbackInnerInCoordinates (I := I) f p₀) p₀ := by
    let normL : NormedAddCommGroup (E →L[ℝ] G) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let normB : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedAddCommGroup (E →L[ℝ] G) := normL
    letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := normB
    have hPullback : ContDiff ℝ m
        (fun L : E →L[ℝ] G ↦ ContinuousLinearMap.bilinearComp
          (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) L L) := by
      let A := (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ)
      have hB : @IsBoundedBilinearMap ℝ
          (E →L[ℝ] G) (E →L[ℝ] G) (E →L[ℝ] E →L[ℝ] ℝ) _
          normL.toSeminormedAddCommGroup
          (inferInstance : NormedSpace ℝ (E →L[ℝ] G)).toModule
          normL.toSeminormedAddCommGroup
          (inferInstance : NormedSpace ℝ (E →L[ℝ] G)).toModule
          normB.toSeminormedAddCommGroup
          (inferInstance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ)).toModule
          (fun P : (E →L[ℝ] G) × (E →L[ℝ] G) ↦
            (ContinuousLinearMap.bilinearComp A P.1 P.2 :
              E →L[ℝ] E →L[ℝ] ℝ)) := by
        refine {
          add_left := ?_
          smul_left := ?_
          add_right := ?_
          smul_right := ?_
          bound := ?_ }
        · intro L₁ L₂ K
          ext v w
          simp [A, ContinuousLinearMap.bilinearComp]
        · intro c L K
          ext v w
          simp [A, ContinuousLinearMap.bilinearComp]
        · intro L K₁ K₂
          ext v w
          simp [A, ContinuousLinearMap.bilinearComp]
        · intro c L K
          ext v w
          simp [A, ContinuousLinearMap.bilinearComp]
        · refine ⟨max ‖A‖ 1, by positivity, ?_⟩
          intro L K
          simp only [ContinuousLinearMap.bilinearComp,
            ContinuousLinearMap.opNorm_flip]
          calc
            ‖((A.comp L).flip).comp K‖ ≤ ‖(A.comp L).flip‖ * ‖K‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
            _ = ‖A.comp L‖ * ‖K‖ := by
              rw [ContinuousLinearMap.opNorm_flip]
            _ ≤ (max ‖A‖ 1 * ‖L‖) * ‖K‖ := by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le A L).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg L))
      exact hB.contDiff.comp₂ contDiff_id contDiff_id
    exact hPullback.comp_contMDiffAt hD
  apply hmetric.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) p₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
  exact mapPullbackInner_trivializationAt (I := I) f p₀ p hp

end SteklovLean.SmoothMapPullbackMetric

section AxiomCheck

open SteklovLean.SmoothMapPullbackMetric

/-- info: 'SteklovLean.SmoothMapPullbackMetric.contMDiffOn_mapPullbackInner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contMDiffOn_mapPullbackInner

end AxiomCheck
