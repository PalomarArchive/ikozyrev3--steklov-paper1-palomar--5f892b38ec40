module

public import SteklovLean.WeakCutoffDomainExtension
public import SteklovLean.LocalWeakSecondCutoff
public import SteklovLean.HalfSpaceWithinApprox

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
namespace SteklovLean.HalfSpaceLocalH2Cutoff
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open WeakDeriv LocalWeakSecondCutoff
local notation "ν" => volume.restrict upperHalfPlane

/-- Multiplication after compact restriction equals literal multiplication
on the upper half-plane when the coefficient is supported in the local ball. -/
private theorem mul_indicator {a f : CoordinatePlane → ℝ} {z : CoordinatePlane} {s : ℝ}
    (ha : tsupport a ⊆ Metric.ball z s) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    a x * (Metric.closedBall z s ∩ upperHalfPlane).indicator f x = a x * f x := by
  by_cases hxa : x ∈ tsupport a
  · rw [indicator_of_mem (show x ∈ Metric.closedBall z s ∩ upperHalfPlane from
      ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp (ha hxa)).le, hx⟩)]
  · rw [image_eq_zero_of_notMem_tsupport hxa, zero_mul, zero_mul]

/-- A smooth cutoff contained in the local ball produces actual compact H2
fields on the whole upper half-plane. Indicators are used only inside the
proof to obtain global L2; all returned slots are the literal Leibniz fields,
including both first-derivative terms and the second cutoff derivative. -/
theorem localize {z : CoordinatePlane} {s : ℝ}
    (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hf : MemLp f 2 (volume.restrict (Metric.closedBall z s ∩ upperHalfPlane)))
    (hJ : ∀ i, MemLp (J i) 2 (volume.restrict (Metric.closedBall z s ∩ upperHalfPlane)))
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.closedBall z s ∩ upperHalfPlane)))
    (hfirst : ∀ i, HasWeakLineDerivAtOn volume f (J i) (coordinateAxis i)
      (Metric.ball z s ∩ openUpperHalfPlane))
    (hsecond : ∀ i j, HasWeakLineDerivAtOn volume (J i) (H i j) (coordinateAxis j)
      (Metric.ball z s ∩ openUpperHalfPlane))
    (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Metric.ball z s) :
    let v := fun x ↦ χ x * f x
    let q := fun i ↦ first χ f (J i) (coordinateAxis i)
    let r := fun i j ↦ second χ f (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)
    MemLp v 2 ν ∧ (∀ i, MemLp (q i) 2 ν) ∧ (∀ i j, MemLp (r i j) 2 ν) ∧
    (∀ i, HasWeakLineDerivAtOn volume v (q i) (coordinateAxis i) openUpperHalfPlane) ∧
    (∀ i j, HasWeakLineDerivAtOn volume (q i) (r i j) (coordinateAxis j) openUpperHalfPlane) ∧
    HasCompactSupport (upperHalfPlane.indicator v) ∧
    (∀ i, HasCompactSupport (upperHalfPlane.indicator (q i))) ∧
    tsupport v ⊆ tsupport χ ∧ (∀ i, tsupport (q i) ⊆ tsupport χ) ∧
    (∀ i j, tsupport (r i j) ⊆ tsupport χ) := by
  intro v q r
  let K := Metric.closedBall z s ∩ upperHalfPlane
  let U := Metric.ball z s ∩ openUpperHalfPlane
  have hK : IsCompact K := (isCompact_closedBall z s).inter_right isClosed_upper
  have hUK : U ⊆ K := fun x hx ↦
    ⟨Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx.1).le, (show 0 ≤ x 0 from (show 0 < x 0 from hx.2).le)⟩
  have hfg : MemLp (K.indicator f) 2 volume := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hf
  have hjg (i : Fin 2) : MemLp (K.indicator (J i)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr (hJ i)
  have hhg (i j : Fin 2) : MemLp (K.indicator (H i j)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr (hH i j)
  have hfi (i : Fin 2) : HasWeakLineDerivAtOn volume (K.indicator f) (K.indicator (J i)) (coordinateAxis i) U :=
    (hfirst i).congr_on (fun x hx ↦ (indicator_of_mem (hUK hx) f).symm)
      (fun x hx ↦ (indicator_of_mem (hUK hx) (J i)).symm)
  have hsi (i j : Fin 2) : HasWeakLineDerivAtOn volume (K.indicator (J i))
      (K.indicator (H i j)) (coordinateAxis j) U :=
    (hsecond i j).congr_on (fun x hx ↦ (indicator_of_mem (hUK hx) (J i)).symm)
      (fun x hx ↦ (indicator_of_mem (hUK hx) (H i j)).symm)
  have hid (i j : Fin 2) := WeakCutoffDomainExtension.weakSecond_mul_on_of_support
    ⟨hfi i, hsi i j⟩ (hfi j) hfg (hjg i) (hjg j) (hhg i j) hχ
    (show tsupport χ ∩ openUpperHalfPlane ⊆ U from fun _ hx ↦ ⟨hs hx.1, hx.2⟩)
  have hd (i : Fin 2) : tsupport (fun x ↦ fderiv ℝ χ x (coordinateAxis i)) ⊆ Metric.ball z s :=
    (tsupport_fderiv_apply_subset ℝ (coordinateAxis i)).trans hs
  have hdd (i j : Fin 2) : tsupport (fun x ↦ fderiv ℝ
      (fun y ↦ fderiv ℝ χ y (coordinateAxis i)) x (coordinateAxis j)) ⊆ Metric.ball z s :=
    (tsupport_fderiv_apply_subset ℝ (coordinateAxis j)).trans (hd i)
  have hv (x : CoordinatePlane) (hx : x ∈ upperHalfPlane) : χ x * K.indicator f x = v x :=
    mul_indicator hs hx
  have hq (i : Fin 2) (x : CoordinatePlane) (hx : x ∈ upperHalfPlane) :
      first χ (K.indicator f) (K.indicator (J i)) (coordinateAxis i) x = q i x := by
    dsimp only [first, q]
    rw [mul_indicator hs hx, mul_comm (K.indicator f x), mul_indicator (hd i) hx, mul_comm _ (f x)]
  have hr (i j : Fin 2) (x : CoordinatePlane) (hx : x ∈ upperHalfPlane) :
      second χ (K.indicator f) (K.indicator (J i)) (K.indicator (J j)) (K.indicator (H i j))
        (coordinateAxis i) (coordinateAxis j) x = r i j x := by
    dsimp only [second, r]
    rw [mul_indicator hs hx, mul_comm (K.indicator (J i) x), mul_indicator (hd j) hx,
      mul_comm (K.indicator (J j) x), mul_indicator (hd i) hx,
      mul_comm (K.indicator f x), mul_indicator (hdd i j) hx]
    ring
  have hlocal (i j : Fin 2) : HasWeakSecondLineDerivAtOnLocallyL2 volume v (q i) (r i j)
      (coordinateAxis i) (coordinateAxis j) openUpperHalfPlane := by
    refine ⟨⟨(hid i j).1.1.congr_on (fun x hx ↦ hv x (HalfSpaceWithinApprox.open_upper_subset hx)) (fun x hx ↦ hq i x (HalfSpaceWithinApprox.open_upper_subset hx)),
      (hid i j).1.2.congr_on (fun x hx ↦ hq i x (HalfSpaceWithinApprox.open_upper_subset hx)) (fun x hx ↦ hr i j x (HalfSpaceWithinApprox.open_upper_subset hx))⟩, ?_⟩
    intro L hL hLU
    obtain ⟨h0, h1, h2⟩ := (hid i j).2 L hL hLU
    have hAE : ∀ᵐ x ∂volume.restrict L, x ∈ L := ae_restrict_mem hL.measurableSet
    refine ⟨h0.ae_eq ?_, h1.ae_eq ?_, h2.ae_eq ?_⟩
    · exact hAE.mono (fun x hx ↦ hv x (show 0 ≤ x 0 from (show 0 < x 0 from hLU hx).le))
    · exact hAE.mono (fun x hx ↦ hq i x (show 0 ≤ x 0 from (show 0 < x 0 from hLU hx).le))
    · exact hAE.mono (fun x hx ↦ hr i j x (show 0 ≤ x 0 from (show 0 < x 0 from hLU hx).le))
  have hm (a g : CoordinatePlane → ℝ) (ha : Continuous a) (hga : MemLp g 2 (volume.restrict K))
      (haS : tsupport a ⊆ Metric.ball z s) : MemLp (fun x ↦ a x*g x) 2 ν := by
    have hg := (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr hga
    have hca : HasCompactSupport a := (isCompact_closedBall z s).of_isClosed_subset
      (isClosed_tsupport a) (haS.trans Metric.ball_subset_closedBall)
    have hmul : MemLp (fun x ↦ a x * K.indicator g x) 2 volume :=
      (ha.memLp_top_of_hasCompactSupport hca volume).fun_mul hg
    apply (hmul.restrict upperHalfPlane).ae_eq
    exact (ae_restrict_mem isClosed_upper.measurableSet).mono (fun x hx ↦ mul_indicator haS hx)
  have hqL (i : Fin 2) : MemLp (q i) 2 ν := by
    have h := (hm χ (J i) hχ.continuous (hJ i) hs).add
      (hm _ f (EuclideanClosable.contDiff_fderiv_apply hχ (coordinateAxis i)).continuous hf (hd i))
    refine MemLp.ae_eq ?_ h
    exact Eventually.of_forall (fun x ↦ by dsimp only [q, first, Pi.add_apply]; ring)
  have hrL (i j : Fin 2) : MemLp (r i j) 2 ν := by
    have h := (((hm χ (H i j) hχ.continuous (hH i j) hs).add
      (hm _ (J i) (EuclideanClosable.contDiff_fderiv_apply hχ (coordinateAxis j)).continuous (hJ i) (hd j))).add
      (hm _ (J j) (EuclideanClosable.contDiff_fderiv_apply hχ (coordinateAxis i)).continuous (hJ j) (hd i))).add
      (hm _ f (EuclideanClosable.contDiff_fderiv_apply
        (EuclideanClosable.contDiff_fderiv_apply hχ (coordinateAxis i)) (coordinateAxis j)).continuous hf (hdd i j))
    refine MemLp.ae_eq ?_ h
    exact Eventually.of_forall (fun x ↦ by dsimp only [r, second, Pi.add_apply]; ring)
  have hvc : tsupport v ⊆ tsupport χ := tsupport_mul_subset_left
  have hqc (i : Fin 2) : tsupport (q i) ⊆ tsupport χ := tsupport_first χ f (J i) (coordinateAxis i)
  have hrc (i j : Fin 2) : tsupport (r i j) ⊆ tsupport χ :=
    tsupport_second χ f (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)
  have hcompact (a : CoordinatePlane → ℝ) (ha : tsupport a ⊆ tsupport χ) :
      HasCompactSupport (upperHalfPlane.indicator a) := by
    refine HasCompactSupport.intro hc ?_
    intro x hx
    by_cases hu : x ∈ upperHalfPlane
    · rw [indicator_of_mem hu]
      exact image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (ha hy))
    · exact indicator_of_notMem hu a
  exact ⟨hm χ f hχ.continuous hf hs, hqL, hrL, fun i ↦ (hlocal i 0).1.1,
    fun i j ↦ (hlocal i j).1.2, hcompact v hvc, fun i ↦ hcompact (q i) (hqc i), hvc, hqc, hrc⟩

end SteklovLean.HalfSpaceLocalH2Cutoff

/-- info: 'SteklovLean.HalfSpaceLocalH2Cutoff.localize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalH2Cutoff.localize
