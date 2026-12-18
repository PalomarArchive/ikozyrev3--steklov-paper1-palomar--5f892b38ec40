module

public import SteklovLean.HalfSpaceFluxCutoffSource

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped ContDiff Topology BigOperators
namespace SteklovLean.HalfSpaceCutoffDivergenceLocality
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence

/-- All slots of a smooth-cutoff product vanish even on the boundary of
its closed support. This permits coefficient comparison using only equality
on that closed support, without assuming equality of coefficient derivatives. -/
theorem jet_zero_off_interior (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∉ interior (tsupport a)) :
    mulValue a f x = 0 ∧ (∀ i, mulFirst a f J i x = 0) ∧
      ∀ i j, mulSecond a f J H i j x = 0 := by
  have hz {v : CoordinatePlane → ℝ} (hv : Continuous v) (hs : tsupport v ⊆ tsupport a) : v x = 0 := by
    apply notMem_support.mp
    exact fun ht ↦ hx ((interior_maximal ((subset_tsupport v).trans hs) hv.isOpen_support) ht)
  have ha0 := hz ha.continuous (Subset.refl _)
  have hd (i : Fin 2) : fderiv ℝ a x (coordinateAxis i) = 0 :=
    hz (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)).continuous
      (tsupport_fderiv_apply_subset ℝ (coordinateAxis i))
  have hdd (i j : Fin 2) :
      fderiv ℝ (fun z ↦ fderiv ℝ a z (coordinateAxis i)) x (coordinateAxis j) = 0 :=
    hz (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)) (coordinateAxis j)).continuous
      ((tsupport_fderiv_apply_subset ℝ (coordinateAxis j)).trans
        (tsupport_fderiv_apply_subset ℝ (coordinateAxis i)))
  simp only [mulValue, mulFirst, mulSecond, ha0, hd, hdd, zero_mul, add_zero,
    implies_true, and_self]

/-- Two metric localizations agreeing on the cutoff support give exactly
the same FULL product divergence. Coefficient derivatives agree on its
interior as germs; every product slot vanishes off that interior. -/
theorem divergence_eq (A B : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a)
    (hAB : ∀ x ∈ tsupport a, ∀ i j, A i j x = B i j x)
    (f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (x : CoordinatePlane) :
    divergence A (mulFirst a f J) (mulSecond a f J H) x =
      divergence B (mulFirst a f J) (mulSecond a f J H) x := by
  by_cases hx : x ∈ interior (tsupport a)
  · have he (i j : Fin 2) : A i j =ᶠ[𝓝 x] B i j := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact hAB y (interior_subset hy) i j
    have hv (i j : Fin 2) := (he i j).eq_of_nhds
    have hd (i j k : Fin 2) : withinPartial (A i j) k x = withinPartial (B i j) k x := by
      unfold withinPartial
      rw [(he i j).fderivWithin_eq_of_nhds]
    simp only [divergence, hv, hd]
  · obtain ⟨_, hJ, hH⟩ := jet_zero_off_interior a ha f J H hx
    simp only [divergence, hJ, hH, mul_zero, add_zero, Finset.sum_const_zero]

end SteklovLean.HalfSpaceCutoffDivergenceLocality

/-- info: 'SteklovLean.HalfSpaceCutoffDivergenceLocality.jet_zero_off_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffDivergenceLocality.jet_zero_off_interior

/-- info: 'SteklovLean.HalfSpaceCutoffDivergenceLocality.divergence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffDivergenceLocality.divergence_eq
