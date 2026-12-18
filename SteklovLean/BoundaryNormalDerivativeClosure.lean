module

public import SteklovLean.CompactNormalDerivativeL2

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology BigOperators
namespace SteklovLean.BoundaryNormalDerivativeClosure
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakDeriv

/-- One normal derivative representative satisfies the interior weak identity
and is L2 on the entire boundary compact. Within and ordinary derivatives are
identified on the test domain, rather than silently interchanged. -/
theorem close {S K U : Set CoordinatePlane} (hK : IsCompact K) (hKS : K ⊆ S)
    (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (hUK : U ⊆ K) (hUS : U ⊆ interior S)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (J H : Fin 2 → CoordinatePlane → ℝ)
    (R M : CoordinatePlane → ℝ) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) S)
    (hn : ∀ x ∈ S, a 0 0 x ≠ 0)
    (hJL : ∀ j, MemLp (J j) 2 (volume.restrict K))
    (hHL : ∀ j, MemLp (H j) 2 (volume.restrict K))
    (hRL : MemLp R 2 (volume.restrict K)) (hML : MemLp M 2 (volume.restrict K))
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 volume (J 1) M (coordinateAxis 0) U)
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x*J j x)*fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x*φ x) :
    let G := fun x ↦ -R x-∑ j : Fin 2,
      (a 1 j x*H j x+J j x*fderivWithin ℝ (a 1 j) S x (coordinateAxis 1))
    let N := fun x ↦ (a 0 0 x)⁻¹*(G x-(a 0 1 x*M x+J 1 x*
      fderivWithin ℝ (a 0 1) S x (coordinateAxis 0))) +
      (a 0 0 x*J 0 x)*fderivWithin ℝ (fun y ↦ (a 0 0 y)⁻¹) S x (coordinateAxis 0)
    MemLp N 2 (volume.restrict K) ∧
      HasWeakLineDerivAtOnLocallyL2 volume (J 0) N (coordinateAxis 0) U := by
  intro G N
  have hGL := CompactNormalDerivativeL2.flux volume hK hKS hS (a 1) J H R (ha 1) hJL hHL hRL
  have hNL := CompactNormalDerivativeL2.inversion volume hK hKS hS (a 0 0) (a 0 1)
    (J 0) (J 1) G M (ha 0 0) (ha 0 1) hn (hJL 0) (hJL 1) hGL hML
  have hsub : U ⊆ S := hUS.trans interior_subset
  have hw := WeakC1NormalInversion.from_divergence hU a J H R M
    (fun i j ↦ (ha i j).mono hsub) (fun x hx ↦ hn x (hsub hx)) hJ hmixed
    (fun L hL hLU ↦ hRL.mono_measure (Measure.restrict_mono (hLU.trans hUK) le_rfl)) he
  refine ⟨hNL, ?_, ?_⟩
  · apply hw.1.congr_on (fun _ _ ↦ rfl)
    intro x hx
    dsimp only [N, G]
    simp only [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hUS hx))]
  · intro L hL hLU
    have hm := Measure.restrict_mono (hLU.trans hUK) (le_refl (volume : Measure CoordinatePlane))
    exact ⟨(hJL 0).mono_measure hm, hNL.mono_measure hm⟩

end SteklovLean.BoundaryNormalDerivativeClosure

/-- info: 'SteklovLean.BoundaryNormalDerivativeClosure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalDerivativeClosure.close
