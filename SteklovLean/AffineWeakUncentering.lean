module

public import SteklovLean.AffineRestrictedIntegration

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace SteklovLean.AffineWeakUncentering
open AffineHaarWeakTransport WeakDeriv
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (a : F)
local notation "T" => affine L a

/-- Weak identities return through the inverse affine map with the true inverse direction. -/
theorem weakLine {f g : F → ℝ} {v : F} {U : Set F}
    (H : HasWeakLineDerivAtOn ν f g v U) :
    HasWeakLineDerivAtOn μ (f ∘ T) (g ∘ T) (L.symm v) ((T).symm '' U) := by
  have he : affine L.symm (-L.symm a) = (T).symm := by
    ext x
    simp only [affine_apply, affine_symm_apply]
    simpa only [sub_eq_add_neg] using (map_sub L.symm x a).symm
  have hh := weakLine_affine ν μ L.symm (-L.symm a) H
  rw [he] at hh
  simpa only [Homeomorph.symm_symm] using hh

/-- Compact-local L2 is transported on the exact inverse test region. -/
theorem localLp {V : Type*} [NormedAddCommGroup V] {f : F → V} {U : Set F}
    (H : ∀ K : Set F, IsCompact K → K ⊆ U → MemLp f 2 (ν.restrict K)) :
    ∀ K : Set E, IsCompact K → K ⊆ (T).symm '' U → MemLp (f ∘ T) 2 (μ.restrict K) := by
  intro K hK hKU
  have hs : T '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hKU hx
    simpa only [← he, Homeomorph.apply_symm_apply] using hy
  have hm := (AffineRestrictedIntegration.uncenter_memLp μ ν L a (T '' K) f 2).mpr
    (H _ (hK.image (T).continuous) hs)
  simpa only [Set.image_image, Homeomorph.symm_apply_apply, Set.image_id'] using hm

/-- A raw local first weak witness survives uncentering without choosing new representatives. -/
theorem first {f g : F → ℝ} {v : F} {U : Set F}
    (H : HasWeakLineDerivAtOnLocallyL2 ν f g v U) :
    HasWeakLineDerivAtOnLocallyL2 μ (f ∘ T) (g ∘ T) (L.symm v) ((T).symm '' U) := by
  refine ⟨weakLine μ ν L a H.1, ?_⟩
  intro K hK hKU
  exact ⟨localLp μ ν L a (fun S hS hSU ↦ (H.2 S hS hSU).1) K hK hKU,
    localLp μ ν L a (fun S hS hSU ↦ (H.2 S hS hSU).2) K hK hKU⟩

/-- Both ordered second weak identities and all three local L2 slots return to model coordinates. -/
theorem second {f g h : F → ℝ} {v w : F} {U : Set F}
    (H : HasWeakSecondLineDerivAtOnLocallyL2 ν f g h v w U) :
    HasWeakSecondLineDerivAtOnLocallyL2 μ (f ∘ T) (g ∘ T) (h ∘ T)
      (L.symm v) (L.symm w) ((T).symm '' U) := by
  apply HasWeakLineDerivAtOnLocallyL2.second
  · exact first μ ν L a ⟨H.1.1, fun K hK hKU ↦
      ⟨(H.2 K hK hKU).1, (H.2 K hK hKU).2.1⟩⟩
  · exact first μ ν L a ⟨H.1.2, fun K hK hKU ↦ (H.2 K hK hKU).2⟩

end SteklovLean.AffineWeakUncentering

/-- info: 'SteklovLean.AffineWeakUncentering.weakLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineWeakUncentering.weakLine

/-- info: 'SteklovLean.AffineWeakUncentering.localLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineWeakUncentering.localLp

/-- info: 'SteklovLean.AffineWeakUncentering.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineWeakUncentering.first

/-- info: 'SteklovLean.AffineWeakUncentering.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.AffineWeakUncentering.second
