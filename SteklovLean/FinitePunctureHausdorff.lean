module

public import SteklovLean.FinitePunctureOpenCharts

@[expose] public section

/-!
# Hausdorffness of a finite puncture filling

The final topology used for adjoining the punctures is Hausdorff only when
the punctures really lie at infinity.  We record that hypothesis in its
local separation form: near any old point, every end coordinate stays a
positive distance away from zero.  This is the form needed to separate an
old point from the new centre of a filled disk.
-/

noncomputable section

set_option linter.style.haveILetI false

open Metric Set Topology

namespace SteklovLean.FinitePunctureHausdorff

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts

variable {M J : Type*} [TopologicalSpace M]

/-- Local form of the assertion that the added centres lie at infinity.

For every old point and every end, an old neighbourhood is separated from
the zero end-coordinate by a positive radius strictly inside the end disk.
Under the compact-exhaustion formulation in the paper, this follows by
taking a compact truncated core and using that compact subsets of a
Hausdorff surface are closed. -/
def PuncturesLieAtInfinity
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) : Prop :=
  ∀ q l, ∃ δ : ℝ, 0 < δ ∧ δ < R l ∧
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧
      ∀ q' ∈ U, q' ∈ (p l).source → δ ≤ ‖p l q'‖

private theorem puncture_mem_filledChart_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    puncture l ∈ (filledChart p R hR htarget hdisjoint l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rw [filledChart_source, range_filledDiskMap_eq p R hR htarget l]
  exact Or.inl (by rfl)

/-- An old point and a new puncture have disjoint open neighbourhoods. -/
theorem exists_disjoint_isOpen_ofOriginal_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R) (q : M) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∃ U V : Set (Filling (M := M) (J := J)),
      IsOpen U ∧ IsOpen V ∧ ofOriginal q ∈ U ∧ puncture l ∈ V ∧
        Disjoint U V := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  rcases hinfinity q l with ⟨δ, hδ, hδR, W, hWopen, hqW, haway⟩
  let e := filledChart p R hR htarget hdisjoint l
  let U : Set (Filling (M := M) (J := J)) := ofOriginal '' W
  let V : Set (Filling (M := M) (J := J)) :=
    e.source ∩ e ⁻¹' ball (0 : ℂ) δ
  refine ⟨U, V, ?_, ?_, ⟨q, hqW, rfl⟩, ?_, ?_⟩
  · exact (isOpenMap_ofOriginal p R hR htarget) W hWopen
  · exact e.isOpen_inter_preimage Metric.isOpen_ball
  · constructor
    · exact puncture_mem_filledChart_source p R hR htarget hdisjoint l
    · change e (puncture l) ∈ ball (0 : ℂ) δ
      rw [show e (puncture l) = 0 by
          exact filledChart_puncture p R hR htarget hdisjoint l]
      simpa [mem_ball] using hδ
  · apply Set.disjoint_left.2
    intro x hxU hxV
    rcases hxU with ⟨q', hq'W, rfl⟩
    have hq'Source : q' ∈ (p l).source := by
      have hs := hxV.1
      rw [show e.source = Set.range (filledDiskMap p R l) by
          exact filledChart_source p R hR htarget hdisjoint l,
        range_filledDiskMap_eq p R hR htarget l] at hs
      rcases hs with hs | ⟨a, ha, heq⟩
      · simp [puncture, ofOriginal] at hs
      · have hqa : q' = a := ofOriginal_injective heq.symm
        simpa [hqa] using ha
    have hsmall := hxV.2
    change e (ofOriginal q') ∈ ball (0 : ℂ) δ at hsmall
    rw [show e (ofOriginal q') = p l q' by
      exact filledChart_ofOriginal p R hR htarget hdisjoint l hq'Source] at hsmall
    exact (not_lt_of_ge (haway q' hq'W hq'Source))
      (by simpa [mem_ball] using hsmall)

/-- The final topology is Hausdorff once the old surface is Hausdorff, the
end charts are disjoint, and their zero coordinates lie at infinity. -/
theorem t2Space_filling
    [T2Space M]
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hinfinity : PuncturesLieAtInfinity p R) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    T2Space (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  constructor
  intro x y hxy
  cases x with
  | inl q =>
      cases y with
      | inl q' =>
          have hqq' : q ≠ q' := by
            intro h
            exact hxy (congrArg Sum.inl h)
          rcases t2_separation hqq' with
            ⟨U, V, hUopen, hVopen, hqU, hq'V, hUV⟩
          refine ⟨ofOriginal '' U, ofOriginal '' V,
            (isOpenMap_ofOriginal p R hR htarget) U hUopen,
            (isOpenMap_ofOriginal p R hR htarget) V hVopen,
            ⟨q, hqU, rfl⟩, ⟨q', hq'V, rfl⟩, ?_⟩
          apply Set.disjoint_left.2
          rintro _ ⟨a, haU, rfl⟩ ⟨b, hbV, hab⟩
          apply Set.disjoint_left.1 hUV haU
          have : a = b := ofOriginal_injective hab.symm
          simpa [this] using hbV
      | inr l =>
          exact exists_disjoint_isOpen_ofOriginal_puncture
            p R hR htarget hdisjoint hinfinity q l
  | inr l =>
      cases y with
      | inl q =>
          rcases exists_disjoint_isOpen_ofOriginal_puncture
              p R hR htarget hdisjoint hinfinity q l with
            ⟨U, V, hUopen, hVopen, hqU, hlV, hUV⟩
          exact ⟨V, U, hVopen, hUopen, hlV, hqU, hUV.symm⟩
      | inr k =>
          have hlk : l ≠ k := by
            intro h
            exact hxy (congrArg Sum.inr h)
          refine ⟨(filledChart p R hR htarget hdisjoint l).source,
            (filledChart p R hR htarget hdisjoint k).source,
            (filledChart p R hR htarget hdisjoint l).open_source,
            (filledChart p R hR htarget hdisjoint k).open_source,
            puncture_mem_filledChart_source p R hR htarget hdisjoint l,
            puncture_mem_filledChart_source p R hR htarget hdisjoint k, ?_⟩
          exact disjoint_filledChart_sources p R hR htarget hdisjoint hlk

end SteklovLean.FinitePunctureHausdorff

section AxiomCheck

open SteklovLean.FinitePunctureHausdorff

/-- info: 'SteklovLean.FinitePunctureHausdorff.t2Space_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t2Space_filling

end AxiomCheck
