module

public import SteklovLean.FinitePunctureOpenCharts
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-!
# Connected components of a finite puncture filling

Filling a puncture in a connected end does not join two components.  We make
this precise by constructing a homeomorphism between the connected-component
spaces of the original surface and its finite puncture filling.
-/

noncomputable section

set_option linter.style.haveILetI false

open Metric Set Topology

namespace SteklovLean.FinitePunctureConnectedComponents

open FinitePunctureValueGluing FinitePunctureTopology

variable {M J : Type*} [TopologicalSpace M]

/-- A punctured complex disk of positive radius is connected.  This is the
two-dimensional fact used in the paper's component argument. -/
theorem isConnected_puncturedDisk (R : ℝ) (hR : 0 < R) :
    IsConnected (ball (0 : ℂ) R \ {0}) := by
  let u := OpenPartialHomeomorph.univBall (0 : ℂ) R
  let e : ℂ ≃ₜ ball (0 : ℂ) R :=
    (((Homeomorph.Set.univ ℂ).symm.trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source 0 R).symm)).trans
      u.toHomeomorphSourceTarget).trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target 0 hR))
  have he0 : (e 0 : ℂ) = 0 := by
    change OpenPartialHomeomorph.univBall (0 : ℂ) R 0 = 0
    simp
  let e0 : ({0}ᶜ : Set ℂ) ≃ₜ
      {z : ball (0 : ℂ) R // (z : ℂ) ∈ ({0}ᶜ : Set ℂ)} :=
    e.subtype (fun z => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro hz hzero
        apply hz
        have : e z = e 0 := Subtype.ext (hzero.trans he0.symm)
        exact e.injective this
      · intro hz hzero
        subst z
        exact hz he0)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hc0 : IsConnected ({0}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank hrank 0
  letI : ConnectedSpace ({0}ᶜ : Set ℂ) := Subtype.connectedSpace hc0
  letI : ConnectedSpace {z : ball (0 : ℂ) R // (z : ℂ) ∈ ({0}ᶜ : Set ℂ)} :=
    (e0.connectedSpace_iff).mp inferInstance
  have hcont : Continuous
      (fun z : {z : ball (0 : ℂ) R // (z : ℂ) ∈ ({0}ᶜ : Set ℂ)} =>
        (z.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hi : IsConnected
      ((fun z : {z : ball (0 : ℂ) R // (z : ℂ) ∈ ({0}ᶜ : Set ℂ)} =>
        (z.1 : ℂ)) '' Set.univ) :=
    isConnected_univ.image _ hcont.continuousOn
  rw [show
      ((fun z : {z : ball (0 : ℂ) R // (z : ℂ) ∈ ({0}ᶜ : Set ℂ)} =>
        (z.1 : ℂ)) '' Set.univ) = ball (0 : ℂ) R \ {0} by
    ext z
    constructor
    · rintro ⟨w, -, rfl⟩
      exact ⟨w.1.property, by simpa using w.property⟩
    · rintro ⟨hzball, hz0⟩
      exact ⟨⟨⟨z, hzball⟩, by simpa using hz0⟩, Set.mem_univ _, rfl⟩] at hi
  exact hi

/-- An end source is connected because its puncture chart is a homeomorphism
onto a punctured complex disk. -/
theorem isConnected_endSource
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (l : J) : IsConnected (p l).source := by
  have ht : IsConnected (p l).target := by
    rw [htarget l]
    exact isConnected_puncturedDisk (R l) (hR l)
  letI : ConnectedSpace (p l).target := Subtype.connectedSpace ht
  letI : ConnectedSpace (p l).source :=
    (p l).toHomeomorphSourceTarget.connectedSpace_iff.mpr inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- A canonical old point in each nonempty connected end source. -/
noncomputable def endBasepoint
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (l : J) : M :=
  (isConnected_endSource p R hR htarget l).nonempty.some

theorem endBasepoint_mem_source
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (l : J) : endBasepoint p R hR htarget l ∈ (p l).source :=
  (isConnected_endSource p R hR htarget l).nonempty.some_mem

/-- Send an old point to its original connected component and the new point
of end `l` to the component containing a chosen point of that end. -/
def componentRetraction (base : J → M) :
    Filling (M := M) (J := J) → ConnectedComponents M
  | Sum.inl q => ConnectedComponents.mk q
  | Sum.inr l => ConnectedComponents.mk (base l)

@[simp]
theorem componentRetraction_ofOriginal (base : J → M) (q : M) :
    componentRetraction base (ofOriginal q : Filling (M := M) (J := J)) =
      ConnectedComponents.mk q :=
  rfl

@[simp]
theorem componentRetraction_puncture (base : J → M) (l : J) :
    componentRetraction base (puncture l : Filling (M := M) (J := J)) =
      ConnectedComponents.mk (base l) :=
  rfl

theorem componentRetraction_filledDiskMap_eq
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (base : J → M) (hbase : ∀ l, base l ∈ (p l).source)
    (hsource : ∀ l, IsPreconnected (p l).source)
    (l : J) (z : Disk R l) :
    componentRetraction base (filledDiskMap p R l z) =
      ConnectedComponents.mk (base l) := by
  by_cases hz0 : (z : ℂ) = 0
  · simp [filledDiskMap, filledChartInverse, puncture, componentRetraction, hz0]
  · have hzTarget : (z : ℂ) ∈ (p l).target := by
      rw [htarget l]
      exact ⟨z.property, by simpa using hz0⟩
    have hzSource : (p l).symm (z : ℂ) ∈ (p l).source :=
      (p l).symm.map_source hzTarget
    have hzComponent :
        (p l).symm (z : ℂ) ∈ connectedComponent (base l) :=
      (hsource l).subset_connectedComponent (hbase l) hzSource
    have heq : ConnectedComponents.mk ((p l).symm (z : ℂ)) =
        ConnectedComponents.mk (base l) :=
      ConnectedComponents.coe_eq_coe'.2 hzComponent
    simpa [filledDiskMap, filledChartInverse, ofOriginal, componentRetraction,
      hz0] using heq

/-- The component-valued retraction is continuous for the final topology.
On every filled disk it is constant. -/
theorem continuous_componentRetraction
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (base : J → M) (hbase : ∀ l, base l ∈ (p l).source)
    (hsource : ∀ l, IsPreconnected (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    Continuous (componentRetraction base) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  apply (continuous_iff p R hR (componentRetraction base)).2
  constructor
  · simpa [Function.comp_def] using
      (ConnectedComponents.continuous_coe :
        Continuous (ConnectedComponents.mk : M → ConnectedComponents M))
  · intro l
    have heq :
        (fun z : Disk R l ↦ componentRetraction base (filledChartInverse p l z)) =
          fun _ ↦ ConnectedComponents.mk (base l) := by
      funext z
      exact componentRetraction_filledDiskMap_eq
        p R htarget base hbase hsource l z
    rw [heq]
    exact continuous_const

/-- The new point of an end and any chosen old point of that end belong to
the same connected component of the filling. -/
theorem ofOriginal_base_mem_connectedComponent_puncture
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (base : J → M) (hbase : ∀ l, base l ∈ (p l).source)
    (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ofOriginal (base l) ∈
      connectedComponent (puncture l : Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ConnectedSpace (Disk R l) :=
    Subtype.connectedSpace (Metric.isConnected_ball (hR l))
  have hconnected : IsConnected (Set.range (filledDiskMap p R l)) :=
    isConnected_range (continuous_filledChartInverse p R hR l)
  have hp : (puncture l : Filling (M := M) (J := J)) ∈
      Set.range (filledDiskMap p R l) := by
    let z : Disk R l := ⟨0, by simpa [mem_ball] using hR l⟩
    exact ⟨z, by simp [filledDiskMap, filledChartInverse, puncture, z]⟩
  have hbTarget : p l (base l) ∈ (p l).target :=
    (p l).map_source (hbase l)
  have hbBall : p l (base l) ∈ ball (0 : ℂ) (R l) := by
    rw [htarget l] at hbTarget
    exact hbTarget.1
  have hb0 : p l (base l) ≠ 0 := by
    rw [htarget l] at hbTarget
    simpa using hbTarget.2
  have hb : ofOriginal (base l) ∈ Set.range (filledDiskMap p R l) := by
    let z : Disk R l := ⟨p l (base l), hbBall⟩
    refine ⟨z, ?_⟩
    simp [filledDiskMap, filledChartInverse, ofOriginal, z, hb0,
      (p l).left_inv (hbase l)]
  exact hconnected.subset_connectedComponent hp hb

/-- Filling finitely many connected punctured ends preserves the connected
component space.  In particular it neither merges old components nor creates
new ones. -/
noncomputable def connectedComponentsHomeomorph
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (base : J → M) (hbase : ∀ l, base l ∈ (p l).source)
    (hsource : ∀ l, IsPreconnected (p l).source) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ConnectedComponents M ≃ₜ ConnectedComponents (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let oldContinuous := continuous_ofOriginal p R hR
  let retractContinuous :=
    continuous_componentRetraction p R hR htarget base hbase hsource
  let forward := oldContinuous.connectedComponentsMap
  let backward := retractContinuous.connectedComponentsLift
  refine
    { toFun := forward
      invFun := backward
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := oldContinuous.connectedComponentsMap_continuous
      continuous_invFun := retractContinuous.connectedComponentsLift_continuous }
  · intro c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    cases x with
    | inl q => rfl
    | inr l =>
        apply ConnectedComponents.coe_eq_coe'.2
        exact ofOriginal_base_mem_connectedComponent_puncture
          p R hR htarget base hbase l

/-- Exact component theorem from the punctured-disk chart hypotheses: no
separate connectedness or base-point assumptions are required. -/
noncomputable def connectedComponentsHomeomorph_of_puncturedDisks
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0}) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ConnectedComponents M ≃ₜ ConnectedComponents (Filling (M := M) (J := J)) :=
  connectedComponentsHomeomorph p R hR htarget
    (endBasepoint p R hR htarget)
    (endBasepoint_mem_source p R hR htarget)
    (fun l ↦ (isConnected_endSource p R hR htarget l).isPreconnected)

end SteklovLean.FinitePunctureConnectedComponents

section AxiomCheck

open SteklovLean.FinitePunctureConnectedComponents

/-- info: 'SteklovLean.FinitePunctureConnectedComponents.connectedComponentsHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms connectedComponentsHomeomorph

/-- info: 'SteklovLean.FinitePunctureConnectedComponents.connectedComponentsHomeomorph_of_puncturedDisks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms connectedComponentsHomeomorph_of_puncturedDisks

end AxiomCheck
