module

public import SteklovLean.ConformalAttachedLocalCharts
public import SteklovLean.ThreeFamilySmoothAtlasReversedSeam
public import SteklovLean.PhysicalBoundaryCapCountability
public import SteklovLean.TransferredOriginalMetric

@[expose] public section

/-! A genuine smooth atlas on the source-constructed physical cap attachment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SteklovLean.ConformalAttachedSmoothAtlas
open CompactOneSidedCollar PhysicalCapSeamMap
open PhysicalCapInteriorCompatibility PhysicalCapSeamSeparation
open ChartLinearCoordinates
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
  (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun p : X => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
set_option quotPrecheck false in
local notation "B" => (I).boundary X

open SelectedBoundaryCircleRims PhysicalBoundaryCapPushout FinitePhysicalBoundaryCaps
open PhysicalBoundaryCapHausdorff


include g


/-- Build the attached smooth structure from the original metric and boundary.
All covering charts and all compatibility inputs are derived in this proof.
The same attached topology has a countable basis. -/
theorem exists_smooth_atlas (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    ∃ L : ℕ,
      let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
      ∃ rim : B ≃ₜ RimFamily R,
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
        ∃ cs : ChartedSpace (ℝ × ℝ)
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := cs
          IsManifold 𝓘(ℝ,ℝ × ℝ) ∞
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          SecondCountableTopology
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          (∀ x : X, (I).IsInteriorPoint x →
            TransferredOriginalMetric.ChartDataAt I
              (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim))
              (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) x)) ∧
          ∀ l : Fin L, ∃ cart : OpenPartialHomeomorph
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim))
              (WithLp 2 (ℝ × ℝ)),
            changeCoordinates cart capCoordinates ∈ atlas (ℝ × ℝ)
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
            cart.source = range (PhysicalCapInteriorCompatibility.diskMap R rim
              (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) l) ∧
            cart.target = Metric.ball 0 (R l) ∧
            ∀ p, cart (PhysicalCapInteriorCompatibility.diskMap R rim
              (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) l p) = p.val := by
  letI : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r,F,hr,_,_,htrace,_,L,index,T,hT,H,_,_,_,rim,_,hT2,_,hOriginal,_,_,_,hSeams⟩ :=
    ConformalFiniteSourceCaps.exists_finite_source_caps e g hb a c hc
  let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
  let i : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let P := attached i (boundaryToCaps R rim)
  have hi : Topology.IsClosedEmbedding i :=
    ((I).isClosed_boundary (n := ∞) (by simp)).isClosedEmbedding_subtypeVal
  have hR : ∀ l, 0 < R l := fun _ => by dsimp [R,FlatCapFullWarping.outerRadius]; linarith
  let O := {x : X // x ∉ range i}
  have hO (x : O) := hOriginal x.val (by
    apply ((I).isInteriorPoint_iff_not_isBoundaryPoint x.val).mpr
    intro hx
    exact x.property ⟨⟨x.val,hx⟩,rfl⟩)
  classical
  choose orig origCenter origSource origSmooth origInv old oldSource oldTarget oldCenter oldRead
    origChartSource origChartTarget origChartForward origChartInverse using hO
  choose cap capSource capTarget capRead using
    (fun l => FiniteCapOpenDisks.exists_cartesian_chart R rim i hi l (hR l))
  choose Φ hΦ using hSeams
  have hCharts := fun d => (hΦ d).2.2.2.2.2.2
  choose seam hS using hCharts
  have hε (d) : R (index d)/2 < R (index d) := by linarith [hR (index d)]
  have hsD (d) (θ) : (seam d θ).source ⊆ Domain r (R (index d)/2) := by
    intro p hp
    have hh := (hS d θ).2.1 hp
    exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2,hR (index d)]⟩,mem_univ _⟩
  let seamFamily : ConnectedComponents B × ℝ → OpenPartialHomeomorph (ℝ × ℝ) P :=
    fun s => seam s.1 s.2
  have hCover : ∀ z : P, (∃ o, z ∈ (old o).source) ∨
      (∃ l, z ∈ (cap l).source) ∨ ∃ s, z ∈ (seamFamily s).target := by
    intro z
    have hh := FiniteCapChartCoverage.cover R rim i T hT H old oldCenter
      (fun l => changeCoordinates (cap l) capCoordinates)
      (fun l => by simpa only [changeCoordinates_source] using capSource l)
      (fun d θ => (seam d θ).symm) ?_ z
    · rcases hh with ho | ⟨l,hl⟩ | ⟨d,θ,hd⟩
      · exact Or.inl ho
      · exact Or.inr (Or.inl ⟨l,by simpa only [changeCoordinates_source] using hl⟩)
      · exact Or.inr (Or.inr ⟨(d,θ),hd⟩)
    · intro d θ
      let q : Domain r (R (index d)/2) :=
        ⟨(0,θ),⟨⟨by linarith,div_pos (hR (index d)) (by norm_num)⟩,mem_univ _⟩⟩
      have heq := ((hS d θ).2.2.1 q (hS d θ).1).trans ((hΦ d).1 q le_rfl)
      have htr : F ((H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val,
          ⟨0,by change (0 : ℝ) ≤ 0; exact le_rfl⟩) =
          (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val.val := by
        simpa only [zeroTime] using htrace (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val
      change (seam d θ) (0,θ) = oldInclusion i (boundaryToCaps R rim) (F (_,⟨0,_⟩)) at heq
      rw [htr] at heq
      have hz := (seam d θ).mapsTo (hS d θ).1
      rw [heq] at hz
      exact hz
  have hCompat := ThreeFamilySmoothAtlasReversedSeam.compatible
    old cap seamFamily ?_ ?_ ?_ ?_ ?_ ?_
  · let cs := ThreeFamilySmoothAtlasReversedSeam.chartedSpace old cap seamFamily hCover
    refine ⟨L,rim,hT2,cs,?_⟩
    constructor
    · exact ThreeFamilySmoothAtlasReversedSeam.isManifold
        old cap seamFamily hCover hCompat
    · letI := cs
      constructor
      · exact PhysicalBoundaryCapCountability.attached_secondCountable (H := ℝ × ℝ) i
          (boundaryToCaps R rim)
      · constructor
        · intro x hx
          have hxO : x ∉ range i := by
            rintro ⟨b,rfl⟩
            exact ((I).isInteriorPoint_iff_not_isBoundaryPoint b.val).mp hx b.property
          let o : O := ⟨x,hxO⟩
          refine ⟨orig o,old o,oldCenter o,?_,oldSource o,oldTarget o,oldRead o,
            origSmooth o,origInv o⟩
          exact ⟨Sum.inl o, by simp [ThreeFamilySmoothAtlasReversedSeam.family,
            ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
            ThreeFamilySmoothAtlas.family]⟩
        · intro l
          refine ⟨cap l,?_,capSource l,capTarget l,capRead l⟩
          exact ⟨Sum.inr (Sum.inl l), by simp [ThreeFamilySmoothAtlasReversedSeam.family,
            ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
            ThreeFamilySmoothAtlas.family]⟩
  · intro o p
    exact ConformalOriginalInteriorCharts.transfers_compatible I R rim
      (orig o) (orig p) (old o) (old p) (oldSource o) (oldTarget o) (oldRead o)
      (oldSource p) (oldRead p) (origInv o) (origSmooth p)
  · intro l m
    by_cases hl : l = m
    · subst m
      exact cartesian_transition R rim i l (cap l) (cap l) (capSource l) (capRead l) (capRead l)
    · apply ThreeFamilySmoothAtlas.contDiffOn_of_disjoint
      rw [capSource l,capSource m]
      exact disjoint_disks R rim i hi.injective hl
  · rintro ⟨d,θ⟩ ⟨d',θ'⟩
    by_cases hd : d = d'
    · subst d'
      exact ((hS d θ).2.2.2.2.2.2.1 (seam d θ') (hsD d θ')
        (hS d θ').2.2.1).1
    · have hsep := (hΦ d).2.2.2.1 d' (R (index d')/2) (hε d') (Φ d')
        (hΦ d').1 (hΦ d').2.1 hd
      apply ThreeFamilySmoothAtlas.contDiffOn_of_disjoint (seam d θ).symm (seam d' θ').symm
      exact hsep.mono (target_subset_range (Φ d) (seam d θ) (hsD d θ) (hS d θ).2.2.1)
        (target_subset_range (Φ d') (seam d' θ') (hsD d' θ') (hS d' θ').2.2.1)
  · intro o l
    rw [oldSource o,capSource l]
    exact (disjoint_old_disk R rim i hi.injective l).mono_left (image_subset_range _ _)
  · rintro o ⟨d,θ⟩
    exact (hS d θ).2.2.2.2.1 (orig o) (origSource o) (origSmooth o) (origInv o)
      (old o) (oldSource o) (oldRead o)
  · rintro l ⟨d,θ⟩
    by_cases hl : index d = l
    · subst l
      exact (hS d θ).2.2.2.2.2.1 (cap (index d)) (capSource (index d)) (capRead (index d))
    · let Cn : ℝ × ℝ → X := fun q =>
        F ((H d ((T d/(2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
          ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
      have hsep := disjoint_seam_other_disk R rim i hi.injective (index d) l hl
        (hR (index d)) (hε d) (Φ d) Cn ?_ (hΦ d).2.1
      · have hh : Disjoint (seam d θ).target (cap l).source := by
          rw [capSource l]
          exact hsep.mono_left (target_subset_range (Φ d) (seam d θ) (hsD d θ) (hS d θ).2.2.1)
        exact ⟨ThreeFamilySmoothAtlas.contDiffOn_of_disjoint (seam d θ).symm (cap l) hh,
          ThreeFamilySmoothAtlas.contDiffOn_of_disjoint (cap l) (seam d θ).symm hh.symm⟩
      · intro q ht
        simpa only [Cn,min_eq_left ht] using (hΦ d).1 q ht
end SteklovLean.ConformalAttachedSmoothAtlas

/-- info: 'SteklovLean.ConformalAttachedSmoothAtlas.exists_smooth_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedSmoothAtlas.exists_smooth_atlas
