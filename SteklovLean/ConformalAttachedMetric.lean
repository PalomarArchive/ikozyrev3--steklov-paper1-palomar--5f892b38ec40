module

public import SteklovLean.PhysicalSeamOriginalInclusion
public import SteklovLean.TransferredOriginalInclusion
public import SteklovLean.DenseMetricPullback
public import SteklovLean.BoundaryConstantNeighborhood
public import SteklovLean.ConformalAttachedSmoothAtlas
public import SteklovLean.PhysicalSeamOldMetricOverlap
public import SteklovLean.PhysicalSeamCapMetricOverlap
public import SteklovLean.SeamSeamMetricOverlap
public import SteklovLean.SmoothMetricOpenCover
public import SteklovLean.ConformalAttachedLocalCharts
public import SteklovLean.ThreeFamilySmoothAtlasReversedSeam
public import SteklovLean.HuberH3ReversedSeamAtlasOrientation
public import SteklovLean.PhysicalBoundaryCapCountability
public import SteklovLean.TransferredOriginalMetric

@[expose] public section

/-! A genuine smooth atlas on the source-constructed physical cap attachment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SteklovLean.ConformalAttachedMetric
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


/-- Construct a global metric on the physical attachment from the original
arbitrary smooth metric. The actual original inclusion is smooth and pulls
this metric back to the original metric everywhere, including the original
boundary. Exact local transferred-chart agreement is also retained. -/
theorem exists_metric_with_selected_chart_readings (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    ∃ L : ℕ,
      let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
      ∃ rim : B ≃ₜ RimFamily R,
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
        ∃ cs : ChartedSpace (ℝ × ℝ)
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := cs
          ∃ mi : IsManifold 𝓘(ℝ,ℝ × ℝ) ∞
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := mi
          SecondCountableTopology
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ × ℝ) ∞ (ℝ × ℝ)
            (TangentSpace 𝓘(ℝ,ℝ × ℝ) :
              attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) → Type),
          ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          (∀ x : X, SmoothRiemannianMetricPullback.metricPullbackInner G
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) x = g.inner x) ∧
          (∀ x : X, (I).IsInteriorPoint x →
            ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
            ∃ old : OpenPartialHomeomorph
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
              x ∈ orig.source ∧ orig.source ⊆ (I).interior X ∧
              old ∈ atlas (ℝ × ℝ) _ ∧
              old.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) '' orig.source ∧ old.target = orig.target ∧
              (∀ y ∈ orig.source, old (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) y) = orig y) ∧
              ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
              ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
              (∀ z ∈ old.source, G.inner z = TransferredOriginalMetric.localInner I orig old g z)) ∧
          (∀ x : X, (I).IsInteriorPoint x →
            ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
            ∃ old : OpenPartialHomeomorph
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
              old ∈ atlas (ℝ × ℝ) _ ∧
              old.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) '' orig.source ∧
              old.target = orig.target ∧
              (∀ y ∈ orig.source, old (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) y) = orig y) ∧
              orig.source = (extChartAt I x).source ∩
                (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
              orig.target = (ConformalOriginalInteriorCharts.planeCoordinates).symm ⁻¹'
                interior (extChartAt I x).target ∧
              (orig : X → ℝ × ℝ) =
                ConformalOriginalInteriorCharts.planeCoordinates ∘ extChartAt I x ∧
              (orig.symm : ℝ × ℝ → X) =
                (extChartAt I x).symm ∘ (ConformalOriginalInteriorCharts.planeCoordinates).symm) ∧
          ∃ origFamily : {x : X // x ∉ range
              (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))} → OpenPartialHomeomorph X (ℝ × ℝ),
          ∃ oldFamily : {x : X // x ∉ range
              (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))} →
              OpenPartialHomeomorph
                (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim))
                (ℝ × ℝ),
            (∀ o, oldFamily o ∈ atlas (ℝ × ℝ) _ ∧
              (oldFamily o).source = oldInclusion
                (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) ''
                (origFamily o).source ∧
              (oldFamily o).target = (origFamily o).target ∧
              (∀ y ∈ (origFamily o).source,
                oldFamily o (oldInclusion
                  (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) y) =
                  origFamily o y) ∧
              (origFamily o).source = (extChartAt I o.1).source ∩
                (extChartAt I o.1) ⁻¹' interior (extChartAt I o.1).target ∧
              (origFamily o).target = (ConformalOriginalInteriorCharts.planeCoordinates).symm ⁻¹'
                interior (extChartAt I o.1).target ∧
              (origFamily o : X → ℝ × ℝ) =
                ConformalOriginalInteriorCharts.planeCoordinates ∘ extChartAt I o.1 ∧
              ((origFamily o).symm : ℝ × ℝ → X) =
                (extChartAt I o.1).symm ∘
                  (ConformalOriginalInteriorCharts.planeCoordinates).symm) ∧
            (∀ o p, ContDiffOn ℝ ∞ ((oldFamily o).symm.trans (oldFamily p))
              ((oldFamily o).symm.trans (oldFamily p)).source) ∧
            ∃ capFamily : Fin L → OpenPartialHomeomorph
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim))
              (WithLp 2 (ℝ × ℝ)),
            ∃ seamFamily : ConnectedComponents B × ℝ → OpenPartialHomeomorph
              (ℝ × ℝ)
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
              ∃ hCover : ∀ z : attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                  (boundaryToCaps R rim),
                (∃ o, z ∈ (oldFamily o).source) ∨
                (∃ l, z ∈ (capFamily l).source) ∨
                ∃ s, z ∈ (seamFamily s).target,
              (∀ i j, ContDiffOn ℝ ∞
                ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily i).symm.trans
                  (ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily j))
                ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily i).symm.trans
                  (ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily j)).source) ∧
              (∀ {l m : Fin L}, l ≠ m →
                Disjoint (capFamily l).source (capFamily m).source) ∧
              (∀ o l, Disjoint (oldFamily o).source (capFamily l).source) ∧
              (∀ s t y, y ∈
                ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                  (.inr (.inr s))).symm.trans
                    (ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                      (.inr (.inr t)))).source →
                SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant
                  (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
                  (fderiv ℝ (fun x : ℝ × ℝ =>
                    ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                      (.inr (.inr t))
                      ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                        (.inr (.inr s))).symm x)) y).toLinearMap = 1) ∧
              (∀ l s y, y ∈
                ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                  (.inr (.inl l))).symm.trans
                    (ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                      (.inr (.inr s)))).source →
                DifferentiableAt ℝ (fun x : ℝ × ℝ =>
                  ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                    (.inr (.inr s))
                    ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                      (.inr (.inl l))).symm x)) y ∧
                0 < SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant
                  (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
                  (fderiv ℝ (fun x : ℝ × ℝ =>
                    ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                      (.inr (.inr s))
                  ((ThreeFamilySmoothAtlasReversedSeam.family oldFamily capFamily seamFamily
                        (.inr (.inl l))).symm x)) y).toLinearMap) ∧
              (∃ sourceRadius : ℝ, 0 < sourceRadius ∧
            ∃ sourceCollar : B × OldTime → X,
            ∃ sourcePeriod : ConnectedComponents B → ℝ,
              (∀ d, 0 < sourcePeriod d) ∧
              ∃ sourceCircle : ∀ d, AddCircle (sourcePeriod d) ≃ₜ
                  connectedComponent (representative d),
                (∀ d : ConnectedComponents B, ∀ t : ℝ,
                  (sourceCircle d (t : AddCircle (sourcePeriod d))).val =
                    (RiemannianDirectionFlow.trajectory e g hb
                      (⟨representative d, ⟨1, Or.inl rfl⟩⟩ :
                        FiberBundleCore.TotalSpace (RiemannianBoundaryUnitCover.core e g)) t).proj) ∧
                letI : RiemannianBundle (fun p : X => TangentSpace I p) :=
                  ⟨g.toRiemannianMetric⟩
                let Cjoint (d : ConnectedComponents B) : ℝ × ℝ → X := fun q =>
                  sourceCollar
                    ((sourceCircle d (q.2 : AddCircle (sourcePeriod d))).val,
                      ⟨min q.1 0, by
                        change min q.1 (0 : ℝ) ≤ 0
                        exact min_le_right _ _⟩)
                let Cscaled (d : ConnectedComponents B) : ℝ × ℝ → X := fun q =>
                  sourceCollar
                    ((sourceCircle d
                      ((ConformalNormalizedWarping.scale (sourcePeriod d) * q.2 : ℝ) :
                        AddCircle (sourcePeriod d))).val,
                      ⟨min q.1 0, by
                        change min q.1 (0 : ℝ) ≤ 0
                        exact min_le_right _ _⟩)
                (∀ d : ConnectedComponents B, ∀ s : ℝ,
                  ∃ Q : ConformalNormalPatchData.Data e
                      (extChartAt I ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val)
                        ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val))
                      ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val),
                    (sourceCircle d (s : AddCircle (sourcePeriod d))).val ∈
                      ConformalNormalPatchDomain.domain e Q ∧
                    sourceCollar =ᶠ[𝓝 ((sourceCircle d (s : AddCircle (sourcePeriod d))).val, zeroTime)]
                      ConformalIntrinsicFermiPatch.patch e
                        (extChartAt I ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val)
                          ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val))
                        ((sourceCircle d (s : AddCircle (sourcePeriod d))).val.val) Q.F ∧
                    ∃ δ : ℝ, 0 < δ ∧ ∃ Jn : X → ℝ × ℝ,
                      ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn
                        (Cjoint d '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
                      (Cjoint d '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
                        𝓝 (sourceCircle d (s : AddCircle (sourcePeriod d))).val.val) ∧
                      ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ Jn
                        (sourceCircle d (s : AddCircle (sourcePeriod d))).val.val ∧
                      (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), Jn (Cjoint d q) = q) ∧
                      (∀ y ∈ Cjoint d '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
                        Jn y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ Cjoint d (Jn y) = y)) ∧
                (∀ d : ConnectedComponents B, ∀ θ : ℝ, ∀ q : ℝ × ℝ,
                  q ∈ (seamFamily (d,θ)).source → ∀ hq₁ : q.1 ≤ 0,
                  seamFamily (d,θ) q =
                    oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                      (boundaryToCaps R rim)
                      (sourceCollar
                          ((sourceCircle d
                            ((ConformalNormalizedWarping.scale (sourcePeriod d) * q.2 : ℝ) :
                              AddCircle (sourcePeriod d))).val,
                            ⟨q.1,hq₁⟩))) ∧
                (∀ d : ConnectedComponents B, ∀ θ : ℝ, ∀ q : ℝ × ℝ,
                  q ∈ (seamFamily (d,θ)).source → 0 < q.1 →
                    ∃ l, seamFamily (d,θ) q ∈ (capFamily l).source) ∧
                (∀ d : ConnectedComponents B, ∀ θ : ℝ,
                  ∃ Jn : X → ℝ × ℝ,
                    let D := (seamFamily (d,θ)).source ∩
                      (Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ));
                    (ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn (Cscaled d '' D) ∧
                    (∀ q ∈ D, Jn (Cscaled d q) = q) ∧
                    ∀ y ∈ Cscaled d '' D,
                      Cscaled d (Jn y) = y ∧ Jn y ∈ D) ∧
                    ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ (Cscaled d) D) ∧
                (∀ d : ConnectedComponents B, ∃ collarWidth : ℝ, 0 < collarWidth ∧
                  ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
                    (Cscaled d)
                    (Ioc (-collarWidth) 0 ×ˢ (Set.univ : Set ℝ))) ∧
                (∀ d : ConnectedComponents B, ∃ metricWidth : ℝ, 0 < metricWidth ∧
                  ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧
                    (∀ u ∈ Icc (-metricWidth) 0, ∀ θ, 0 < χ (u,θ)) ∧
                    ∀ p ∈ Icc (-metricWidth) 0 ×ˢ (Set.univ : Set ℝ),
                      ∀ v w : ℝ × ℝ,
                        g.inner (Cscaled d p)
                          (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cscaled d)
                            (Iic 0 ×ˢ univ) p v)
                          (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cscaled d)
                            (Iic 0 ×ˢ univ) p w) =
                          v.1*w.1 + (χ p)^2*v.2*w.2) ∧
                (∀ d : ConnectedComponents B, ∀ θ : ℝ,
                  IsPreconnected (seamFamily (d,θ)).source ∧
                  IsPreconnected ((seamFamily (d,θ)).source ∩
                    (Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) ∧
                  UniqueDiffOn ℝ ((seamFamily (d,θ)).source ∩
                    (Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) ∧
                  (∀ q ∈ (seamFamily (d,θ)).source,
                    Cscaled d q ∈
                      (extChartAt I
                        ((sourceCircle d
                          ((ConformalNormalizedWarping.scale (sourcePeriod d) * θ : ℝ) :
                            AddCircle (sourcePeriod d))).val.val)).source) ∧
              (∃ seamWidth : ℝ, 0 < seamWidth ∧
                ∀ q ∈ (seamFamily (d,θ)).source, q.1 ≤ 0 →
                  q ∈ Ioc (-seamWidth) 0 ×ˢ (Set.univ : Set ℝ)) ∧
              (0,θ) ∈ (seamFamily (d,θ)).source)) ∧
            cs = ThreeFamilySmoothAtlasReversedSeam.chartedSpace
              oldFamily capFamily seamFamily hCover := by
  letI : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r,F,hr,_,hFinj,htrace,_,L,index,T,hT,H,hTrajectory,hGerms,hdata,rim,_,hT2,_,hOriginal,_,_,_,hSeams⟩ :=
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
  · let cover := ThreeFamilySmoothAtlasReversedSeam.covers old cap seamFamily hCover
    let cs := ThreeFamilySmoothAtlasReversedSeam.chartedSpace old cap seamFamily hCover
    letI := cs
    letI : IsManifold 𝓘(ℝ,ℝ × ℝ) ∞ P :=
      ThreeFamilySmoothAtlasReversedSeam.isManifold old cap seamFamily hCover hCompat
    letI := PhysicalBoundaryLocallyPathConnected.actualBoundary_lpc (M := X) e
    have hOldAtlas (o) : old o ∈ atlas (ℝ × ℝ) P := by
      refine ⟨Sum.inl o, ?_⟩
      simp [ThreeFamilySmoothAtlasReversedSeam.family,
        ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
        ThreeFamilySmoothAtlas.family]
    have hCapAtlas (l) : changeCoordinates (cap l) capCoordinates ∈ atlas (ℝ × ℝ) P :=
      ⟨Sum.inr (Sum.inl l), by simp [ThreeFamilySmoothAtlasReversedSeam.family,
        ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
        ThreeFamilySmoothAtlas.family]⟩
    have hSeamAtlasReversed (d) (θ) :
        changeCoordinates (seam d θ).symm
          ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate ∈ atlas (ℝ × ℝ) P := by
      refine ⟨Sum.inr (Sum.inr (d,θ)), ?_⟩
      rfl
    have hSeamAtlasMax (d) (θ) :
        (seam d θ).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ × ℝ) ∞ P :=
      SeamMetricChartRestriction.changeCoordinates_mem_maximalAtlas (seam d θ).symm
        ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate
        (hSeamAtlasReversed d θ)
    let Cn (d : ConnectedComponents B) : ℝ × ℝ → X := fun q =>
      F ((H d ((T d/(2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
        ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
    let Cscaled (d : ConnectedComponents B) : ℝ × ℝ → X := Cn d
    have hcoef (d : ConnectedComponents B) :
        ∃ δ : ℝ, ∃ hδ : 0 < δ, ∃ χ : ℝ × ℝ → ℝ,
          ContDiff ℝ ∞ χ ∧ (∀ u θ, χ (u,θ+2*Real.pi) = χ (u,θ)) ∧
          (∀ u ∈ Icc (-δ) 0, ∀ θ, χ (u,θ) ≠ 0) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < χ (u,θ)) ∧
          ∀ p ∈ Icc (-δ) 0 ×ˢ (univ : Set ℝ), ∀ v w : ℝ × ℝ,
            g.inner (Cn d p)
              (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cn d) (Iic 0 ×ˢ univ) p v)
              (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cn d) (Iic 0 ×ˢ univ) p w) =
              v.1*w.1 + (χ p)^2*v.2*w.2 := by
      obtain ⟨_,_,_,ρ,hρ,_,_,_,hposA,_,_,δ,hδ,hδρ,χ,hχ,_,hχpos,_,hper,hsq,_,_,_,hmetric⟩ := hdata d
      have hold : ∀ u ∈ Icc (-δ) 0, ∀ θ, χ (u,θ) ≠ 0 := by
        intro u hu θ
        have hs := hsq (u,θ) ⟨hu,mem_univ _⟩
        have hA := hposA (u,ConformalNormalizedWarping.scale (T d)*θ)
          ⟨⟨by linarith [hu.1],hu.2⟩,mem_univ _⟩
        have hh : 0 < (χ (u,θ))^2 := by
          rw [hs]
          exact mul_pos (sq_pos_of_pos (ConformalNormalizedWarping.scale_pos (hT d))) hA
        exact fun hz => by rw [hz] at hh; norm_num at hh
      refine ⟨δ,hδ,χ,hχ,hper,hold,?_,?_⟩
      · intro u hu θ
        exact hχpos u θ hu.1 (by linarith [hu.2])
      · intro p hp v w
        exact (hmetric p hp v w).1
    choose δ hδ χ hχ hper hold hnew hGauss using hcoef
    let S := ConnectedComponents B × ℝ
    let σ (s : S) := (seam s.1 s.2).restrOpen (FlatCapFullFermiMetric.strip (δ s.1) c)
      (FlatCapFullFermiMetric.strip_open (δ s.1) c)
    have hσD (s : S) : (σ s).source ⊆ Domain r (R (index s.1)/2) :=
      fun _ hp => hsD s.1 s.2 hp.1
    have hσU (s : S) : (σ s).source ⊆ FlatCapFullFermiMetric.strip (δ s.1) c :=
      fun _ hp => hp.2
    have hσRead (s : S) (q : Domain r (R (index s.1)/2)) (hq : q.val ∈ (σ s).source) :
        σ s q.val = Φ s.1 q := (hS s.1 s.2).2.2.1 q hq.1
    have hσAtlas (s : S) : (σ s).symm ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ × ℝ) ∞ P :=
      SeamMetricChartRestriction.restriction_mem_maximalAtlas_of_max
        (seam s.1 s.2) (δ s.1) c (hSeamAtlasMax s.1 s.2)
    have hσCenter (s : S) : (0,s.2) ∈ (σ s).source :=
      ⟨(hS s.1 s.2).1,FlatCapFullFermiMetric.seam_mem_strip (hδ s.1) hc s.2⟩
    have hσOld (s : S) (q : Domain r (R (index s.1)/2)) (hq : q.val ∈ (σ s).source)
        (ht : q.val.1 ≤ 0) :
        σ s q.val = oldInclusion i (boundaryToCaps R rim) (Cn s.1 q.val) := by
      have hh := (hσRead s q hq).trans ((hΦ s.1).1 q ht)
      simpa only [Cn,min_eq_left ht] using hh
    have hσCap (s : S) (q : Domain r (R (index s.1)/2)) (hq : q.val ∈ (σ s).source)
        (ht : 0 ≤ q.val.1) :
        σ s q.val = capInclusion i (boundaryToCaps R rim)
          ⟨index s.1,capPoint (R (index s.1)) r (R (index s.1)/2) (hR (index s.1)) (hε s.1) q⟩ :=
      (hσRead s q hq).trans ((hΦ s.1).2.1 q ht)
    have hCoverMetric : ∀ z : P, (∃ o, z ∈ (old o).source) ∨
        (∃ l, z ∈ (cap l).source) ∨ ∃ s : S, z ∈ (σ s).target := by
      intro z
      have hh := FiniteCapChartCoverage.cover R rim i T hT H old oldCenter
        (fun l => changeCoordinates (cap l) capCoordinates)
        (fun l => by simpa only [changeCoordinates_source] using capSource l)
        (fun d θ => (σ (d,θ)).symm) ?_ z
      · rcases hh with ho | ⟨l,hl⟩ | ⟨d,θ,hd⟩
        · exact Or.inl ho
        · exact Or.inr (Or.inl ⟨l,by simpa only [changeCoordinates_source] using hl⟩)
        · exact Or.inr (Or.inr ⟨(d,θ),hd⟩)
      · intro d θ
        let q : Domain r (R (index d)/2) :=
          ⟨(0,θ),⟨⟨by linarith,div_pos (hR (index d)) (by norm_num)⟩,mem_univ _⟩⟩
        have heq := hσOld (d,θ) q (hσCenter (d,θ)) le_rfl
        have htr : Cn d (0,θ) = (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val.val := by
          simpa only [Cn,min_self,zeroTime] using
            htrace (H d ((T d/(2*Real.pi)*θ : ℝ) : AddCircle (T d))).val
        change σ (d,θ) (0,θ) = oldInclusion i (boundaryToCaps R rim) (Cn d (0,θ)) at heq
        rw [htr] at heq
        have hz := (σ (d,θ)).mapsTo (hσCenter (d,θ))
        rw [heq] at hz
        exact hz
    let U : O ⊕ Fin L ⊕ S → Set P
      | .inl o => (old o).source
      | .inr (.inl l) => (cap l).source
      | .inr (.inr s) => (σ s).target
    let b : O ⊕ Fin L ⊕ S → ∀ z : P,
        TangentSpace 𝓘(ℝ,ℝ × ℝ) z →L[ℝ] TangentSpace 𝓘(ℝ,ℝ × ℝ) z →L[ℝ] ℝ
      | .inl o => TransferredOriginalMetric.localInner I (orig o) (old o) g
      | .inr (.inl l) => TransferredCapMetric.inner c hc (cap l)
          (χ (index.symm l)) (hχ _) (hper _) (hnew _)
      | .inr (.inr s) => TransferredSeamMetric.inner (δ s.1) c (hδ _) hc (σ s)
          (χ s.1) (hχ _) (hold _) (hnew _)
    have hcover : ∀ z, ∃ j, z ∈ U j := by
      intro z
      rcases hCoverMetric z with ⟨o,ho⟩ | ⟨l,hl⟩ | ⟨s,hs⟩
      · exact ⟨.inl o,ho⟩
      · exact ⟨.inr (.inl l),hl⟩
      · exact ⟨.inr (.inr s),hs⟩
    have hopen : ∀ j, IsOpen (U j) := by
      rintro (o | l | s)
      · exact (old o).open_source
      · exact (cap l).open_source
      · exact (σ s).open_target
    have hprops : ∀ j,
        ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ × ℝ).prod 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)) ∞
          (fun z => TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) z (b j z)) (U j) ∧
        ∀ z ∈ U j, (∀ v w, b j z v w = b j z w v) ∧
          (∀ v, v ≠ 0 → 0 < b j z v v) ∧
          Bornology.IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ,ℝ × ℝ) z | b j z v v < 1} := by
      rintro (o | l | s)
      · exact ⟨TransferredOriginalMetric.localInner_smooth I (orig o) (old o)
          (oldTarget o) (hOldAtlas o) (origInv o) g,
          fun z hz => ⟨TransferredOriginalMetric.localInner_symm I (orig o) (old o) g z,
            TransferredOriginalMetric.localInner_pos I (orig o) (old o) (oldTarget o)
              (hOldAtlas o) (origSmooth o) (origInv o) g hz,
            TransferredOriginalMetric.localInner_bounded I (orig o) (old o) (oldTarget o)
              (hOldAtlas o) (origSmooth o) (origInv o) g hz⟩⟩
      · exact TransferredCapMetric.properties c hc (cap l) (capTarget l) (hCapAtlas l)
          (χ (index.symm l)) (hχ _) (hper _) (hnew _)
      · exact TransferredSeamMetric.properties (δ s.1) c (hδ _) hc (σ s) (hσU s) (hσAtlas s)
          (χ s.1) (hχ _) (hold _) (hnew _)
    have hOC (o) (l) : Disjoint (old o).source (cap l).source := by
      rw [oldSource o,capSource l]
      exact (disjoint_old_disk R rim i hi.injective l).mono_left (image_subset_range _ _)
    have hOS (o) (s : S) (z : P) (hzO : z ∈ (old o).source) (hzS : z ∈ (σ s).target) :
        b (.inl o) z = b (.inr (.inr s)) z := by
      apply Eq.symm
      apply PhysicalSeamOldMetricOverlap.agree R rim i hi.injective (index s.1) (hR (index s.1)) (hε s.1)
        (σ s) (hσD s) (Cn s.1) (hσOld s) (hσCap s)
        (orig o) (origSource o) (old o) (oldSource o) (oldRead o)
        I g (δ s.1) c (hδ _) hc (hσU s) (hσAtlas s) ?_
        (χ s.1) (hχ _) (hold _) (hnew _) ?_ hzS hzO
      · obtain ⟨J,hJ⟩ := (hS s.1 s.2).2.2.2.1
        exact hJ.1.mono (fun p hp => ⟨hp.1.1,hp.2⟩)
      · intro p hp ht v w
        exact hGauss s.1 p ⟨⟨(hσU s hp).1.1.le,ht⟩,mem_univ _⟩ v w
    have hCS (l) (s : S) (z : P) (hzC : z ∈ (cap l).source) (hzS : z ∈ (σ s).target) :
        b (.inr (.inl l)) z = b (.inr (.inr s)) z := by
      by_cases hl : index s.1 = l
      · subst l
        have hh := PhysicalSeamCapMetricOverlap.agree R rim i hi.injective (index s.1) (hR (index s.1)) (hε s.1)
          (σ s) (hσD s) (Cn s.1) (hσOld s) (hσCap s)
          (cap (index s.1)) (capSource _) (capRead _)
          (δ s.1) c (hδ _) hc rfl (hσU s) (hσAtlas s) (capTarget _) (hCapAtlas _)
          (χ s.1) (hχ _) (hper _) (hold _) (hnew _) hzS hzC
        simpa only [b,index.symm_apply_apply] using hh.symm
      · have hsep := disjoint_seam_other_disk R rim i hi.injective (index s.1) l hl
          (hR (index s.1)) (hε s.1) (Φ s.1) (Cn s.1) ?_ (hΦ s.1).2.1
        · have hzR := target_subset_range (Φ s.1) (σ s) (hσD s) (hσRead s) hzS
          exact False.elim (disjoint_left.mp hsep hzR (by rw [← capSource l]; exact hzC))
        · intro q ht
          simpa only [Cn,min_eq_left ht] using (hΦ s.1).1 q ht
    have hSS (s t : S) (z : P) (hzS : z ∈ (σ s).target) (hzT : z ∈ (σ t).target) :
        b (.inr (.inr s)) z = b (.inr (.inr t)) z := by
      rcases s with ⟨d,θ⟩
      rcases t with ⟨d',θ'⟩
      by_cases hd : d = d'
      · subst d'
        apply SeamSeamMetricOverlap.agree (Φ d) ?_ (σ (d,θ)) (σ (d,θ'))
          (hσD _) (hσD _) (hσRead _) (hσRead _)
          (δ d) (δ d) c (hδ _) (hδ _) hc (hσU _) (hσU _) (hσAtlas _) (hσAtlas _)
          (χ d) (hχ _) (hper _) (hold _) (hold _) (hnew _) hzS hzT
        exact PhysicalCapSeamFibers.seam_map_fiber_of_rim index T hT H R hR i rim d
          hi.injective (hε d) hFinj (Φ d) (hΦ d).1 (hΦ d).2.1
      · have hsep := (hΦ d).2.2.2.1 d' (R (index d')/2) (hε d') (Φ d')
          (hΦ d').1 (hΦ d').2.1 hd
        exact False.elim (disjoint_left.mp hsep
          (target_subset_range (Φ d) (σ (d,θ)) (hσD _) (hσRead _) hzS)
          (target_subset_range (Φ d') (σ (d',θ')) (hσD _) (hσRead _) hzT))
    have hagree : ∀ j k z, z ∈ U j → z ∈ U k → b j z = b k z := by
      rintro (o | l | s) (p | m | t) z hzj hzk
      · exact TransferredOriginalMetric.localInner_agree I
          (oldInclusion i (boundaryToCaps R rim)) (orig o) (old o)
          (oldSource o) (oldTarget o) (oldRead o) g
          (oldInclusion_injective i _ (boundaryToCaps_injective R rim))
          (orig p) (old p) (oldSource p) (oldTarget p) (oldRead p) hzj hzk
      · exact False.elim (disjoint_left.mp (hOC o m) hzj hzk)
      · exact hOS o t z hzj hzk
      · exact False.elim (disjoint_left.mp (hOC p l) hzk hzj)
      · by_cases h : l = m
        · subst m; rfl
        · have hsep := disjoint_disks R rim i hi.injective h
          rw [← capSource l,← capSource m] at hsep
          exact False.elim (disjoint_left.mp hsep hzj hzk)
      · exact hCS l t z hzj hzk
      · exact (hOS p s z hzk hzj).symm
      · exact (hCS m s z hzk hzj).symm
      · exact hSS s t z hzj hzk
    let G := SmoothMetricOpenCover.metric 𝓘(ℝ,ℝ × ℝ) U hcover b hagree hopen
      (fun j z hz => ((hprops j).2 z hz).1)
      (fun j z hz => ((hprops j).2 z hz).2.1)
      (fun j z hz => ((hprops j).2 z hz).2.2)
      (fun j => (hprops j).1)
    have hSmooth : ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞ (oldInclusion i (boundaryToCaps R rim)) := by
      intro x
      rcases hCoverMetric (oldInclusion i (boundaryToCaps R rim) x) with ⟨o,ho⟩ | ⟨l,hl⟩ | ⟨s,hs⟩
      · rw [oldSource o] at ho
        obtain ⟨y,hy,hyx⟩ := ho
        have hyx' := oldInclusion_injective i _ (boundaryToCaps_injective R rim) hyx
        subst y
        exact TransferredOriginalInclusion.smooth_at I (oldInclusion i (boundaryToCaps R rim))
          (orig o) (old o) (oldSource o) (oldRead o) (hOldAtlas o) (origSmooth o) hy
      · have hsep := disjoint_old_disk R rim i hi.injective l
        exact False.elim (disjoint_left.mp hsep ⟨x,rfl⟩ (by rw [← capSource l]; exact hl))
      · obtain ⟨J,hJ⟩ := (hS s.1 s.2).2.2.2.1
        apply PhysicalSeamOriginalInclusion.smooth_at R rim i hi.injective (index s.1)
          (hR (index s.1)) (hε s.1) (σ s) (hσD s) (Cn s.1) (hσOld s) (hσCap s)
          I (hσAtlas s) J ?_ ?_ hs
        · apply hJ.2.1.mono
          rintro y ⟨p,hp,rfl⟩
          exact ⟨p,⟨hp.1.1,hp.2⟩,rfl⟩
        · intro p hp
          exact hJ.2.2.1 p ⟨hp.1.1,hp.2⟩
    have hPullbackInterior : ∀ x ∈ (I).interior X,
        SmoothRiemannianMetricPullback.metricPullbackInner G
          (oldInclusion i (boundaryToCaps R rim)) x = g.inner x := by
      intro x hx
      have hxO : x ∉ range i := by
        rintro ⟨b,rfl⟩
        exact ((I).isInteriorPoint_iff_not_isBoundaryPoint b.val).mp hx b.property
      let o : O := ⟨x,hxO⟩
      apply TransferredOriginalInclusion.pullback_at I (oldInclusion i (boundaryToCaps R rim))
        (orig o) (old o) (oldSource o) (oldTarget o) (oldRead o)
        (hOldAtlas o) (origSmooth o) (origInv o) g G ?_ (origCenter o)
      intro z hz
      exact SmoothMetricOpenCover.inner_eq 𝓘(ℝ,ℝ × ℝ) U hcover b hagree (.inl o) z hz
    let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : X => TangentSpace I x) :=
      ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
    have hdense := BoundaryConstantNeighborhood.dense_interior (M := X) I basis.addHaar basis
    have hPullback := DenseMetricPullback.eq_of_dense I 𝓘(ℝ,ℝ × ℝ) g G
      (oldInclusion i (boundaryToCaps R rim)) hSmooth ((I).interior X) hdense hPullbackInterior
    refine ⟨L,rim,hT2,cs,inferInstance,?_,G,hSmooth,hPullback,?_,?_,?_⟩
    · exact PhysicalBoundaryCapCountability.attached_secondCountable (H := ℝ × ℝ) i
        (boundaryToCaps R rim)
    · intro x hx
      have hxO : x ∉ range i := by
        rintro ⟨b,rfl⟩
        exact ((I).isInteriorPoint_iff_not_isBoundaryPoint b.val).mp hx b.property
      let o : O := ⟨x,hxO⟩
      refine ⟨orig o,old o,origCenter o,?_,hOldAtlas o,oldSource o,oldTarget o,oldRead o,
        origSmooth o,origInv o,?_⟩
      · intro y hy
        apply ((I).isInteriorPoint_iff_not_isBoundaryPoint y).mpr
        intro hboundary
        exact (origSource o hy) ⟨⟨y,hboundary⟩,rfl⟩
      · intro z hz
        exact SmoothMetricOpenCover.inner_eq 𝓘(ℝ,ℝ × ℝ) U hcover b hagree (.inl o) z hz
    · intro x hx
      have hxO : x ∉ range i := by
        rintro ⟨b,rfl⟩
        exact ((I).isInteriorPoint_iff_not_isBoundaryPoint b.val).mp hx b.property
      let o : O := ⟨x,hxO⟩
      refine ⟨orig o,old o,hOldAtlas o,oldSource o,oldTarget o,oldRead o,?_,?_,?_,?_⟩
      · simpa [o] using origChartSource o
      · simpa [o] using origChartTarget o
      · simpa [o] using origChartForward o
      · simpa [o] using origChartInverse o
    · refine ⟨orig,old,?_,?_⟩
      · intro o
        exact ⟨hOldAtlas o,oldSource o,oldTarget o,oldRead o,
          origChartSource o,origChartTarget o,origChartForward o,origChartInverse o⟩
      · refine ⟨?_,?_⟩
        · intro o p
          exact ConformalOriginalInteriorCharts.transfers_compatible I R rim
            (orig o) (orig p) (old o) (old p) (oldSource o) (oldTarget o) (oldRead o)
            (oldSource p) (oldRead p) (origInv o) (origSmooth p)
        · refine ⟨cap,seamFamily,hCover,?_,?_,?_,?_,?_,?_,rfl⟩
          · exact hCompat
          · intro l m hl
            rw [capSource l,capSource m]
            exact disjoint_disks R rim i hi.injective hl
          · exact hOC
          · intro s t y hy
            rcases s with ⟨d,θ⟩
            rcases t with ⟨d',θ'⟩
            by_cases hdd : d = d'
            · subst d'
              have hfiber : ∀ p q : Domain r (R (index d) / 2),
                  Φ d p = Φ d q → p.val.1 = q.val.1 ∧
                    (p.val.2 : AddCircle (2 * Real.pi)) = q.val.2 := by
                exact PhysicalCapSeamFibers.seam_map_fiber_of_rim index T hT H R hR i rim d
                  hi.injective (hε d) hFinj (Φ d) (hΦ d).1 (hΦ d).2.1
              have hy' : y ∈ ((ChartLinearCoordinates.changeCoordinates
                  (seam d θ).symm ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate).symm.trans
                (ChartLinearCoordinates.changeCoordinates
                  (seam d θ').symm ThreeFamilySmoothAtlasReversedSeam.reverseBoundaryCoordinate)).source := by
                simpa [ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using hy
              exact HuberH3ReversedSeamAtlasOrientation.reversed_seam_seam_transition_determinant_one
                (Φ d) hfiber (seam d θ) (seam d θ') (hsD d θ) (hsD d θ')
                (fun q hq => (hS d θ).2.2.1 q hq)
                (fun q hq => (hS d θ').2.2.1 q hq) (p := y) hy'
            · let es := ThreeFamilySmoothAtlasReversedSeam.family old cap seamFamily
                (.inr (.inr (d,θ)))
              have hz : es.symm y ∈ (seam d θ).target := by
                simpa [es, ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using es.map_target hy.1
              have hzt : es.symm y ∈ (seam d' θ').target := by
                have hsource := hy.2
                simpa [es, ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using hsource
              have hsep := (hΦ d).2.2.2.1 d' (R (index d') / 2) (hε d') (Φ d')
                (hΦ d').1 (hΦ d').2.1 hdd
              have hrange : es.symm y ∈ Set.range (Φ d) :=
                target_subset_range (Φ d) (seam d θ) (hsD d θ)
                  (hS d θ).2.2.1 hz
              have hrange' : es.symm y ∈ Set.range (Φ d') :=
                target_subset_range (Φ d') (seam d' θ') (hsD d' θ')
                  (hS d' θ').2.2.1 hzt
              exact False.elim ((Set.disjoint_left.mp hsep) hrange hrange')
          · rintro l ⟨d,θ⟩ y hy
            let capChart := ThreeFamilySmoothAtlasReversedSeam.family old cap seamFamily
              (.inr (.inl l))
            let seamChart := ThreeFamilySmoothAtlasReversedSeam.family old cap seamFamily
              (.inr (.inr (d,θ)))
            by_cases hindex : index d = l
            · subst l
              let e := seamChart.symm.trans capChart
              have hyTarget : y ∈ e.target := by
                simpa [e, capChart, seamChart,
                  seamFamily,
                  ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using hy
              have heSource : e.symm y ∈ e.source := e.map_target hyTarget
              have hseamCap : 0 <
                  SteklovLean.HuberH3CoordinateDeterminants.coordinateDeterminant
                    (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
                    (fderiv ℝ (e : ℝ × ℝ → ℝ × ℝ) (e.symm y)).toLinearMap := by
                have hformula := HuberH3ReversedSeamAtlasOrientation.reversed_family_cap_seam_transition_positive
                  R rim i hi.injective (index d) (hR (index d)) (hε d)
                  (seam d θ) (hsD d θ) (Cn d)
                  (fun q hq ht => by
                    calc
                      seam d θ q.val = Φ d q := (hS d θ).2.2.1 q hq
                      _ = oldInclusion i (boundaryToCaps R rim) (Cn d q.val) := by
                        simpa only [Cn, min_eq_left ht] using (hΦ d).1 q ht)
                  (fun q hq ht =>
                    ((hS d θ).2.2.1 q hq).trans ((hΦ d).2.1 q ht))
                  (cap (index d)) (capSource (index d)) (capRead (index d))
                  (p := e.symm y) ?_
                · simpa [e, capChart, seamChart, seamFamily, Function.comp_def,
                    ThreeFamilySmoothAtlasReversedSeam.family,
                    ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                    ThreeFamilySmoothAtlas.family] using hformula
                · simpa [e, capChart, seamChart,
                    ThreeFamilySmoothAtlasReversedSeam.family,
                    ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                    ThreeFamilySmoothAtlas.family] using heSource
              have hforward : DifferentiableAt ℝ (e : ℝ × ℝ → ℝ × ℝ) (e.symm y) := by
                have hcont := (hCompat (Sum.inr (Sum.inr (d,θ)))
                  (Sum.inr (Sum.inl (index d)))).contDiffAt
                    (e.open_source.mem_nhds heSource)
                exact hcont.differentiableAt (by norm_num)
              have hinverse : DifferentiableAt ℝ (e.symm : ℝ × ℝ → ℝ × ℝ) y := by
                have h := (hCompat (Sum.inr (Sum.inl (index d)))
                  (Sum.inr (Sum.inr (d,θ)))).contDiffAt
                  ((capChart.symm.trans seamChart).open_source.mem_nhds hy)
                simpa [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
                  h.differentiableAt (by norm_num)
              have hresult :=
                HuberH3ReversedSeamAtlasOrientation.positive_partial_transition_symm_of_pos
                  (Module.Basis.finTwoProd ℝ) e hyTarget hforward hinverse hseamCap
              simpa [e, capChart, seamChart,
                seamFamily, Function.comp_def,
                ThreeFamilySmoothAtlasReversedSeam.family,
                ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                ThreeFamilySmoothAtlas.family] using hresult
            · let capChart := ThreeFamilySmoothAtlasReversedSeam.family old cap seamFamily
                (.inr (.inl l))
              let seamChart := ThreeFamilySmoothAtlasReversedSeam.family old cap seamFamily
                (.inr (.inr (d,θ)))
              have hzCap : capChart.symm y ∈ (cap l).source := by
                simpa [capChart, ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using capChart.map_target hy.1
              have hzSeam : capChart.symm y ∈ (seam d θ).target := by
                simpa [capChart, seamChart, ThreeFamilySmoothAtlasReversedSeam.family,
                  ThreeFamilySmoothAtlasReversedSeam.coordinateChange,
                  ThreeFamilySmoothAtlas.family] using hy.2
              have hOld : ∀ q : Domain r (R (index d) / 2), ∀ ht : q.val.1 ≤ 0,
                  Φ d q = oldInclusion i (boundaryToCaps R rim) (Cn d q.val) := by
                intro q ht
                simpa only [Cn, min_eq_left ht] using (hΦ d).1 q ht
              have hsep := disjoint_seam_other_disk R rim i hi.injective
                (index d) l hindex (hR (index d)) (hε d) (Φ d) (Cn d) hOld
                (hΦ d).2.1
              have hΦrange : capChart.symm y ∈ Set.range (Φ d) :=
                target_subset_range (Φ d) (seam d θ) (hsD d θ)
                  (hS d θ).2.2.1 hzSeam
              have hCaprange : capChart.symm y ∈ Set.range (diskMap R rim i l) := by
                rw [← capSource l]
                exact hzCap
              exact False.elim ((Set.disjoint_left.mp hsep) hΦrange hCaprange)
          · have hSeamOldRead : ∀ d : ConnectedComponents B, ∀ θ : ℝ,
                ∀ q : ℝ × ℝ, q ∈ (seamFamily (d,θ)).source →
                  ∀ hq₁ : q.1 ≤ 0,
                    seamFamily (d,θ) q = oldInclusion i (boundaryToCaps R rim)
                      (F ((H d
                        ((ConformalNormalizedWarping.scale (T d) * q.2 : ℝ) :
                          AddCircle (T d))).val,⟨q.1,hq₁⟩)) := by
              intro d θ q hq hq₁
              have hwindow : q ∈ Ioo (-(r/2)) ((R (index d)/2)/2) ×ˢ
                  Ioo (θ-Real.pi/2) (θ+Real.pi/2) :=
                (hS d θ).2.1 hq
              have hlow : -r < q.1 := by
                have hh := hwindow.1.1
                nlinarith [hr]
              have hεpos : 0 < R (index d)/2 := by
                exact div_pos (hR (index d)) (by norm_num)
              have hhigh : q.1 < R (index d)/2 := by
                have hh := hwindow.1.2
                have hhalf : (R (index d)/2)/2 < R (index d)/2 := by linarith
                exact lt_trans hh hhalf
              let qD : PhysicalCapSeamMap.Domain r (R (index d)/2) :=
                ⟨q,⟨⟨hlow,hhigh⟩,mem_univ _⟩⟩
              have hchart : seam d θ q = Φ d qD := by
                exact (hS d θ).2.2.1 qD (by simpa [seamFamily] using hq)
              calc
                seamFamily (d,θ) q = seam d θ q := rfl
                _ = Φ d qD := hchart
                _ = oldInclusion i (boundaryToCaps R rim)
                    (F ((H d
                      ((ConformalNormalizedWarping.scale (T d) * q.2 : ℝ) :
                        AddCircle (T d))).val,⟨q.1,hq₁⟩)) := by
                  simpa only [ConformalNormalizedWarping.scale, min_eq_left hq₁] using
                    (hΦ d).1 qD hq₁
            have hSeamPositiveSideCap : ∀ d : ConnectedComponents B,
                ∀ θ : ℝ, ∀ q : ℝ × ℝ,
                  q ∈ (seamFamily (d,θ)).source → 0 < q.1 →
                    ∃ l, seamFamily (d,θ) q ∈ (cap l).source := by
              intro d θ q hq hq₁
              have hwindow : q ∈ Ioo (-(r/2)) ((R (index d)/2)/2) ×ˢ
                  Ioo (θ-Real.pi/2) (θ+Real.pi/2) := (hS d θ).2.1 hq
              have hlow : -r < q.1 := by nlinarith [hwindow.1.1,hr]
              have hhigh : q.1 < R (index d)/2 := by
                have hhalf : (R (index d)/2)/2 < R (index d)/2 := by
                  linarith [hR (index d)]
                exact lt_trans hwindow.1.2 hhalf
              let qD : PhysicalCapSeamMap.Domain r (R (index d)/2) :=
                ⟨q,⟨⟨hlow,hhigh⟩,mem_univ _⟩⟩
              have hchart : seam d θ q = Φ d qD :=
                (hS d θ).2.2.1 qD (by simpa [seamFamily] using hq)
              have hcap := (hΦ d).2.1 qD hq₁.le
              have hradial : 0 < R (index d) - q.1 :=
                sub_pos.mpr (hhigh.trans (hε d))
              have hball :
                  (PhysicalCapSeamMap.capPoint (R (index d)) r
                    (R (index d)/2) (hR (index d)) (hε d) qD).val ∈
                    Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R (index d)) := by
                rw [Metric.mem_ball, dist_zero_right,
                  PhysicalCapSeamMap.capPoint_value _ _ _ _ _ qD hq₁.le,
                  RegularEndGraph.norm_polarBase _ _ hradial]
                exact sub_lt_self _ hq₁
              exact ⟨index d, by
                rw [show seamFamily (d,θ) q =
                  capInclusion i (boundaryToCaps R rim)
                    ⟨index d, PhysicalCapSeamMap.capPoint (R (index d)) r
                      (R (index d)/2) (hR (index d)) (hε d) qD⟩ by
                    exact hchart.trans hcap]
                rw [capSource]
                exact ⟨⟨(PhysicalCapSeamMap.capPoint (R (index d)) r
                  (R (index d)/2) (hR (index d)) (hε d) qD).val,hball⟩, by
                    rfl⟩⟩
            have hSourceJoint : ∀ d : ConnectedComponents B, ∀ s : ℝ,
                ∃ Q : ConformalNormalPatchData.Data e
                    (extChartAt I ((H d (s : AddCircle (T d))).val.val)
                      ((H d (s : AddCircle (T d))).val.val))
                    ((H d (s : AddCircle (T d))).val.val),
                  (H d (s : AddCircle (T d))).val ∈
                    ConformalNormalPatchDomain.domain e Q ∧
                  F =ᶠ[𝓝 ((H d (s : AddCircle (T d))).val, zeroTime)]
                    ConformalIntrinsicFermiPatch.patch e
                      (extChartAt I ((H d (s : AddCircle (T d))).val.val)
                        ((H d (s : AddCircle (T d))).val.val))
                      ((H d (s : AddCircle (T d))).val.val) Q.F ∧
                  ∃ δ : ℝ, 0 < δ ∧ ∃ Jn : X → ℝ × ℝ,
                    ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn
                      ((fun q : ℝ × ℝ => F
                        ((H d (q.2 : AddCircle (T d))).val,
                          ⟨min q.1 0, by
                            change min q.1 (0 : ℝ) ≤ 0
                            exact min_le_right _ _⟩)) ''
                        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
                    ((fun q : ℝ × ℝ => F
                        ((H d (q.2 : AddCircle (T d))).val,
                          ⟨min q.1 0, by
                            change min q.1 (0 : ℝ) ≤ 0
                            exact min_le_right _ _⟩)) ''
                        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
                      𝓝 (H d (s : AddCircle (T d))).val.val) ∧
                    ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ Jn
                      (H d (s : AddCircle (T d))).val.val ∧
                    (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ),
                      Jn (F ((H d (q.2 : AddCircle (T d))).val,
                        ⟨min q.1 0, by
                          change min q.1 (0 : ℝ) ≤ 0
                          exact min_le_right _ _⟩)) = q) ∧
                    (∀ y ∈ (fun q : ℝ × ℝ => F
                        ((H d (q.2 : AddCircle (T d))).val,
                          ⟨min q.1 0, by
                            change min q.1 (0 : ℝ) ≤ 0
                            exact min_le_right _ _⟩)) ''
                        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
                      Jn y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧
                        F ((H d ((Jn y).2 : AddCircle (T d))).val,
                          ⟨min (Jn y).1 0, by
                            change min (Jn y).1 (0 : ℝ) ≤ 0
                            exact min_le_right _ _⟩) = y) := by
              intro d s
              rcases hdata d with ⟨_,_,hJoint,_⟩
              exact hJoint s
            have hSourceCollarSmooth : ∀ d : ConnectedComponents B,
                ∃ collarWidth : ℝ, 0 < collarWidth ∧
                  ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
                    (fun q : ℝ × ℝ => F
                      ((H d
                        ((ConformalNormalizedWarping.scale (T d) * q.2 : ℝ) :
                          AddCircle (T d))).val,
                        ⟨min q.1 0, by
                          change min q.1 (0 : ℝ) ≤ 0
                          exact min_le_right _ _⟩))
                    (Ioc (-collarWidth) 0 ×ˢ (Set.univ : Set ℝ)) := by
              intro d
              obtain ⟨_,_,_,collarWidth,hcollarWidth,_,_,_,_,_,_,ε0,_,_,χ,
                _,_,_,_,_,_,hCN,_,_,_⟩ := hdata d
              refine ⟨collarWidth,hcollarWidth,?_⟩
              simpa only [ConformalNormalizedWarping.scale] using hCN
            have hSourceCollarMetric : ∀ d : ConnectedComponents B,
                ∃ metricWidth : ℝ, 0 < metricWidth ∧
                  ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧
                    (∀ u ∈ Icc (-metricWidth) 0, ∀ θ, 0 < χ (u,θ)) ∧
                    ∀ p ∈ Icc (-metricWidth) 0 ×ˢ (Set.univ : Set ℝ),
                      ∀ v w : ℝ × ℝ,
                        g.inner (Cscaled d p)
                          (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cscaled d)
                            (Iic 0 ×ˢ univ) p v)
                          (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I (Cscaled d)
                            (Iic 0 ×ˢ univ) p w) =
                          v.1*w.1 + (χ p)^2*v.2*w.2 := by
              intro d
              refine ⟨δ d, hδ d, χ d, hχ d, ?_, ?_⟩
              · intro u hu θ
                by_contra hnot
                have hle : χ d (u,θ) ≤ 0 := le_of_not_gt hnot
                have hzeroAtEnd : 0 < χ d (0,θ) := by
                  exact hnew d 0 ⟨by norm_num, by norm_num⟩ θ
                let f : ℝ → ℝ := fun t => χ d (t,θ)
                have hf : Continuous f := by
                  exact (hχ d).continuous.comp
                    (continuous_id.prodMk continuous_const)
                obtain ⟨t, ht, hft⟩ := intermediate_value_Icc
                  (show u ≤ 0 from hu.2) hf.continuousOn
                  (show 0 ∈ Icc (f u) (f 0) from ⟨hle, hzeroAtEnd.le⟩)
                have hft' : χ d (t,θ) = 0 := by
                  simpa only [f] using hft
                exact hold d t ⟨le_trans hu.1 ht.1, ht.2⟩ θ hft'
              · intro p hp v w
                simpa [Cscaled, Cn] using hGauss d p hp v w
            have hSeamChartInverse : ∀ d : ConnectedComponents B, ∀ θ : ℝ,
                ∃ Jn : X → ℝ × ℝ,
                  let D := (seamFamily (d,θ)).source ∩
                    (Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ));
                  (ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn (Cscaled d '' D) ∧
                  (∀ q ∈ D, Jn (Cscaled d q) = q) ∧
                  ∀ y ∈ Cscaled d '' D, Cscaled d (Jn y) = y ∧ Jn y ∈ D) ∧
                  ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ (Cscaled d) D := by
              intro d θ
              obtain ⟨Jn,hJn⟩ := (hS d θ).2.2.2.1
              refine ⟨Jn, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
              · simpa [Cscaled, Cn, ConformalNormalizedWarping.scale] using hJn.2.1
              · simpa [Cscaled, Cn, ConformalNormalizedWarping.scale] using hJn.2.2.1
              · simpa [Cscaled, Cn, ConformalNormalizedWarping.scale] using hJn.2.2.2
              · simpa [Cscaled, Cn, ConformalNormalizedWarping.scale] using hJn.1
            refine ⟨r,hr,F,T,hT,H,
              ⟨hTrajectory,⟨hSourceJoint,
                ⟨hSeamOldRead,⟨hSeamPositiveSideCap,⟨hSeamChartInverse,
                  ⟨hSourceCollarSmooth,⟨hSourceCollarMetric,?_⟩⟩⟩⟩⟩⟩⟩⟩
            intro d θ
            have hshape := (hS d θ).2.2.2.2.2.2.1 (seam d θ) (hsD d θ)
              (hS d θ).2.2.1
            refine ⟨hshape.2.1,hshape.2.2.1,hshape.2.2.2,⟨?_,⟨?_,?_⟩⟩⟩
            · have hmembership := (hS d θ).2.2.2.2.2.2.2.1
              intro q hq
              simpa [Cscaled, ConformalNormalizedWarping.scale] using hmembership q hq
            · exact (hS d θ).2.2.2.2.2.2.2.2
            · simpa [seamFamily] using (hS d θ).1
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
/- Backward-compatible projection for existing metric-extension clients. -/
theorem exists_metric (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    ∃ L : ℕ,
      let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
      ∃ rim : B ≃ₜ RimFamily R,
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
        ∃ cs : ChartedSpace (ℝ × ℝ)
          (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := cs
          ∃ mi : IsManifold 𝓘(ℝ,ℝ × ℝ) ∞
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
          letI := mi
          SecondCountableTopology
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ,ℝ × ℝ) ∞ (ℝ × ℝ)
            (TangentSpace 𝓘(ℝ,ℝ × ℝ) :
              attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) → Type),
          ContMDiff I 𝓘(ℝ,ℝ × ℝ) ∞
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) ∧
          (∀ x : X, SmoothRiemannianMetricPullback.metricPullbackInner G
            (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) x = g.inner x) ∧
          (∀ x : X, (I).IsInteriorPoint x →
            ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
            ∃ old : OpenPartialHomeomorph
              (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
              x ∈ orig.source ∧ orig.source ⊆ (I).interior X ∧
              old ∈ atlas (ℝ × ℝ) _ ∧
              old.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) '' orig.source ∧ old.target = orig.target ∧
              (∀ y ∈ orig.source, old (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) y) = orig y) ∧
              ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
              ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
              (∀ z ∈ old.source, G.inner z = TransferredOriginalMetric.localInner I orig old g z)) := by
  obtain ⟨L,rim,hT2,cs,mi,hsc,G,hs,hpullback,hlocal,_hselected,_hfamily,_hsourceInfo⟩ :=
    exists_metric_with_selected_chart_readings e g hb a c hc
  exact ⟨L,rim,hT2,cs,mi,hsc,G,hs,hpullback,hlocal⟩

end SteklovLean.ConformalAttachedMetric

/-- info: 'SteklovLean.ConformalAttachedMetric.exists_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedMetric.exists_metric

/-- info: 'SteklovLean.ConformalAttachedMetric.exists_metric_with_selected_chart_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAttachedMetric.exists_metric_with_selected_chart_readings
