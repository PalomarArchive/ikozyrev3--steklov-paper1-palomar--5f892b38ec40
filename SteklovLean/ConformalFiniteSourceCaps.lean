module

public import SteklovLean.FiniteCapChartCoverage
public import SteklovLean.ConformalOriginalInteriorCharts
public import SteklovLean.PhysicalCapOldOverlap
public import SteklovLean.SeamChartInverseDomain
public import SteklovLean.HuberH3ConnectedFittedSeamChart
public import SteklovLean.PhysicalCapCartesianTransition
public import SteklovLean.FiniteCapOpenDisks
public import SteklovLean.PhysicalCapSeamSeparation
public import SteklovLean.PeriodicSeamTransition
public import SteklovLean.PhysicalCapSeamOpenChart
public import SteklovLean.PhysicalCapSeamImageNeighborhood
public import SteklovLean.PhysicalCapSeamClosedEmbedding
public import SteklovLean.PhysicalCapSeamInjectivity
public import SteklovLean.PhysicalCapSeamMap
public import SteklovLean.ConformalSourceCapCoefficient
public import SteklovLean.SelectedBoundaryCircleRims
public import SteklovLean.PhysicalBoundaryCapHausdorff

@[expose] public section

/-! Construct a normalized smooth flat-centre cap coefficient from the
original metric and boundary. The finite attachment below retains all component witnesses; smooth gluing remains separate. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Bundle Manifold Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.ConformalFiniteSourceCaps
open CompactOneSidedCollar ConformalIntrinsicAngularCoefficient ConformalSmoothCurveCollar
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

/-- Simultaneous finite attachment using the very same original circles,
normal maps, inverse charts and cap coefficients. No geometric component data
or global rim parametrization is supplied as a hypothesis. -/
theorem exists_finite_source_caps (hb : IsCompact (B : Set X)) [Nonempty B]
    (a c : ℝ) (hc : 0 < c) :
    let : RiemannianBundle (fun p : X => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (F : B × OldTime → X), 0 < r ∧
      ContinuousOn F (univ ×ˢ strip r) ∧ InjOn F (univ ×ˢ strip r) ∧
      (∀ x : B, F (x,zeroTime) = x.val) ∧
      (∀ x : B, F '' (univ ×ˢ strip r) ∈ 𝓝 x.val) ∧
      ∃ L : ℕ, ∃ index : ConnectedComponents B ≃ Fin L,
      ∃ T : ConnectedComponents B → ℝ, (∀ d, 0 < T d) ∧
      ∃ H : ∀ d, AddCircle (T d) ≃ₜ connectedComponent (representative d),
      (∀ d : ConnectedComponents B, ∀ t : ℝ,
        (H d (t : AddCircle (T d))).val =
          (RiemannianDirectionFlow.trajectory e g hb
            (⟨representative d, ⟨1, Or.inl rfl⟩⟩ :
              FiberBundleCore.TotalSpace (RiemannianBoundaryUnitCover.core e g)) t).proj) ∧
      (∀ d : ConnectedComponents B, ∀ s : ℝ,
        ∃ Q : ConformalNormalPatchData.Data e
            (extChartAt I ((H d (s : AddCircle (T d))).val.val)
              ((H d (s : AddCircle (T d))).val.val))
            ((H d (s : AddCircle (T d))).val.val),
          F =ᶠ[𝓝 ((H d (s : AddCircle (T d))).val, zeroTime)]
            ConformalIntrinsicFermiPatch.patch e
              (extChartAt I ((H d (s : AddCircle (T d))).val.val)
                ((H d (s : AddCircle (T d))).val.val))
              ((H d (s : AddCircle (T d))).val.val) Q.F) ∧
      (∀ d : ConnectedComponents B,
        let C : ℝ × ℝ → X := fun q => F (((H d) (q.2 : AddCircle (T d))).val,
          ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        let A := coefficient e C
        (∀ R : ℝ, 0 < R → ∃ rim : connectedComponent (SelectedBoundaryCircleRims.representative d) ≃ₜ PhysicalBoundaryCapPushout.CapRim R,
          ∀ θ : ℝ, (rim ((H d) ((ConformalNormalizedWarping.scale (T d)*θ : ℝ) : AddCircle (T d)))).val =
            RegularEndGraph.polarBase R θ) ∧
        (∀ s : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ J : X → ℝ × ℝ,
          ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
          (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈ 𝓝 ((H d) (s : AddCircle (T d))).val.val) ∧
          ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ J ((H d) (s : AddCircle (T d))).val.val ∧
          (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
        (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
            J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y)) ∧
        (∀ s : ℝ, ∃ Q : ConformalNormalPatchData.Data e
            (extChartAt I ((H d (s : AddCircle (T d))).val.val)
              ((H d (s : AddCircle (T d))).val.val))
            ((H d (s : AddCircle (T d))).val.val),
          (H d (s : AddCircle (T d))).val ∈ ConformalNormalPatchDomain.domain e Q ∧
          F =ᶠ[𝓝 ((H d (s : AddCircle (T d))).val, zeroTime)]
            ConformalIntrinsicFermiPatch.patch e
              (extChartAt I ((H d (s : AddCircle (T d))).val.val)
                ((H d (s : AddCircle (T d))).val.val))
              ((H d (s : AddCircle (T d))).val.val) Q.F ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ J : X → ℝ × ℝ,
            ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J
              (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ))) ∧
            (C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
              𝓝 (H d (s : AddCircle (T d))).val.val) ∧
            ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ J (H d (s : AddCircle (T d))).val.val ∧
            (∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), J (C q) = q) ∧
            (∀ y ∈ C '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)),
              J y ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) ∧ C (J y) = y)) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
          ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ C (Ioc (-ρ) 0 ×ˢ univ) ∧
          ContDiffOn ℝ ∞ A (Ioc (-ρ) 0 ×ˢ univ) ∧
          (∀ q ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ), 0 < A q) ∧
          (∀ t ∈ Ioc (-ρ) 0, Periodic (fun s => A (t,s)) (T d)) ∧
          (∀ p ∈ Ioc (-ρ) 0 ×ˢ (univ : Set ℝ), ∀ v w : ℝ × ℝ,
              inner ℝ (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I C (Iic 0 ×ˢ univ) p w) =
                v.1*w.1 + A p*v.2*w.2) ∧
          ∃ ε : ℝ, 0 < ε ∧ 2*ε < ρ ∧ ∃ χ : ℝ × ℝ → ℝ,
            ContDiff ℝ ∞ χ ∧
            EqOn χ (ConformalNormalizedWarping.warping (T d) A) (Icc (-ε) 0 ×ˢ (univ : Set ℝ)) ∧
            (∀ u θ : ℝ, 0 ≤ u → u < 3+c → 0 < χ (u,θ)) ∧
            (∀ θ v : ℝ, 0 ≤ v → v ≤ c → χ (3+c-v,θ) = v) ∧
            (∀ u θ : ℝ, χ (u,θ+2*Real.pi) = χ (u,θ)) ∧
            (∀ q ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ),
              (χ q)^2 = (ConformalNormalizedWarping.scale (T d))^2 *
                A (q.1,ConformalNormalizedWarping.scale (T d)*q.2)) ∧
            ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞
              (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale (T d)*q.2))
              (Ioc (-ρ) 0 ×ˢ univ) ∧
            (∀ t θ : ℝ, C (t,ConformalNormalizedWarping.scale (T d)*(θ+2*Real.pi)) =
              C (t,ConformalNormalizedWarping.scale (T d)*θ)) ∧
            (∀ θ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ Jn : X → ℝ × ℝ,
              let k := ConformalNormalizedWarping.scale (T d)
              let D := (fun q : ℝ × ℝ => (q.1,k*q.2)) ⁻¹'
                (Ioc (-δ) 0 ×ˢ Ioo (k*θ-δ) (k*θ+δ))
              let Cn := fun q : ℝ × ℝ => C (q.1,k*q.2)
              ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ Jn (Cn '' D) ∧
              (Cn '' D ∈ 𝓝 ((H d) ((k*θ : ℝ) : AddCircle (T d))).val.val) ∧
              ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ Jn ((H d) ((k*θ : ℝ) : AddCircle (T d))).val.val ∧
              (∀ q ∈ D, Jn (Cn q) = q) ∧
              (∀ y ∈ Cn '' D, Jn y ∈ D ∧ Cn (Jn y) = y)) ∧
            ∀ p ∈ Icc (-ε) 0 ×ˢ (univ : Set ℝ), ∀ v w : ℝ × ℝ,
              inner ℝ
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale (T d)*q.2))
                  (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale (T d)*q.2))
                  (Iic 0 ×ˢ univ) p w) =
                v.1*w.1 + (χ p)^2*v.2*w.2 ∧
              inner ℝ
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale (T d)*q.2))
                  (Iic 0 ×ˢ univ) p v)
                (mfderivWithin 𝓘(ℝ,ℝ × ℝ) I
                  (fun q : ℝ × ℝ => C (q.1,ConformalNormalizedWarping.scale (T d)*q.2))
                  (Iic 0 ×ˢ univ) p w) =
                FlatCapCartesianTensor.metricInner χ c (FlatCapFermiSeamMetric.fermiToCartesian c p)
                  (fderiv ℝ (FlatCapFermiSeamMetric.fermiToCartesian c) p v)
                  (fderiv ℝ (FlatCapFermiSeamMetric.fermiToCartesian c) p w)) ∧
      let R : Fin L → ℝ := fun _ => FlatCapFullWarping.outerRadius c
      let hR : ∀ l, 0 < R l := fun _ => by dsimp [R,FlatCapFullWarping.outerRadius]; linarith
      ∃ rim : B ≃ₜ RimFamily R,
        (∀ d : ConnectedComponents B, ∀ θ : ℝ,
          rim ((H d ((T d / (2 * Real.pi) * θ : ℝ) : AddCircle (T d))).val) =
            ⟨index d, ⟨RegularEndGraph.polarBase (R (index d)) θ, by
              rw [Metric.mem_sphere,dist_zero_right]
              exact RegularEndGraph.norm_polarBase _ _ (hR (index d))⟩⟩) ∧
        T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
          (boundaryToCaps R rim)) ∧
        Topology.IsOpenEmbedding
          (fun x : {x : X // x ∉ range (Subtype.val : B → X)} =>
            oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) x.val) ∧
        (∀ x : X, (I).IsInteriorPoint x →
          ∃ orig : OpenPartialHomeomorph X (ℝ × ℝ),
            x ∈ orig.source ∧ orig.source ⊆ (range (Subtype.val : B → X))ᶜ ∧
            ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source ∧
            ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target ∧
            ∃ oldChart : OpenPartialHomeomorph
                (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
              oldChart.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) '' orig.source ∧ oldChart.target = orig.target ∧
              oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim) x ∈ oldChart.source ∧
              (∀ y ∈ orig.source, oldChart (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                (boundaryToCaps R rim) y) = orig y) ∧
            orig.source = (extChartAt I x).source ∩
              (extChartAt I x) ⁻¹' interior (extChartAt I x).target ∧
            orig.target = (ConformalOriginalInteriorCharts.planeCoordinates).symm ⁻¹'
              interior (extChartAt I x).target ∧
            (orig : X → ℝ × ℝ) =
              ConformalOriginalInteriorCharts.planeCoordinates ∘ extChartAt I x ∧
            (orig.symm : ℝ × ℝ → X) =
              (extChartAt I x).symm ∘ (ConformalOriginalInteriorCharts.planeCoordinates).symm) ∧
        (∀ l : Fin L, Topology.IsOpenEmbedding
          (fun p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l) =>
            capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
              ⟨l, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩)) ∧
        (∀ l : Fin L, ∃ cart : OpenPartialHomeomorph
            (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
          cart.source = range (PhysicalCapInteriorCompatibility.diskMap R rim
            (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) l) ∧
          ∀ p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R l),
            cart (PhysicalCapInteriorCompatibility.diskMap R rim
              (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) l p) = ChartLinearCoordinates.capCoordinates p.val) ∧
        (∀ d : ConnectedComponents B, ∀ θ : ℝ,
          oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
            (F ((H d ((T d / (2 * Real.pi) * θ : ℝ) : AddCircle (T d))).val,zeroTime)) =
          capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
            (rimFamilyToCaps R ⟨index d, ⟨RegularEndGraph.polarBase (R (index d)) θ, by
              rw [Metric.mem_sphere,dist_zero_right]
              exact RegularEndGraph.norm_polarBase _ _ (hR (index d))⟩⟩)) ∧
        ∀ d : ConnectedComponents B,
          let ε := R (index d) / 2
          let hε : ε < R (index d) := by dsimp [ε]; linarith [hR (index d)]
          ∃ Φ : C(PhysicalCapSeamMap.Domain r ε,
              attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
            (∀ q : PhysicalCapSeamMap.Domain r ε, ∀ ht : q.val.1 ≤ 0,
              Φ q = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                (F ((H d ((T d / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d))).val,⟨q.val.1,ht⟩))) ∧
            (∀ q : PhysicalCapSeamMap.Domain r ε, 0 ≤ q.val.1 →
              Φ q = capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                ⟨index d,PhysicalCapSeamMap.capPoint (R (index d)) r ε (hR (index d)) hε q⟩) ∧
            (∀ s : ℝ, InjOn Φ {q | q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi)}) ∧
            (∀ d' : ConnectedComponents B, ∀ ε' : ℝ, ∀ hε' : ε' < R (index d'),
              ∀ Ψ : PhysicalCapSeamMap.Domain r ε' →
                  attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim),
                (∀ q : PhysicalCapSeamMap.Domain r ε', ∀ ht : q.val.1 ≤ 0,
                  Ψ q = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                    (F ((H d' ((T d' / (2*Real.pi)*q.val.2 : ℝ) : AddCircle (T d'))).val,⟨q.val.1,ht⟩))) →
                (∀ q : PhysicalCapSeamMap.Domain r ε', 0 ≤ q.val.1 →
                  Ψ q = capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                    ⟨index d',PhysicalCapSeamMap.capPoint (R (index d')) r ε' (hR (index d')) hε' q⟩) →
                d ≠ d' → Disjoint (range Φ) (range Ψ)) ∧
            (∀ hr : 0 < r, ∀ hεpos : 0 < ε, ∀ s : ℝ,
              Topology.IsClosedEmbedding (fun p : PhysicalCapSeamClosedEmbedding.Window r ε s =>
                Φ (PhysicalCapSeamClosedEmbedding.windowInclusion hr hεpos s p))) ∧
            (∀ s : ℝ,
              Φ '' {q | q.val ∈ Ioo (-(r/2)) (ε/2) ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2)} ∈
                𝓝 (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                  (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val)) ∧
            ∀ s : ℝ, ∃ chart : OpenPartialHomeomorph (ℝ × ℝ)
                (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
              (0,s) ∈ chart.source ∧
              chart.source ⊆ Ioo (-(r/2)) (ε/2) ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2) ∧
              (∀ q : PhysicalCapSeamMap.Domain r ε, q.val ∈ chart.source → chart q.val = Φ q) ∧
              (∃ J : X → ℝ × ℝ,
                let Cn : ℝ × ℝ → X := fun q =>
                  F ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
                    ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
                let D := chart.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))
                ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ Cn D ∧
                ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ J (Cn '' D) ∧
                (∀ q ∈ D, J (Cn q) = q) ∧
                ∀ y ∈ Cn '' D, Cn (J y) = y ∧ J y ∈ D) ∧
              (∀ orig : OpenPartialHomeomorph X (ℝ × ℝ),
                orig.source ⊆ (range (Subtype.val : B → X))ᶜ →
                ContMDiffOn I 𝓘(ℝ,ℝ × ℝ) ∞ orig orig.source →
                ContMDiffOn 𝓘(ℝ,ℝ × ℝ) I ∞ orig.symm orig.target →
                ∀ oldChart : OpenPartialHomeomorph
                    (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)) (ℝ × ℝ),
                  oldChart.source = oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                    (boundaryToCaps R rim) '' orig.source →
                  (∀ x ∈ orig.source, oldChart (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
                    (boundaryToCaps R rim) x) = orig x) →
                  ContDiffOn ℝ ∞ (chart.trans oldChart) (chart.trans oldChart).source ∧
                  ContDiffOn ℝ ∞ (chart.trans oldChart).symm (chart.trans oldChart).target) ∧
              (∀ cart : OpenPartialHomeomorph
                  (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim))
                  (WithLp 2 (ℝ × ℝ)),
                cart.source = range (fun p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R (index d)) =>
                  capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                    ⟨index d, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) →
                (∀ p : Metric.ball (0 : WithLp 2 (ℝ × ℝ)) (R (index d)),
                  cart (capInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                    ⟨index d, ⟨p.val, Metric.ball_subset_closedBall p.property⟩⟩) = p.val) →
                ContDiffOn ℝ ∞ (chart.trans cart) (chart.trans cart).source ∧
                ContDiffOn ℝ ∞ (chart.trans cart).symm (chart.trans cart).target) ∧
              (∀ chart' : OpenPartialHomeomorph (ℝ × ℝ)
                  (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)),
                chart'.source ⊆ PhysicalCapSeamMap.Domain r ε →
                (∀ q : PhysicalCapSeamMap.Domain r ε, q.val ∈ chart'.source → chart' q.val = Φ q) →
                ContDiffOn ℝ ∞ (fun q => chart'.symm (chart q)) (chart.trans chart'.symm).source ∧
              IsPreconnected chart.source ∧
              IsPreconnected (chart.source ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
              UniqueDiffOn ℝ (chart.source ∩ (Iic (0 : ℝ) ×ˢ (univ : Set ℝ)))) ∧
              (∀ q ∈ chart.source,
                F ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
                  ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩) ∈
                  (extChartAt I
                    ((H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val)).source) ∧
              ∃ seamWidth : ℝ, 0 < seamWidth ∧
                ∀ q ∈ chart.source, q.1 ≤ 0 →
                  q ∈ Ioc (-seamWidth) 0 ×ˢ (univ : Set ℝ) := by
  intro instMetric
  obtain ⟨r,F,hr,hcont,hinj,htrace,hcover,hcomp⟩ :=
    ConformalSourceCapCoefficient.exists_source_cap_coefficient e g hb a c hc
  letI := PhysicalBoundaryLocallyPathConnected.actualBoundary_lpc (M := X) e
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hb
  letI : Fintype (ConnectedComponents B) := Fintype.ofFinite _
  let index := Fintype.equivFin (ConnectedComponents B)
  classical
  choose T hT H hTrajectory hGerms hdata using
    (fun d : ConnectedComponents B => hcomp (representative d))
  refine ⟨r,F,hr,hcont,hinj,htrace,hcover,Fintype.card (ConnectedComponents B),
    index,T,hT,H,hTrajectory,hGerms,hdata,?_⟩
  let R : Fin (Fintype.card (ConnectedComponents B)) → ℝ := fun _ => FlatCapFullWarping.outerRadius c
  have hR : ∀ l, 0 < R l := fun _ => by dsimp [R,FlatCapFullWarping.outerRadius]; linarith
  let rim := SelectedBoundaryCircleRims.rimHomeomorph index T hT H R hR
  refine ⟨rim,fun d θ => SelectedBoundaryCircleRims.rimHomeomorph_scaled index T hT H R hR d θ,?_,?_,?_,?_,?_,?_,?_⟩
  · exact attached_t2Space _ _
      (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
      (boundaryToCaps_closedEmbedding R rim)
  · exact PhysicalCapInteriorEmbedding.old_interior_isOpenEmbedding
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
      (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
      (boundaryToCaps_closedEmbedding R rim)
  · intro x hx
    exact ConformalOriginalInteriorCharts.exists_chart_with_reading I
      ConformalOriginalInteriorCharts.planeCoordinates R rim x hx
  · intro l
    exact FiniteCapOpenDisks.open_disk_isOpenEmbedding R rim
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
      (continuous_subtype_val.isClosedEmbedding Subtype.val_injective) l
  · intro l
    exact FiniteCapChartCoverage.exists_cap_chart R rim
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
      (continuous_subtype_val.isClosedEmbedding Subtype.val_injective) l (hR l)
  · intro d θ
    rw [htrace]
    change oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
      ((⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
        ((H d ((T d / (2 * Real.pi) * θ : ℝ) : AddCircle (T d))).val)) = _
    rw [boundary_identified]
    change capInclusion _ _ (rimFamilyToCaps R
      (rim ((H d ((T d / (2 * Real.pi) * θ : ℝ) : AddCircle (T d))).val))) = _
    rw [SelectedBoundaryCircleRims.rimHomeomorph_scaled]
  · intro d
    have hε : R (index d) / 2 < R (index d) := by
      dsimp [R,FlatCapFullWarping.outerRadius]; linarith
    obtain ⟨Φ,ho,hc⟩ := PhysicalCapSeamMap.exists_seam_map index T hT H R hR
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) d hr hε hcont htrace
    have hΦ : ∀ s : ℝ, InjOn Φ {q | q.val.2 ∈ Ioo (s-Real.pi) (s+Real.pi)} := fun s =>
      PhysicalCapSeamInjectivity.seam_map_injOn index T hT H R hR
        (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) d s Subtype.val_injective hε hinj Φ ho hc
    refine ⟨Φ,ho,hc,hΦ,?_,?_,?_⟩
    · intro d' ε' hε' Ψ ho' hc' hne
      apply Set.disjoint_left.mpr
      rintro z ⟨p, hp⟩ ⟨q, hq⟩
      exact hne (PhysicalCapSeamSeparation.seam_maps_component_eq index T hT H R hR
        (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) d d' Subtype.val_injective
        hε hε' hinj Φ ho hc Ψ ho' hc' p q (hp.trans hq.symm))
    · intro hr' hεpos s
      letI : T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
          (boundaryToCaps R rim)) := attached_t2Space _ _
        (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
        (boundaryToCaps_closedEmbedding R rim)
      exact PhysicalCapSeamClosedEmbedding.closedEmbedding_window hr' hεpos s Φ (hΦ s)
    · have hcoverage : ∀ s : ℝ,
              Φ '' {q | q.val ∈ Ioo (-(r/2)) ((R (index d)/2)/2) ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2)} ∈
                𝓝 (oldInclusion (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) (boundaryToCaps R rim)
                  (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val) := by
        intro s
        let k := ConformalNormalizedWarping.scale (T d)
        let Cn : ℝ × ℝ → X := fun q => F ((H d ((k*q.2 : ℝ) : AddCircle (T d))).val,
          ⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        obtain ⟨_,_,_,ρ0,_,_,_,_,_,_,ε0,_,_,χ,_,_,_,_,_,_,_,_,_,hInvN,_⟩ := hdata d
        obtain ⟨δ0,hδ0,J,hJ,hn,_,hl,_⟩ := hInvN s
        let S0 := (fun q : ℝ × ℝ => (q.1,k*q.2)) ⁻¹'
          (Ioc (-δ0) 0 ×ˢ Ioo (k*s-δ0) (k*s+δ0))
        have hs0 : ((0,s) : ℝ × ℝ) ∈ S0 := by
          exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩⟩
        have hside : S0 ⊆ Iic 0 ×ˢ univ := fun q hq => ⟨hq.1.2,mem_univ _⟩
        have htraceCn : Cn (0,s) = (H d ((k*s : ℝ) : AddCircle (T d))).val.val := by
          simpa only [Cn,min_self,zeroTime] using htrace (H d ((k*s : ℝ) : AddCircle (T d))).val
        have hn' : Cn '' S0 ∈ 𝓝 (Cn (0,s)) := by
          rw [htraceCn]
          exact hn
        have hOld := PhysicalCapSeamNeighborhood.old_rectangle_image_mem_nhds
          (show 0 < r/2 by positivity) (show 0 < Real.pi/2 by positivity)
          hs0 hside hl hn' (hJ.continuousOn _ ⟨(0,s),hs0,rfl⟩)
        change Cn '' (Ioc (-(r/2)) 0 ×ˢ Ioo (s-Real.pi/2) (s+Real.pi/2)) ∈
          𝓝 (Cn (0,s)) at hOld
        rw [htraceCn] at hOld
        have hseam : boundaryToCaps R rim (H d ((k*s : ℝ) : AddCircle (T d))).val =
            ⟨index d,PhysicalCapPolarNeighborhood.rimPoint (R (index d)) s (hR (index d))⟩ := by
          change rimFamilyToCaps R (rim (H d ((k*s : ℝ) : AddCircle (T d))).val) = _
          change rimFamilyToCaps R
            (SelectedBoundaryCircleRims.rimHomeomorph index T hT H R hR
              (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val) = _
          rw [SelectedBoundaryCircleRims.rimHomeomorph_scaled index T hT H R hR d s]
          rfl
        have hepspos : 0 < R (index d) / 2 := div_pos (hR (index d)) (by norm_num)
        apply PhysicalCapSeamImageNeighborhood.image_window_mem_nhds R rim
          (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
          (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
          (H d ((k*s : ℝ) : AddCircle (T d))).val (index d) hr hε (hR (index d))
          (show 0 < r/2 by positivity) (by linarith)
          (show 0 < (R (index d)/2)/2 from div_pos hepspos (by norm_num)) (by linarith)
          (show 0 < Real.pi/2 by positivity) s hseam Cn hOld Φ ?_ hc
        intro q hq
        simpa only [Cn,min_eq_left hq,k,ConformalNormalizedWarping.scale,rim] using ho q hq
      refine ⟨hcoverage, ?_⟩
      intro s
      letI : T2Space (attached (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X))
          (boundaryToCaps R rim)) := attached_t2Space _ _
        (continuous_subtype_val.isClosedEmbedding Subtype.val_injective)
        (boundaryToCaps_closedEmbedding R rim)
      have hepspos : 0 < R (index d)/2 := div_pos (hR (index d)) (by norm_num)
      have hn : Φ '' {q | q.val ∈ Ioo (-(r/2)) ((R (index d)/2)/2) ×ˢ
          Ioo (s-Real.pi/2) (s+Real.pi/2)} ∈
          𝓝 (Φ ⟨(0,s), ⟨⟨by linarith, hepspos⟩, mem_univ _⟩⟩) := by
        have he := ho ⟨(0,s), ⟨⟨by linarith, hepspos⟩, mem_univ _⟩⟩ le_rfl
        rw [he]
        have htr : F ((H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val,
            ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩) = (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val := by
          simpa only [zeroTime] using htrace (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val
        rw [htr]
        exact hcoverage s
      obtain ⟨chart0, hcenter0, hsource0, hreading0⟩ :=
        PhysicalCapSeamOpenChart.exists_open_chart hr hepspos s Φ (hΦ s) hn
      obtain ⟨_,_,_,ρ,hρ,_,_,_,_,_,_,ε0,_,_,χ,_,_,_,_,_,_,hCN,_,hInvN,_⟩ := hdata d
      obtain ⟨δ,hδ,J,hJ,_,_,hl,_⟩ := hInvN s
      let k := ConformalNormalizedWarping.scale (T d)
      let Cn : ℝ × ℝ → X := fun q =>
        F ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
          ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
      let collarArg : ℝ × ℝ → (I).boundary X × OldTime := fun q =>
        ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
          ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
      have hcollarArg : Continuous[instTopologicalSpaceProd, instTopologicalSpaceProd] collarArg := by
        dsimp [collarArg]
        fun_prop
      have hFcontinuousAt : ContinuousAt F (collarArg ((0,s) : ℝ × ℝ)) := by
        have hz : zeroTime ∈ strip r := by
          change -r < (0 : ℝ)
          linarith [hr]
        have hopen : IsOpen ((univ : Set ((I).boundary X)) ×ˢ strip r) :=
          isOpen_univ.prod (isOpen_Ioi.preimage continuous_subtype_val)
        have htime : (collarArg ((0,s) : ℝ × ℝ)).2 = zeroTime := by
          apply Subtype.ext
          simp [collarArg, zeroTime]
        have hcenterArg : collarArg ((0,s) : ℝ × ℝ) ∈
            (univ : Set ((I).boundary X)) ×ˢ strip r := by
          exact ⟨mem_univ _, htime ▸ hz⟩
        exact hcont.continuousAt
          (hopen.mem_nhds hcenterArg)
      have hCncontinuousAt : ContinuousAt Cn ((0,s) : ℝ × ℝ) := by
        have hcollarAt : ContinuousAt collarArg ((0,s) : ℝ × ℝ) :=
          @Continuous.continuousAt (ℝ × ℝ) ((I).boundary X × OldTime)
            instTopologicalSpaceProd instTopologicalSpaceProd collarArg
            ((0,s) : ℝ × ℝ) hcollarArg
        have h := hFcontinuousAt.comp hcollarAt
        change ContinuousAt (F ∘ collarArg) ((0,s) : ℝ × ℝ) at h
        change ContinuousAt (F ∘ collarArg) ((0,s) : ℝ × ℝ)
        exact h
      let V := (fun q : ℝ × ℝ => Cn q) ⁻¹'
        (extChartAt I ((H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val)).source
      have hV : V ∈ 𝓝 ((0,s) : ℝ × ℝ) := by
        have hsourceNhds :
            (extChartAt I ((H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val)).source ∈
              𝓝 (Cn (0,s)) := by
          rw [show Cn (0,s) =
            (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val by
              simpa only [Cn,min_self,zeroTime] using
                htrace (H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val]
          exact extChartAt_source_mem_nhds
            ((H d ((T d / (2*Real.pi)*s : ℝ) : AddCircle (T d))).val.val)
        have hpreimage := hCncontinuousAt hsourceNhds
        simpa [V] using hpreimage
      obtain ⟨chart,hcenter,hsub,hchartV,heq,_,hfit,
          hpreconnected,hpreconnectedOld,hunique⟩ :=
        HuberH3ConnectedFittedSeamChart.exists_fitted_preconnected_chart_in_nhds
          chart0 s k ρ δ hcenter0 hρ hδ V hV
      have hsource := hsub.trans hsource0
      have hreading : ∀ q : PhysicalCapSeamMap.Domain r (R (index d)/2),
          q.val ∈ chart.source → chart q.val = Φ q := by
        intro q hq
        rw [heq q.val hq]
        exact hreading0 q (hsub hq)
      have hsourceD : chart.source ⊆ PhysicalCapSeamMap.Domain r (R (index d)/2) := by
        intro q hq
        have hh := hsource hq
        exact ⟨⟨by linarith [hh.1.1], by linarith [hh.1.2]⟩, mem_univ _⟩
      refine ⟨chart, hcenter, hsource, hreading, ?_, ?_, ?_, ?_⟩
      · refine ⟨J, ?_, ?_, ?_, ?_⟩
        · apply hCN.mono
          intro q hq
          exact (hfit q hq.1 hq.2.1).1
        · apply hJ.mono
          rintro y ⟨q,hq,rfl⟩
          exact ⟨q,(hfit q hq.1 hq.2.1).2,rfl⟩
        · intro q hq
          exact hl q (hfit q hq.1 hq.2.1).2
        · rintro y ⟨q,hq,rfl⟩
          let Cn : ℝ × ℝ → X := fun z =>
            F ((H d ((T d / (2*Real.pi)*z.2 : ℝ) : AddCircle (T d))).val,
              ⟨min z.1 0, by change min z.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
          have hh : J (Cn q) = q := hl q (hfit q hq.1 hq.2.1).2
          refine ⟨congrArg Cn hh, ?_⟩
          change J (Cn q) ∈ chart.source ∩ (Iic 0 ×ˢ (univ : Set ℝ))
          rw [hh]
          exact hq
      · intro orig hinterior hsmooth hsmoothInv oldChart hcs hcr
        let Cn : ℝ × ℝ → X := fun q =>
          F ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
            ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        apply PhysicalCapOldOverlap.smooth_transitions R rim
          (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) Subtype.val_injective
          (index d) (hR (index d)) hε chart hsourceD Cn ?_ ?_
          orig hinterior oldChart hcs hcr I J ?_ ?_ ?_ hsmooth hsmoothInv
        · intro q hq ht
          have hh := (hreading q hq).trans (ho q ht)
          simpa only [Cn, min_eq_left ht] using hh
        · intro q hq ht
          exact (hreading q hq).trans (hc q ht)
        · apply hCN.mono
          intro q hq
          exact (hfit q hq.1 hq.2.1).1
        · apply hJ.mono
          rintro y ⟨q,hq,rfl⟩
          exact ⟨q,(hfit q hq.1 hq.2.1).2,rfl⟩
        · intro q hq ht
          exact hl q (hfit q hq ht).2
      · intro cart hcs hcr
        let Cn : ℝ × ℝ → X := fun q =>
          F ((H d ((T d / (2*Real.pi)*q.2 : ℝ) : AddCircle (T d))).val,
            ⟨min q.1 0, by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)
        apply PhysicalCapCartesianTransition.smooth_transitions R rim
          (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) Subtype.val_injective
          (index d) (hR (index d)) hε chart hsourceD Cn ?_ ?_ cart hcs hcr
        · intro q hq ht
          have hh := (hreading q hq).trans (ho q ht)
          simpa only [Cn, min_eq_left ht] using hh
        · intro q hq ht
          exact (hreading q hq).trans (hc q ht)
      · refine ⟨?_, ?_⟩
        · intro chart' hsource' hreading'
          refine ⟨?_, hpreconnected, hpreconnectedOld, hunique⟩
          apply PeriodicSeamTransition.contDiffOn_transition Φ ?_ chart chart'
            hsourceD hsource' hreading hreading'
          exact PhysicalCapSeamFibers.seam_map_fiber index T hT H R hR
            (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) d Subtype.val_injective hε hinj Φ ho hc
        · refine ⟨?_, ?_⟩
          · intro q hq
            exact hchartV hq
          · refine ⟨ρ,hρ,?_⟩
            intro q hq hq₁
            exact (hfit q hq hq₁).1

end SteklovLean.ConformalFiniteSourceCaps

/-- info: 'SteklovLean.ConformalFiniteSourceCaps.exists_finite_source_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFiniteSourceCaps.exists_finite_source_caps
