module

public import SteklovLean.ConformalRetainedSourceFermi
public import SteklovLean.ConformalIntrinsicFermiPatch

@[expose] public section

/-! A single source-constructed witness retains the metric, flow, normal chart,
original Fermi map and inverse, and the exact original flow identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalNormalPatchData
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- Data retained from one actual geometric construction. Existence is proved
below from the original smooth boundary geometry, not assumed. -/
structure Data (z : E) (c : M) where
  target : z ∈ (extChartAt I c).target
  boundary : z ∈ frontier (range I)
  A : Plane → ℝ
  B : Plane → ℝ
  C : Plane → ℝ
  U : Set Plane
  open_U : IsOpen U
  nonempty_U : U.Nonempty
  zero_U : ((0,0) : Plane) ∈ U
  g : letI : ChartedSpace Plane U := regionChartedSpace U open_U nonempty_U
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U open_U nonempty_U
      ContMDiffRiemannianMetric 𝓘(ℝ, Plane) ∞ Plane
        (fun p : U => TangentSpace 𝓘(ℝ, Plane) p)
  metric : letI : ChartedSpace Plane U := regionChartedSpace U open_U nonempty_U
      letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U open_U nonempty_U
      ∀ p : U, g.inner p = tensor A B C p.1
  rho : ℝ
  rho_pos : 0 < rho
  region : Ioc (-rho) 0 ×ˢ Ioo (-rho) rho ⊆ U
  maps_target : MapsTo (reflectedPoint b z) (Ioc (-rho) 0 ×ˢ Ioo (-rho) rho)
    (extChartAt I c).target
  coeff_A : EqOn A (entry I b c z 0 0) (Ioc (-rho) 0 ×ˢ Ioo (-rho) rho)
  coeff_B : EqOn B (fun p => -entry I b c z 0 1 p) (Ioc (-rho) 0 ×ˢ Ioo (-rho) rho)
  coeff_C : EqOn C (entry I b c z 1 1) (Ioc (-rho) 0 ×ˢ Ioo (-rho) rho)
  W : Set Plane
  open_W : IsOpen W
  zero_W : ((0,0) : Plane) ∈ W
  beta : Plane → Plane × Plane
  smooth_beta : ContDiffOn ℝ ∞ beta W
  initial : ∀ θ, (0,θ) ∈ W → beta (0,θ) = initialPhase e z c θ
  ode : ∀ p ∈ W, (beta p).1 ∈ U ∧ HasDerivAt (fun t => beta (t,p.2))
    ((beta p).2, -(regionConnection U open_U nonempty_U g ⟨(0,0),zero_U⟩
      (beta p).1 (beta p).2 (beta p).2)) p.1
  s : ℝ
  s_pos : 0 < s
  F : Plane → M
  G : M → Plane
  a : Plane → ℝ
  flow_identity : ∀ p, F p = (extChartAt I c).symm (reflectedPoint b z (beta p).1)
  smooth_a : ContDiffOn ℝ ∞ a (Ioo (-s) s ×ˢ Ioo (-s) s)
  positive_a : ∀ p ∈ Ioo (-s) s ×ˢ Ioo (-s) s, 0 < a p
  smooth_F : ContMDiffOn 𝓘(ℝ, Plane) I ∞ F (Ioc (-s) 0 ×ˢ Ioo (-s) s)
  injective_F : InjOn F (Ioc (-s) 0 ×ˢ Ioo (-s) s)
  trace_F : ∀ θ ∈ Ioo (-s) s, F (0,θ) = physicalPoint e z c θ
  source_F : ∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s,
    F p ∈ (chartAt (EuclideanHalfSpace 2) c).source
  neighborhood : F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s) ∈ 𝓝 ((extChartAt I c).symm z)
  smooth_G : ContMDiffOn I 𝓘(ℝ, Plane) ∞ G (F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s))
  left_inverse : ∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s, G (F p) = p
  right_inverse : ∀ q ∈ F '' (Ioc (-s) 0 ×ˢ Ioo (-s) s), F (G q) = q
  gauss : ∀ p ∈ Ioc (-s) 0 ×ˢ Ioo (-s) s, ∀ v w : Plane,
    inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-s) 0 ×ˢ Ioo (-s) s) p v)
      (mfderivWithin 𝓘(ℝ, Plane) I F (Ioc (-s) 0 ×ˢ Ioo (-s) s) p w) =
      v.1*w.1 + a p*v.2*w.2

/-- The data object is constructed from original geometry; all its fields
are supplied by the same previously constructed region metric and flow. -/
theorem nonempty_data (z : E) (c : M)
    (hz : z ∈ (extChartAt I c).target) (hb : z ∈ frontier (range I)) :
    Nonempty (Data e z c) := by
  obtain ⟨ε,A,B,C,U,hU,hne,h0,ρ,hρ,hρε,hρsub,hρU,hρmap,hε,hA,hB,hC,hg⟩ :=
    ConformalRetainedSourceFermi.exists_retained_source_fermi e z c hz hb
  letI : ChartedSpace Plane U := regionChartedSpace U hU hne
  letI : IsManifold 𝓘(ℝ, Plane) ∞ U := regionIsManifold U hU hne
  obtain ⟨g,W,β,φ,r,hmetric,hW,h0W,hβ,hinit,hode,hφ,hφ0,hsub,hf,hi,hr,hrε,hrect,hparam,
    a,ha,hapos,hform,s,F,G,hflow,hs,has,hpos,hsmooth,hinj,htrace,hsource,hnhds,hG,hleft,hright,hgauss⟩ := hg
  exact ⟨{
    target := hz, boundary := hb, A := A, B := B, C := C, U := U,
    open_U := hU, nonempty_U := hne, zero_U := h0, g := g, metric := hmetric,
    rho := ρ, rho_pos := hρ, region := hρU, maps_target := hρmap,
    coeff_A := fun _ hp => hA (hρsub hp), coeff_B := fun _ hp => hB (hρsub hp),
    coeff_C := fun _ hp => hC (hρsub hp), W := W, open_W := hW, zero_W := h0W,
    beta := β, smooth_beta := hβ, initial := hinit, ode := hode,
    s := s, s_pos := hs, F := F, G := G, a := a, flow_identity := hflow,
    smooth_a := has, positive_a := hpos, smooth_F := hsmooth, injective_F := hinj,
    trace_F := htrace, source_F := hsource, neighborhood := hnhds,
    smooth_G := hG, left_inverse := hleft, right_inverse := hright, gauss := hgauss }⟩

end SteklovLean.ConformalNormalPatchData

/-- info: 'SteklovLean.ConformalNormalPatchData.nonempty_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalNormalPatchData.nonempty_data
