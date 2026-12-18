module

public import SteklovLean.ConformalCurveCollarInverse
public import SteklovLean.ConformalNormalPatchNeighborhood

@[expose] public section

/-! # Actual neighborhood coverage in regular curve collar coordinates -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Bundle Manifold Set Filter
open scoped Topology ContDiff
namespace SteklovLean.ConformalCurveCollarNeighborhood
open ConformalBoundaryReparameterization ConformalBoundaryParameterImmersion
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
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

open ProductHalfPlaneC1Splice ConformalNormalPatchData ConformalIntrinsicFermiPatch
open CompactOneSidedCollar ConformalSmoothCurveCollar

/-- Every positive half-rectangle of the actual regular curve collar covers
an original-manifold neighborhood of its seam center. The source patch is
centered at that physical point, and its germ is retained explicitly. -/
theorem image_half_rectangle_mem_nhds
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    (hv : ∀ t, mfderiv 𝓘(ℝ,ℝ) I (fun u => (γ u).val) t 1 ≠ 0)
    (s : ℝ) (Q : Data e (extChartAt I (γ s).val (γ s).val) (γ s).val)
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)]
      patch e (extChartAt I (γ s).val (γ s).val) (γ s).val Q.F)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun q => F (curveLift e γ q)) '' (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∈
      𝓝 (γ s).val := by
  let c := (γ s).val
  let z := extChartAt I c c
  have hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s) := by
    refine ⟨mem_chart_source _ _, ?_⟩
    rw [parameter_center]
    exact ⟨by linarith [Q.s_pos],Q.s_pos⟩
  obtain ⟨A, hsA, _, hA, _, _⟩ :=
    ConformalBoundaryParameterInverse.exists_parameter_inverse e z c Q.boundary γ hγ hv hs.1
  have hAs : A s = 0 := by rw [hA]; exact parameter_center e c c
  have h0A : (0 : ℝ) ∈ A.target := hAs ▸ A.map_source hsA
  have hAi : A.symm 0 = s := by rw [← hAs]; exact A.left_inv hsA
  obtain ⟨r, hr, hm, he, _⟩ := ConformalCurveGaussForm.exists_rectangle_data e Q γ hγ hs hg
  let d := min r δ
  have hd : 0 < d := lt_min hr hδ
  let K : Plane → Plane := fun q => (q.1,A.symm q.2)
  have hK : ContinuousAt K ((0,0) : Plane) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := A.symm) (f := Prod.snd)
      (x := ((0,0) : Plane)) (A.continuousAt_symm h0A) continuousAt_snd)
  have hK0 : K (0,0) = (0,s) := Prod.ext rfl hAi
  have hwindow : Ioo (-d) d ×ˢ Ioo (s-d) (s+d) ∈ 𝓝 ((0,s) : Plane) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith,hd⟩,⟨by linarith,by linarith⟩⟩
  have hpre : K ⁻¹' (Ioo (-d) d ×ˢ Ioo (s-d) (s+d)) ∈ 𝓝 ((0,0) : Plane) := by
    apply hK.preimage_mem_nhds
    rwa [hK0]
  have ht : univ ×ˢ A.target ∈ 𝓝 ((0,0) : Plane) :=
    (isOpen_univ.prod A.open_target).mem_nhds ⟨mem_univ _,h0A⟩
  have hn := ConformalNormalPatchNeighborhood.image_inter_mem_nhds e Q
    (mem_nhdsWithin_of_mem_nhds (inter_mem hpre ht))
  have hc : (extChartAt I c).symm z = c :=
    (extChartAt I c).left_inv (mem_extChartAt_source c)
  rw [hc] at hn
  apply Filter.mem_of_superset hn
  rintro y ⟨q,⟨hq,hpreq,htq⟩,rfl⟩
  have hKr : K q ∈ Ioc (-r) 0 ×ˢ Ioo (s-r) (s+r) := by
    have hdr := min_le_left r δ
    exact ⟨⟨by linarith [hpreq.1.1],hq.1.2⟩,
      ⟨by linarith [hpreq.2.1],by linarith [hpreq.2.2]⟩⟩
  have hKd : K q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ) := by
    have hdd := min_le_right r δ
    exact ⟨⟨by linarith [hpreq.1.1],hq.1.2⟩,
      ⟨by linarith [hpreq.2.1],by linarith [hpreq.2.2]⟩⟩
  refine ⟨K q,hKd,?_⟩
  have heq := he hKr
  change F (curveLift e γ (K q)) = Q.F ((K q).1,parameter e z c (γ (K q).2).val) at heq
  change F (curveLift e γ (K q)) = Q.F q
  rw [heq, ← hA]
  dsimp only [K]
  rw [A.right_inv htq.2]
end SteklovLean.ConformalCurveCollarNeighborhood

/-- info: 'SteklovLean.ConformalCurveCollarNeighborhood.image_half_rectangle_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCurveCollarNeighborhood.image_half_rectangle_mem_nhds
