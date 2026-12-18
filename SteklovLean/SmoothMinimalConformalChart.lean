module

public import SteklovLean.MinimalConformalChart
public import SteklovLean.RiemannianSmoothFluxRegularity

@[expose] public section

/-! Upgrade the actual constructed minimal-surface conformal chart to smooth regularity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Bundle Manifold Set Module
open scoped ContDiff Topology BigOperators Matrix
namespace SteklovLean.SmoothMinimalConformalChart
open ImmersionCoordinates ImmersionPullbackMetric ClosableManifold
open MinimalCoordinateChartFlux MinimalCoordinateConjugate MinimalConjugateMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (hF : ContMDiff I 𝓘(ℝ,Ambient3) ∞ F.toFun)
  (b : Basis (Fin 2) ℝ E) (c : M)

include hF in
/-- The exact original ambient scalar is smooth in its actual open interior chart. -/
theorem coordinate_top (a : Fin 3) :
    ContDiffOn ℝ ∞ (chartRep I c (F.immersionCoordinate a)) (chartU I c) := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  intro z hz
  have hin : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I c).symm z :=
    (contMDiffWithinAt_extChartAt_symm_range c (chartU_subset_target I c hz)).contMDiffAt
      (range_mem_nhds_of_mem_chartU I hz)
  exact (((ambientCoordinate a).contMDiff.comp hF).contMDiffAt.comp z hin).contDiffAt.congr_of_eventuallyEq
    (chartRep_eventuallyEq I c (F.immersionCoordinate a) hz) |>.contDiffWithinAt

include hF in
/-- Smoothness of the actual induced inverse-metric flux, not a substituted coefficient field. -/
theorem flux_top (a : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ ∞ (coordinateFlux F b c a i) (chartU I c) := by
  let g := smoothPullbackContMDiffRiemannianMetric F hF
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner,g.contMDiff,fun _ _ _ ↦ rfl⟩
  have hg (x : M) (hx : x ∈ (chartAt H c).source) :
      chartGram I b c x = ImmersionChartFlux.gram F b c x := by
    ext j k
    simp only [chartGram_apply,chartFrameFib,chartFrame_eq_symmL I hx]
    rfl
  have hcoeff (j : Fin 2) : ContDiffOn ℝ ∞
      (fun z ↦ ImmersionFluxDerivatives.fluxCoeff F b c i j ((extChartAt I c).symm z))
      (chartU I c) := by
    apply ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top I b c i j).mono
      (chartU_subset_target I c)).congr
    intro z hz
    have hx : (extChartAt I c).symm z ∈ (chartAt H c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target hz.1
    simp only [RiemannianChartFlux.fluxCoeff,RiemannianChartArea.area,
      ImmersionFluxDerivatives.fluxCoeff,ImmersionChartFlux.area,hg _ hx,Function.comp_apply]
  have hd := (coordinate_top F hF c a).fderiv_of_isOpen (isOpen_chartU I c)
    (m := ∞) (by simp)
  apply ContDiffOn.sum
  intro j _
  exact (hcoeff j).mul (hd.clm_apply contDiffOn_const)

include hF in
/-- Any constructed conjugate with the exact original flux derivative is
smooth on its open domain; its values and derivative are unchanged. -/
theorem conjugate_top (a : Fin 3) {U : Set E} (hU : IsOpen U) (hsub : U ⊆ chartU I c)
    (v : E → ℝ) (hv : ∀ z ∈ U, HasFDerivAt v
      (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) z) z) :
    ContDiffOn ℝ ∞ v U := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  refine ⟨fun z hz ↦ (hv z hz).differentiableAt.differentiableWithinAt,?_⟩
  have hω : ContDiffOn ℝ ∞ (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a)) U :=
    (((flux_top F hF b c a 1).mono hsub).neg.smul contDiffOn_const).add
      (((flux_top F hF b c a 0).mono hsub).smul contDiffOn_const)
  exact hω.congr (fun z hz ↦ (hv z hz).fderiv)
include hF in
/-- Upgrade the identical constructed original conformal coordinate change and
its inverse to smooth regularity, retaining every reading and metric identity. -/
theorem exists_local_conformal_change_top (hE : Module.finrank ℝ E = 2)
    (hminimal : ImmersionMinimalCoordinates.IsMinimalImmersion F hE)
    {z : E} (hz : z ∈ chartU I c) :
    ∃ a : Fin 3, ∃ v : E → ℝ, ∃ e : OpenPartialHomeomorph E (ℝ × ℝ),
      z ∈ e.source ∧ e.source ⊆ chartU I c ∧
      (∀ x, e x = (chartRep I c (F.immersionCoordinate a) x, v x)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source,
        (e x).1 = F.immersionCoordinate a ((extChartAt I c).symm x) ∧
        HasFDerivAt v (PlanarFluxPrimitive.rotatedForm b (coordinateFlux F b c a) x) x ∧
        (∀ j : Fin 2, fderiv ℝ e x (b j) =
          (derivativeMatrix F b c a v x 0 j, derivativeMatrix F b c a v x 1 j)) ∧
        0 < (derivativeMatrix F b c a v x).det ∧
        (derivativeMatrix F b c a v x).det⁻¹ •
          (derivativeMatrix F b c a v x * fluxMatrix F b c ((extChartAt I c).symm x) *
            (derivativeMatrix F b c a v x).transpose) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨a,v,e,hz,hsub,he,hce,hci,hread⟩ :=
    MinimalConformalChart.exists_local_conformal_change F b c hE hminimal hz
  have hvtop : ContDiffOn ℝ ∞ v e.source :=
    conjugate_top F hF b c a e.open_source hsub v (fun x hx ↦ (hread x hx).2.1)
  have hutop : ContDiffOn ℝ ∞ (chartRep I c (F.immersionCoordinate a)) e.source :=
    (coordinate_top F hF c a).mono hsub
  have hefun : (e : E → ℝ × ℝ) = fun x ↦ (chartRep I c (F.immersionCoordinate a) x,v x) := funext he
  have hetop : ContDiffOn ℝ ∞ e e.source := by
    rw [hefun]
    exact hutop.prodMk hvtop
  refine ⟨a,v,e,hz,hsub,he,hetop,?_,hread⟩
  intro y hy
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hu := (hutop.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hv := (hvtop.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hj : 0 < PlanarLocalInverse.jacobian b (chartRep I c (F.immersionCoordinate a)) v x := by
    simpa [PlanarLocalInverse.jacobian,derivativeMatrix,Matrix.det_fin_two] using (hread x hx).2.2.2.1
  have hd : HasFDerivAt e
      (PlanarLocalInverse.pairEquiv b
        (fderiv ℝ (chartRep I c (F.immersionCoordinate a)) x) (fderiv ℝ v x) hj.ne' :
          E →L[ℝ] ℝ × ℝ) x := by
    rw [hefun]
    exact hu.hasFDerivAt.prodMk hv.hasFDerivAt
  exact (e.contDiffAt_symm hy hd (hetop.contDiffAt (e.open_source.mem_nhds hx))).contDiffWithinAt
end SteklovLean.SmoothMinimalConformalChart
/-- info: 'SteklovLean.SmoothMinimalConformalChart.coordinate_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMinimalConformalChart.coordinate_top
/-- info: 'SteklovLean.SmoothMinimalConformalChart.flux_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMinimalConformalChart.flux_top
/-- info: 'SteklovLean.SmoothMinimalConformalChart.conjugate_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMinimalConformalChart.conjugate_top

/-- info: 'SteklovLean.SmoothMinimalConformalChart.exists_local_conformal_change_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothMinimalConformalChart.exists_local_conformal_change_top
