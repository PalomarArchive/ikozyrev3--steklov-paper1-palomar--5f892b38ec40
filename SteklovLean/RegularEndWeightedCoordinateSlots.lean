module

public import SteklovLean.RegularEndCutoffWeight
public import SteklovLean.ImmersionFrameWeightedGeometry

@[expose] public section

/-!
# Local weighted coordinate slots for independently framed regular ends

The common paper weight is supplied by its proved radial identity on each
constructed end. All three local L² slots are derived from C² geometry and
regular-end estimates, then expressed using the original induced geometry.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace SteklovLean.RegularEndWeightedCoordinateSlots

open ImmersionCoordinates ImmersionPullbackMetric ImmersionLeviCivita
open ImmersionEuclideanFrame ImmersionFrameWeightedGeometry
open RegularEndCoordinateAutomaticAssembly RegularEndCoordinateGlobalAssembly
open RegularEndCoordinateStrongW22 RegularEndGraphTransportConstructor
open RegularEndCoordinateLiteralIntegrability RegularEndCoordinateGrowth
open RegularEndCompactCore RegularEndFramedConstruction RegularEndCutoffWeight
open SecondOrderPre

abbrev GraphBase := WithLp 2 (ℝ × ℝ)

variable {H M : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ GraphBase H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I)

/-- Retarget automatic geometric transport to any weight agreeing with the
planar radius on this end; no integrability or derivative package is assumed. -/
def literalDatumWithWeight (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) (rho : M → ℝ)
    (hrho : ∀ p ∈ D.identification.toSmooth.toImmersed.endSet,
      rho p = immersionPlanarRadius F p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    LiteralRegularGraphEndDatum I (volume : Measure GraphBase)
      RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis rho
      (inducedLeviConnection F) hE F := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  dsimp only
  let DL := D.toLiteralRegularGraphEndDatum I hE
  refine { DL with transport := fun i ↦ ?_ }
  let T := DL.transport i
  refine { T with rho_chart := ?_ }
  intro p
  rw [hrho (T.chart p : M) (T.chart p).2]
  exact T.rho_chart p

/-- The weight replacement keeps the same geometric end subset. -/
theorem literalDatumWithWeight_endSet (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) (rho : M → ℝ)
    (hrho : ∀ p ∈ D.identification.toSmooth.toImmersed.endSet,
      rho p = immersionPlanarRadius F p) (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ((literalDatumWithWeight F hE D rho hrho).transport i).endSet =
      D.identification.toSmooth.toImmersed.endSet := by
  rfl

/-- The value, differential and covariant Hessian have their required local
weighted L² integrability under the actual induced volume. -/
theorem coordinate_memLp_on_end (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) (rho : M → ℝ)
    (hrho : ∀ p ∈ D.identification.toSmooth.toImmersed.endSet,
      rho p = immersionPlanarRadius F p)
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let U := D.identification.toSmooth.toImmersed.endSet
    MemLp (F.immersionCoordinate i) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ)).restrict U) ∧
      MemLp (inducedDifferentialNorm F (F.immersionCoordinate i)) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ + 2)).restrict U) ∧
      MemLp (inducedHessianNorm F hE (F.immersionCoordinate i)) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ + 4)).restrict U) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : IsContMDiffRiemannianBundle I 1 GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let DL := literalDatumWithWeight F hE D rho hrho
  have hc := F.immersionCoordinate_contMDiff_two i
  have hc1 : ContMDiff I 𝓘(ℝ, ℝ) 1 (F.immersionCoordinate i) :=
    hc.of_le (by norm_num)
  have hd := ContGrad.continuous_dfNorm_of_contMDiff I hc1
  have hh := hessianHilbertSchmidtNorm_continuous I hE (inducedLeviConnection F)
    (inducedLeviConnection_contMDiff_zero F) (ContGrad.contMDiff_grad_of_contMDiff_two I hc)
  have hs := actualSurfaceWeightedSlots_on_literalGraphEnd I (volume : Measure GraphBase) b
    (DL.hf.of_le (by norm_num)) (Complex.continuous_ofReal.comp hc.continuous)
    (Complex.continuous_ofReal.comp hd) (Complex.continuous_ofReal.comp hh)
    (DL.literalWeightedSlots I volume b hδ i) (DL.transport i)
  have hU : (DL.transport i).endSet = D.identification.toSmooth.toImmersed.endSet :=
    literalDatumWithWeight_endSet F hE D rho hrho i
  rw [hU] at hs
  change MemLp (F.immersionCoordinate i) 2 ((MS.mu0 I volume b rho δ).restrict _) ∧
    MemLp (Pointwise.dfNorm I (F.immersionCoordinate i)) 2
      ((MS.mu1 I volume b rho δ).restrict _) ∧
    MemLp (hessianHilbertSchmidtNorm I hE (inducedLeviConnection F)
      (F.immersionCoordinate i)) 2 ((MS.mu2 I volume b rho δ).restrict _)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hc.continuous.aestronglyMeasurable).2
    simpa only [IntegrableOn, Function.comp_apply, Complex.norm_real] using hs.1
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).2
    simpa only [IntegrableOn, Function.comp_apply, Complex.norm_real] using hs.2.1
  · apply (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).2
    simpa only [IntegrableOn, Function.comp_apply, Complex.norm_real] using hs.2.2

/-- Every independently framed end supplies all three coordinate slots with
the one global paper weight and the original immersion's measure and norms.
The scalar functions here are the frame coordinates, still awaiting their
affine assembly into the original coordinates. -/
theorem framed_coordinate_memLp_on_end (hE : Module.finrank ℝ GraphBase = 2)
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R < S)
    (hS : 2 * R₀ e ≤ S) {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    let G := postcompose F (D e).frame
    let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
    let U := (framedDatum (D e) hRS).identification.toSmooth.toImmersed.endSet
    let rho := globalWeight D R₀
    MemLp (G.immersionCoordinate i) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ)).restrict U) ∧
      MemLp (inducedDifferentialNorm F (G.immersionCoordinate i)) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ + 2)).restrict U) ∧
      MemLp (inducedHessianNorm F hE (G.immersionCoordinate i)) 2
        ((inducedWeightedMeasure F volume b rho (2 * δ + 4)).restrict U) := by
  have hs := coordinate_memLp_on_end (postcompose F (D e).frame) hE
    (framedDatum (D e) hRS) (globalWeight D R₀)
    (fun p hp ↦ globalWeight_on_framedDatum D R₀ hdisj e hR₀ hRS hS hp) hδ i
  dsimp only at hs ⊢
  rw [inducedWeightedMeasure_postcompose, inducedWeightedMeasure_postcompose,
    inducedWeightedMeasure_postcompose, inducedDifferentialNorm_postcompose,
    inducedHessianNorm_postcompose F (D e).frame hE
      ((postcompose F (D e).frame).immersionCoordinate_contMDiff_two i)] at hs
  exact hs

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [T2Space M] [IsManifold I ∞ M] in
/-- The positive cylindrical chart lies beyond planar radius one. -/
theorem one_lt_planarRadius_on_end (D : C2RegularGraphEndDatum I F)
    {p : M} (hp : p ∈ D.identification.toSmooth.toImmersed.endSet) :
    1 < immersionPlanarRadius F p := by
  let q : D.identification.toSmooth.toImmersed.endSet := ⟨p, hp⟩
  let x := (D.identification.toSmooth.toImmersed.chart I D.hf.continuous).symm q
  have hr := D.identification.toSmooth.toImmersed.immersionPlanarRadius_chart
    I D.hf.continuous x
  have hx : (D.identification.toSmooth.toImmersed.chart I D.hf.continuous x : M) = p := by
    simp [x, q]
  rw [hx] at hr
  rw [hr]
  exact Real.one_lt_exp_iff.mpr x.2

/-- Constants are locally L² in the scalar slot. The required finiteness is
derived from the two planar coordinate slots, so affine translations cost
no additional geometric or integrability assumption. -/
theorem constant_memLp_on_end (hE : Module.finrank ℝ GraphBase = 2)
    (D : C2RegularGraphEndDatum I F) (rho : M → ℝ)
    (hrho : ∀ p ∈ D.identification.toSmooth.toImmersed.endSet,
      rho p = immersionPlanarRadius F p)
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (c : ℝ) :
    MemLp (fun _ : M ↦ c) 2
      ((inducedWeightedMeasure F volume
        RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis rho (2 * δ)).restrict
          D.identification.toSmooth.toImmersed.endSet) := by
  have h0 := (coordinate_memLp_on_end F hE D rho hrho hδ 0).1
  have h1 := (coordinate_memLp_on_end F hE D rho hrho hδ 1).1
  have hOne : MemLp (fun _ : M ↦ (1 : ℝ)) 2
      ((inducedWeightedMeasure F volume
        RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis rho (2 * δ)).restrict
          D.identification.toSmooth.toImmersed.endSet) := by
    apply (h0.norm.add h1.norm).mono' continuous_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem D.identification.toSmooth.toImmersed.endSet_open.measurableSet]
      with p hp
    change ‖(1 : ℝ)‖ ≤ ‖F.immersionCoordinate 0 p‖ + ‖F.immersionCoordinate 1 p‖
    rw [norm_one]
    apply (one_lt_planarRadius_on_end F D hp).le.trans
    unfold immersionPlanarRadius
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_abs (F.immersionCoordinate 0 p), sq_abs (F.immersionCoordinate 1 p),
        mul_nonneg (abs_nonneg (F.immersionCoordinate 0 p))
          (abs_nonneg (F.immersionCoordinate 1 p))]
  simpa only [Pi.smul_def, smul_eq_mul, mul_one] using hOne.const_smul c

/-- The original scalar coordinate has its actual local weighted L² slot,
including the constant translation of an independently chosen end frame. -/
theorem original_coordinate_value_memLp_on_end (hE : Module.finrank ℝ GraphBase = 2)
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (e : κ) (hR₀ : 0 < R₀ e) {S : ℝ} (hRS : (D e).R < S)
    (hS : 2 * R₀ e ≤ S) {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    MemLp (F.immersionCoordinate i) 2
      ((inducedWeightedMeasure F volume RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
        (globalWeight D R₀) (2 * δ)).restrict
          (framedDatum (D e) hRS).identification.toSmooth.toImmersed.endSet) := by
  let G := postcompose F (D e).frame
  let a := frameCoefficient (D e).frame.symm i
  have hsum := memLp_finsetSum Finset.univ (fun j _ ↦
    ((framed_coordinate_memLp_on_end F hE D R₀ hdisj e hR₀ hRS hS hδ j).1).const_smul (a j))
  have hc := constant_memLp_on_end G hE (framedDatum (D e) hRS) (globalWeight D R₀)
    (fun p hp ↦ globalWeight_on_framedDatum D R₀ hdisj e hR₀ hRS hS hp) hδ
    (ambientCoordinate i ((D e).frame.symm 0))
  dsimp only [G] at hc
  rw [inducedWeightedMeasure_postcompose] at hc
  have heq : F.immersionCoordinate i = fun p ↦
      (∑ j, a j * G.immersionCoordinate j p) + ambientCoordinate i ((D e).frame.symm 0) := by
    funext p
    exact immersionCoordinate_from_postcompose F (D e).frame i p
  rw [heq]
  exact hsum.add hc

/-- Finite independently framed regular ends and properness give the global
scalar L² slot of each original coordinate for the constructed paper weight.
The larger compact core and the truncated ends are constructed in the proof. -/
theorem original_coordinate_value_memLp (hE : Module.finrank ℝ GraphBase = 2)
    {κ : Type*} [Fintype κ] (D : κ → ExteriorRegularGraphEnd F) (R₀ : κ → ℝ)
    (hdisj : Pairwise (fun e d ↦ Disjoint (D e).endSet (D d).endSet))
    (hDR : ∀ e, (D e).R < R₀ e) (hR₀ : ∀ e, 1 < R₀ e)
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ e, (D e).endSet = Set.univ)
    {δ : ℝ} (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    MemLp (F.immersionCoordinate i) 2
      (inducedWeightedMeasure F volume RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
        (globalWeight D R₀) (2 * δ)) := by
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle GraphBase (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := RegularEndGraph.polarCoordinateOrthonormalBasis.toBasis
  let rho := globalWeight D R₀
  have hRS : ∀ e, (D e).R < 2 * R₀ e := by
    intro e
    have := hDR e
    have := hR₀ e
    linarith
  obtain ⟨K', hK', _, hcover'⟩ := exists_compact_core_with_framed_data
    D (fun e ↦ 2 * R₀ e) hRS hproper hK hcover
  have hc := (F.immersionCoordinate_contMDiff_two i).continuous
  have hcC := Complex.continuous_ofReal.comp hc
  have hcoreC := (CoordinateWeightedIntegrability.compactCore_exactWeightedSlots
    I (volume : Measure GraphBase) b (δ := δ)
    (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
    (fun p ↦ zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun e ↦ (hR₀ e).le) p))
    hK' hcC hcC hcC).1
  have hcore : IntegrableOn (fun p ↦ ‖F.immersionCoordinate i p‖ ^ 2) K'
      (MS.mu0 I volume b rho δ) := by
    simpa only [Function.comp_apply, Complex.norm_real] using hcoreC
  have hends : IntegrableOn (fun p ↦ ‖F.immersionCoordinate i p‖ ^ 2)
      (⋃ e, (framedDatum (D e) (hRS e)).identification.toSmooth.toImmersed.endSet)
      (MS.mu0 I volume b rho δ) := by
    apply integrableOn_finite_iUnion.mpr
    intro e
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1
      (original_coordinate_value_memLp_on_end F hE D R₀ hdisj e
        (zero_lt_one.trans (hR₀ e)) (hRS e) le_rfl hδ i)
  have hall := hcore.union hends
  rw [hcover', integrableOn_univ] at hall
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 hall

end SteklovLean.RegularEndWeightedCoordinateSlots

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.literalDatumWithWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.literalDatumWithWeight

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.literalDatumWithWeight_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.literalDatumWithWeight_endSet

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.coordinate_memLp_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.coordinate_memLp_on_end

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.framed_coordinate_memLp_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.framed_coordinate_memLp_on_end

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.one_lt_planarRadius_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.one_lt_planarRadius_on_end

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.constant_memLp_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.constant_memLp_on_end

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.original_coordinate_value_memLp_on_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.original_coordinate_value_memLp_on_end

/-- info: 'SteklovLean.RegularEndWeightedCoordinateSlots.original_coordinate_value_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndWeightedCoordinateSlots.original_coordinate_value_memLp
