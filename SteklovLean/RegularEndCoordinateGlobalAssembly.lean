module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.RegularEndCoordinateStrongW22
public import SteklovLean.ImmersionMinimalCoordinates

@[expose] public section

/-!
# Global strong-W22 assembly for the ambient coordinates

This module assembles the already proved literal regular-end estimates over a finite family of
ends and a compact core.  Its output is the repository's genuine supplied-connection
`StrongW22T`, and hence its graph-norm completion, for all three ambient coordinate functions.

No weighted integrability, Sobolev membership, coordinate package, or vanishing Laplacian is an
input.  The residual geometric contract consists only of a finite compact/end cover and one
existing `LiteralGraphEndTransport` for each coordinate on each end.  In particular, this file
does not recreate the metric or invariant-Hessian identifications proved in the neighboring
geometry modules.
-/

open Bundle MeasureTheory Set
open scoped ENNReal Manifold Topology ContDiff

noncomputable section

namespace SteklovLean.RegularEndCoordinateGlobalAssembly

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanGraphCarrier
open SteklovLean.RegularEndCoordinateGrowth
open SteklovLean.RegularEndCoordinateGradientNorm
open SteklovLean.RegularEndCoordinateHessianNorm
open SteklovLean.RegularEndCoordinateLiteralIntegrability
open SteklovLean.RegularEndCoordinateStrongW22
open SteklovLean.SecondOrderPre
open SteklovLean.ImmersionCoordinates
open SteklovLean.ImmersionPullbackMetric
open SteklovLean.ImmersionLeviCivita
open SteklovLean.ImmersionMinimalCoordinates

section GenericConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- Source-shaped data for one regular graph end.  The analytic estimates are the literal
regular-end residual and slope estimates; `transport` is the already isolated geometric
identification of this end with the actual surface, separately for each ambient coordinate. -/
structure LiteralRegularGraphEndDatum
    (rho : M → ℝ)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2)
    (F : C2Immersion (M := M) I) where
  R : ℝ
  hR : 0 < R
  f : WithLp 2 (ℝ × ℝ) → ℝ
  hf : ContDiff ℝ 2 f
  a : ℝ
  b0 : ℝ
  C : ℝ × ℝ
  A0 : ℝ
  A2 : ℝ
  Cslope : ℝ
  hA0 : 0 ≤ A0
  hA2 : 0 ≤ A2
  hCslope : 0 ≤ Cslope
  residual_value : ∀ x : exteriorBase R,
    |cartesianRegularResidual f a b0 C x.1| ≤
      A0 / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 2
  residual_hessian : ∀ x : exteriorBase R, ∀ m : Fin 2 → WithLp 2 (ℝ × ℝ),
    |iteratedFDeriv ℝ 2 (cartesianRegularResidual f a b0 C) x.1 m| ≤
      A2 * ‖m 0‖ * ‖m 1‖ / ‖(x : WithLp 2 (ℝ × ℝ))‖ ^ 4
  slope : ∀ p : exteriorCylinderDomain R,
    ‖fderiv ℝ f (exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ≤ Cslope
  transport : ∀ i : Fin 3,
    LiteralGraphEndTransport I μ b hR f rho
      (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ))
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))
      (exteriorCoordinateValue hR f i)
      (exteriorCoordinateGradientNorm hR f i)
      (exteriorCoordinateHessianNorm hR f hf i)

/-- Every datum supplies the exact three literal weighted slots for every ambient coordinate;
this is derived from its regular-end coefficients and not stored in the datum. -/
theorem LiteralRegularGraphEndDatum.literalWeightedSlots
    {rho : M → ℝ} {δ : ℝ}
    {cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p)}
    {hE : Module.finrank ℝ E = 2} {F : C2Immersion (M := M) I}
    (D : LiteralRegularGraphEndDatum I μ b rho cov hE F)
    (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    LiteralGraphCoordinateWeightedSlots D.hR D.f δ
      (exteriorCoordinateValue D.hR D.f i)
      (exteriorCoordinateGradientNorm D.hR D.f i)
      (exteriorCoordinateHessianNorm D.hR D.f D.hf i) := by
  exact actualCoordinateLiteralGraphWeightedSlots
    D.hR hδ D.hA0 D.hA2 D.hCslope D.hf D.residual_value D.residual_hessian D.slope i

/-- A finite family of literal regular ends and one compact core give the three global weighted
slots of one actual ambient coordinate.  Only the displayed cover is global geometry. -/
theorem finiteLiteralGraphEnds_globalWeightedSlots
    [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    {κ : Type*} [Fintype κ]
    (D : κ → LiteralRegularGraphEndDatum I μ b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ i : Fin 3,
      K ∪ ⋃ e : κ, ((D e).transport i).endSet = Set.univ)
    (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) (i : Fin 3) :
    Integrable (fun p ↦ ‖(((F.immersionCoordinate i p : ℝ) : ℂ))‖ ^ 2)
        (MS.mu0 I μ b rho δ) ∧
      Integrable (fun p ↦
        ‖(((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
          (MS.mu1 I μ b rho δ) ∧
      Integrable (fun p ↦
        ‖(((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
          (MS.mu2 I μ b rho δ) := by
  have hcoord2 := F.immersionCoordinate_contMDiff_two i
  have hcoord1 : ContMDiff I 𝓘(ℝ, ℝ) 1 (F.immersionCoordinate i) :=
    hcoord2.of_le (by norm_num)
  have hgrad1 := ContGrad.contMDiff_grad_of_contMDiff_two I hcoord2
  have hvalue : Continuous (fun p ↦ ((F.immersionCoordinate i p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hcoord2.continuous
  have hgradient : Continuous
      (fun p ↦ ((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (ContGrad.continuous_dfNorm_of_contMDiff I hcoord1)
  have hhessian : Continuous
      (fun p ↦ ((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hessianHilbertSchmidtNorm_continuous I hE cov hcov hgrad1)
  have hcore := CoordinateWeightedIntegrability.compactCore_exactWeightedSlots
    I μ b (δ := δ) hrho hrhop hK hvalue hgradient hhessian
  have hend (e : κ) :
      IntegrableOn (fun p ↦ ‖(((F.immersionCoordinate i p : ℝ) : ℂ))‖ ^ 2)
          ((D e).transport i).endSet (MS.mu0 I μ b rho δ) ∧
        IntegrableOn (fun p ↦
          ‖(((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
            ((D e).transport i).endSet (MS.mu1 I μ b rho δ) ∧
        IntegrableOn (fun p ↦
          ‖(((hessianHilbertSchmidtNorm I hE cov
            (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
            ((D e).transport i).endSet (MS.mu2 I μ b rho δ) := by
    have hf1 : ContDiff ℝ 1 (D e).f := (D e).hf.of_le (by norm_num)
    exact actualSurfaceWeightedSlots_on_literalGraphEnd I μ b
      hf1 hvalue hgradient hhessian
      ((D e).literalWeightedSlots I μ b hδ i) ((D e).transport i)
  have hvalueEnds : IntegrableOn
      (fun p ↦ ‖(((F.immersionCoordinate i p : ℝ) : ℂ))‖ ^ 2)
      (⋃ e : κ, ((D e).transport i).endSet) (MS.mu0 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).1)
  have hgradientEnds : IntegrableOn
      (fun p ↦ ‖(((Pointwise.dfNorm I (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
      (⋃ e : κ, ((D e).transport i).endSet) (MS.mu1 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).2.1)
  have hhessianEnds : IntegrableOn
      (fun p ↦
        ‖(((hessianHilbertSchmidtNorm I hE cov (F.immersionCoordinate i) p : ℝ) : ℂ))‖ ^ 2)
      (⋃ e : κ, ((D e).transport i).endSet) (MS.mu2 I μ b rho δ) :=
    integrableOn_finite_iUnion.mpr (fun e ↦ (hend e).2.2)
  constructor
  · have hall := hcore.1.union hvalueEnds
    rw [hcover i, integrableOn_univ] at hall
    exact hall
  constructor
  · have hall := hcore.2.1.union hgradientEnds
    rw [hcover i, integrableOn_univ] at hall
    exact hall
  · have hall := hcore.2.2.union hhessianEnds
    rw [hcover i, integrableOn_univ] at hall
    exact hall

/-- Simultaneous genuine strong-carrier representatives for all three ambient coordinates. -/
theorem exists_all_immersionCoordinates_strongW22T
    [T2Space M]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I)
    {κ : Type*} [Fintype κ]
    (D : κ → LiteralRegularGraphEndDatum I μ b rho cov hE F)
    {K : Set M} (hK : IsCompact K)
    (hcover : ∀ i : Fin 3,
      K ∪ ⋃ e : κ, ((D e).transport i).endSet = Set.univ)
    (hδ : δ ∈ Ioo (-3 : ℝ) (-2 : ℝ)) :
    ∃ xcoT : Fin 3 → StrongW22T I μ b rho δ cov hE hcov,
      ∀ i, StrongW22T.fn I μ b rho δ cov hE hcov (xcoT i) =
        F.immersionCoordinate i := by
  have hexists (i : Fin 3) :
      ∃ v : StrongW22T I μ b rho δ cov hE hcov,
        StrongW22T.fn I μ b rho δ cov hE hcov v = F.immersionCoordinate i :=
    exists_strongW22T_of_globalWeightedSlots I μ b cov hE hcov
      (F.immersionCoordinate_contMDiff_two i)
      (finiteLiteralGraphEnds_globalWeightedSlots I μ b hrho hrhop cov hE hcov F D hK hcover hδ i)
  choose xcoT hxcoT using hexists
  exact ⟨xcoT, hxcoT⟩

/-- The paper-shaped output of the global assembly: dense strong representatives remembering the
actual coordinate functions, together with their images in the kernel of the completed strong
trace-Laplacian. -/
structure CoordinateKernelPackage
    {rho : M → ℝ} {δ : ℝ}
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hE : Module.finrank ℝ E = 2) (hcov : cov.ContMDiffCovariantDerivative 0)
    (F : C2Immersion (M := M) I) where
  xcoT : Fin 3 → StrongW22T I μ b rho δ cov hE hcov
  fn_xcoT : ∀ i, StrongW22T.fn I μ b rho δ cov hE hcov (xcoT i) =
    F.immersionCoordinate i
  xco : Fin 3 → LinearMap.ker
    ((strongW22LaplacianToW02 I μ b rho δ cov hE hcov).toLinearMap)
  xco_coe : ∀ i, (xco i : StrongW22 I μ b rho δ cov hE hcov) =
    (xcoT i : StrongW22 I μ b rho δ cov hE hcov)

end GenericConnection

section MinimalImmersion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

set_option linter.style.haveILetI false in
/-- Minimality kills the genuine strong-core trace-Hessian representative of an ambient
coordinate when the supplied connection is the constructed induced Levi--Civita connection. -/
theorem strongW22TToW02_immersionCoordinate_eq_zero_of_minimal
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    {rho : M → ℝ} {δ : ℝ} (i : Fin 3) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ v : StrongW22T I μ b rho δ (inducedLeviConnection F) hE
        (inducedLeviConnection_contMDiff_zero F),
      StrongW22T.fn I μ b rho δ (inducedLeviConnection F) hE
          (inducedLeviConnection_contMDiff_zero F) v = F.immersionCoordinate i →
      strongW22TToW02 I μ b rho δ (inducedLeviConnection F) hE
          (inducedLeviConnection_contMDiff_zero F) v = 0 := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro v hv
  let hvLap := StrongHilbertSchmidtData.memLaplacianLp_at_shift_two
    I μ b rho δ (inducedLeviConnection F) v.property
      (inducedLeviConnection_contMDiff_zero F)
  change hvLap.toLp _ = 0
  have hz : MemLp (0 : M → ℝ) 2 (MS.mu0 I μ b rho (δ + 2)) := MemLp.zero
  rw [← hz.toLp_zero]
  apply MemLp.toLp_congr hvLap hz
  filter_upwards [] with p
  change CovariantHessian.laplacian I (inducedLeviConnection F)
      (StrongW22T.fn I μ b rho δ (inducedLeviConnection F) hE
        (inducedLeviConnection_contMDiff_zero F) v) p = 0
  rw [hv]
  exact all_coordinateLaplacians_eq_zero_of_minimal F hE hminimal i p

set_option linter.style.haveILetI false in
/-- Paper-shaped endpoint: finite regular ends and the compact core construct all coordinate
elements in the completed strong graph, and minimality places them in the exact kernel of its
completed trace-Laplacian.  The accompanying dense representatives remember the actual coordinate
functions; no `xco`, Sobolev membership, integrability, or zero-Laplacian premise is accepted. -/
noncomputable def coordinateKernelPackageOfFiniteLiteralGraphEnds
    (F : C2Immersion (M := M) I) (hE : Module.finrank ℝ E = 2)
    (hminimal : IsMinimalImmersion F hE)
    {rho : M → ℝ} {δ : ℝ} (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p) :
    let g := pullbackContMDiffRiemannianMetric F
    letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {κ : Type*} [Fintype κ],
      (D : κ → LiteralRegularGraphEndDatum I μ b rho (inducedLeviConnection F) hE F) →
      ∀ {K : Set M}, IsCompact K →
      (∀ i : Fin 3, K ∪ ⋃ e : κ, ((D e).transport i).endSet = Set.univ) →
      δ ∈ Ioo (-3 : ℝ) (-2 : ℝ) →
      CoordinateKernelPackage I μ b (rho := rho) (δ := δ) (inducedLeviConnection F) hE
        (inducedLeviConnection_contMDiff_zero F) F := by
  let g := pullbackContMDiffRiemannianMetric F
  letI : RiemannianBundle (fun q : M ↦ TangentSpace I q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only
  intro κ _ D K hK hcover hδ
  let hexists := exists_all_immersionCoordinates_strongW22T
    I μ b hrho hrhop (inducedLeviConnection F) hE
      (inducedLeviConnection_contMDiff_zero F) F D hK hcover hδ
  let xcoT := Classical.choose hexists
  have hxcoT := Classical.choose_spec hexists
  have hlap (i : Fin 3) :
      strongW22LaplacianToW02 I μ b rho δ (inducedLeviConnection F) hE
          (inducedLeviConnection_contMDiff_zero F)
          (xcoT i : StrongW22 I μ b rho δ (inducedLeviConnection F) hE
            (inducedLeviConnection_contMDiff_zero F)) = 0 := by
    rw [strongW22LaplacianToW02_coe]
    exact strongW22TToW02_immersionCoordinate_eq_zero_of_minimal
      I μ b F hE hminimal i (xcoT i) (hxcoT i)
  let xco : Fin 3 → LinearMap.ker
      ((strongW22LaplacianToW02 I μ b rho δ (inducedLeviConnection F) hE
        (inducedLeviConnection_contMDiff_zero F)).toLinearMap) :=
    fun i ↦ ⟨(xcoT i : StrongW22 I μ b rho δ (inducedLeviConnection F) hE
      (inducedLeviConnection_contMDiff_zero F)), hlap i⟩
  exact
    { xcoT := xcoT
      fn_xcoT := hxcoT
      xco := xco
      xco_coe := fun _ ↦ rfl }

end MinimalImmersion

end SteklovLean.RegularEndCoordinateGlobalAssembly

section AxiomCheck

/-- info: 'SteklovLean.RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum.literalWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGlobalAssembly.LiteralRegularGraphEndDatum.literalWeightedSlots

/-- info: 'SteklovLean.RegularEndCoordinateGlobalAssembly.finiteLiteralGraphEnds_globalWeightedSlots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGlobalAssembly.finiteLiteralGraphEnds_globalWeightedSlots

/-- info: 'SteklovLean.RegularEndCoordinateGlobalAssembly.exists_all_immersionCoordinates_strongW22T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGlobalAssembly.exists_all_immersionCoordinates_strongW22T

/-- info: 'SteklovLean.RegularEndCoordinateGlobalAssembly.strongW22TToW02_immersionCoordinate_eq_zero_of_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGlobalAssembly.strongW22TToW02_immersionCoordinate_eq_zero_of_minimal

/-- info: 'SteklovLean.RegularEndCoordinateGlobalAssembly.coordinateKernelPackageOfFiniteLiteralGraphEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndCoordinateGlobalAssembly.coordinateKernelPackageOfFiniteLiteralGraphEnds

end AxiomCheck
