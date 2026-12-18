module

public import SteklovLean.FullChartBoundaryPrincipalPart
public import SteklovLean.FullChartCompactW12Readings

@[expose] public section

/-!
# Compact control of the boundary cutoff commutator

The ordinary coordinate derivative of the geometric flux is only naturally
available on the open chart.  Its contracted divergence can instead be
written using the induced Christoffel symbols.  The resulting coefficient
extends continuously to the full boundary target and agrees with the
original cutoff commutator almost everywhere on every boundary buffer.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartBoundaryCutoffCommutator

open ImmersionCoordinates BoundaryInteriorAtlas
open FullChartAffineWeakJet
open FullChartFiniteBoundaryCover FullChartBoundaryFrozenNormalizer
open FullChartBoundaryPrincipalPart FullChartInteriorPrincipalPart
open ImmersionMetricDerivatives ImmersionChartFluxCalculus
open InducedLeviCoefficientBounds
open FullChartCompactW12Readings InvariantWeakW22CompactW12Restriction
open LeviCompatibleWeakW22
open AffineHaarWeakTransport HalfSpaceW22Extension HalfSpaceW22SeamClosure
open FullChartBoundaryH2Rellich

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The value coefficient of the cutoff commutator, written with the
boundary-continuous flux matrix. -/
def boundaryCutoffValueCoeff (P : Patch I C) (z : E) : ℝ :=
  ∑ i, ∑ j, boundaryFluxMatrixAt e C F P z i j *
    fderiv ℝ (fun y ↦ fderiv ℝ P.cutoff y (b j)) z (b i)

/-- The first-order coefficient after replacing the contracted flux
derivative by its Christoffel expression. -/
def boundaryCutoffFirstCoeff (P : Patch I C) (k : Fin 2) (z : E) : ℝ :=
  (∑ i, boundaryFluxMatrixAt e C F P z i k *
      fderiv ℝ P.cutoff z (b i)) +
    (∑ j, boundaryFluxMatrixAt e C F P z k j *
      fderiv ℝ P.cutoff z (b j)) +
    P.cutoff z * ∑ i, ∑ l, boundaryFluxMatrixAt e C F P z i l *
      gamma F b (C.centres P.chartIndex) k i l
        ((extChartAt I (C.centres P.chartIndex)).symm z)

/-- The boundary value coefficient is definitionally the old regrouped
coefficient. -/
theorem boundaryCutoffValueCoeff_eq (P : Patch I C) (z : E) :
    boundaryCutoffValueCoeff e C F P z =
      cutoffValueCoeff I b C F P.chartIndex P.cutoff z := by
  rfl

/-- On the honest open chart the Christoffel form of the first coefficient
is exactly the ordinary-derivative form used by weak Leibniz. -/
theorem boundaryCutoffFirstCoeff_eq (P : Patch I C) (k : Fin 2) {z : E}
    (hz : z ∈ ClosableManifold.chartU I (C.centres P.chartIndex)) :
    boundaryCutoffFirstCoeff e C F P k z =
      cutoffFirstCoeff I b C F P.chartIndex P.cutoff k z := by
  have hd := divergence_fluxCoeff_interior F b
    (C.centres P.chartIndex) hz k
  simp only [boundaryCutoffFirstCoeff, cutoffFirstCoeff,
    boundaryFluxMatrixAt, MinimalConjugateMetric.fluxMatrix]
  rw [hd]
  ring

/-- The value coefficient is continuous on the complete extended target,
including the model boundary. -/
theorem boundaryCutoffValueCoeff_continuousOn (P : Patch I C) :
    ContinuousOn (boundaryCutoffValueCoeff e C F P)
      (extChartAt I (C.centres P.chartIndex)).target := by
  have hflux (i j : Fin 2) :=
    boundaryFluxMatrixAt_apply_continuousOn e C F P i j
  have hd2 (i j : Fin 2) : ContinuousOn
      (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ P.cutoff y (b j)) z (b i))
      (extChartAt I (C.centres P.chartIndex)).target :=
    (EuclideanClosable.contDiff_fderiv_apply
      (EuclideanClosable.contDiff_fderiv_apply P.smooth_cutoff (b j))
      (b i)).continuous.continuousOn
  change ContinuousOn (fun z ↦ ∑ i, ∑ j,
    boundaryFluxMatrixAt e C F P z i j *
      fderiv ℝ (fun y ↦ fderiv ℝ P.cutoff y (b j)) z (b i)) _
  have H :=
    (((hflux 0 0).mul (hd2 0 0)).add ((hflux 0 1).mul (hd2 0 1))).add
      (((hflux 1 0).mul (hd2 1 0)).add ((hflux 1 1).mul (hd2 1 1)))
  apply H.congr
  intro z hz
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

private theorem gamma_comp_continuousOn (P : Patch I C) (k i l : Fin 2) :
    ContinuousOn
      (fun z ↦ gamma F b (C.centres P.chartIndex) k i l
        ((extChartAt I (C.centres P.chartIndex)).symm z))
      (extChartAt I (C.centres P.chartIndex)).target := by
  have hγM : ContinuousOn
      (fun p ↦ gamma F b (C.centres P.chartIndex) k i l p)
      (chartAt (EuclideanHalfSpace 2) (C.centres P.chartIndex)).source := by
    have hc :=
      ((halfSpaceBasis e).coord k).toContinuousLinearMap.continuous.comp_continuousOn
        (continuousOn_inducedLeviChristoffel_apply I F b
          (C.centres P.chartIndex) i l)
    apply hc.congr
    intro p hp
    rfl
  apply hγM.comp (continuousOn_extChartAt_symm (C.centres P.chartIndex))
  intro z hz
  simpa only [extChartAt_source] using
    (extChartAt I (C.centres P.chartIndex)).map_target hz

/-- Each Christoffel-regrouped first coefficient is continuous on the full
extended target. -/
theorem boundaryCutoffFirstCoeff_continuousOn (P : Patch I C) (k : Fin 2) :
    ContinuousOn (boundaryCutoffFirstCoeff e C F P k)
      (extChartAt I (C.centres P.chartIndex)).target := by
  have hflux (i j : Fin 2) :=
    boundaryFluxMatrixAt_apply_continuousOn e C F P i j
  have hd (i : Fin 2) : ContinuousOn
      (fun z ↦ fderiv ℝ P.cutoff z (b i))
      (extChartAt I (C.centres P.chartIndex)).target :=
    (EuclideanClosable.contDiff_fderiv_apply P.smooth_cutoff
      (b i)).continuous.continuousOn
  have hγ (i l : Fin 2) := gamma_comp_continuousOn e C F P k i l
  change ContinuousOn (fun z ↦
    (∑ i, boundaryFluxMatrixAt e C F P z i k * fderiv ℝ P.cutoff z (b i)) +
    (∑ j, boundaryFluxMatrixAt e C F P z k j * fderiv ℝ P.cutoff z (b j)) +
    P.cutoff z * ∑ i, ∑ l, boundaryFluxMatrixAt e C F P z i l *
      gamma F b (C.centres P.chartIndex) k i l
        ((extChartAt I (C.centres P.chartIndex)).symm z)) _
  have hfirstA := ((hflux 0 k).mul (hd 0)).add ((hflux 1 k).mul (hd 1))
  have hfirstB := ((hflux k 0).mul (hd 0)).add ((hflux k 1).mul (hd 1))
  have hchrist0 := ((hflux 0 0).mul (hγ 0 0)).add ((hflux 0 1).mul (hγ 0 1))
  have hchrist1 := ((hflux 1 0).mul (hγ 1 0)).add ((hflux 1 1).mul (hγ 1 1))
  have H := (hfirstA.add hfirstB).add
    (P.smooth_cutoff.continuous.continuousOn.mul (hchrist0.add hchrist1))
  apply H.congr
  intro z hz
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]

/-- On a boundary buffer, the new first coefficient equals the original
ordinary-derivative coefficient almost everywhere. -/
theorem boundaryCutoffFirstCoeff_eq_ae (P : Patch I C) (k : Fin 2) :
    boundaryCutoffFirstCoeff e C F P k =ᵐ[μ.restrict P.buffer]
      cutoffFirstCoeff I b C F P.chartIndex P.cutoff k := by
  have hchart := ae_mem_chartU_of_mem_of_subset_target
    e μ (C.centres P.chartIndex) P.buffer_subset_target
  filter_upwards [ae_restrict_of_ae hchart,
    ae_restrict_mem P.compact_buffer.measurableSet] with z hz hzb
  exact boundaryCutoffFirstCoeff_eq e C F P k (hz hzb)

variable (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "A" => C.fullAtlas I

abbrev CW (P : Patch I C) :=
  CompactW12T I μ b rho δ hE A
    (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target)

/-- The boundary-safe cutoff commutator on the compact physical W1,2
carrier.  No pointwise inclusion of the buffer in the open chart is needed. -/
def compactBoundaryCutoffCommutatorOperator (P : Patch I C) :
    CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) P →L[ℝ]
      Lp ℝ 2 (μ.restrict P.buffer) :=
  ((WeakLocalMultiplier.compactMultiplier P.compact_buffer
      ((boundaryCutoffValueCoeff_continuousOn e C F P).mono
        P.buffer_subset_target)).comp
    (compactValueToHaarL2 I μ b C rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target)) +
  ∑ k, (WeakLocalMultiplier.compactMultiplier P.compact_buffer
      ((boundaryCutoffFirstCoeff_continuousOn e C F P k).mono
        P.buffer_subset_target)).comp
    (compactFirstToHaarL2 I μ b C rho δ hE hrho hpos
      P.chartIndex P.compact_buffer P.buffer_subset_target k)

/-- On compatible raw data, the boundary-safe compact operator represents
the original geometric cutoff commutator almost everywhere on the complete
boundary buffer. -/
theorem compactBoundaryCutoffCommutatorOperator_coe_ae_ofCompatible
    (P : Patch I C)
    (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (compactBoundaryCutoffCommutatorOperator e μ C F rho δ hE hrho hpos P
      ⟨u.1⟩ : E → ℝ) =ᵐ[μ.restrict P.buffer]
        cutoffCommutator I μ b C F rho δ hE P.chartIndex P.cutoff u := by
  classical
  let V := compactValueToHaarL2 I μ b C rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target
  let G := fun k ↦ compactFirstToHaarL2 I μ b C rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target k
  let VM := WeakLocalMultiplier.compactMultiplier (μ := μ) P.compact_buffer
    ((boundaryCutoffValueCoeff_continuousOn e C F P).mono P.buffer_subset_target)
  let FM := fun k ↦ WeakLocalMultiplier.compactMultiplier (μ := μ) P.compact_buffer
    ((boundaryCutoffFirstCoeff_continuousOn e C F P k).mono P.buffer_subset_target)
  have hv := compactValueToHaarL2_coe_ae I μ b C rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target ⟨u.1⟩
  have hg0 (k : Fin 2) := compactFirstToHaarL2_coe_ae
    I μ b C rho δ hE hrho hpos P.chartIndex P.compact_buffer
      P.buffer_subset_target k ⟨u.1⟩
  have hcanonical (k : Fin 2) := FullChartCoreJet.stored_eq_canonical
    I μ b C F rho δ hE hrho hpos P.chartIndex u k k
  have hchart := ae_mem_chartU_of_mem_of_subset_target
    e μ (C.centres P.chartIndex) P.buffer_subset_target
  have hg : ∀ᵐ z ∂μ.restrict P.buffer, ∀ k,
      G k ⟨u.1⟩ z = CompatibleInteriorCanonicalReadings.first
        I μ b F rho δ hE C (C.centres P.chartIndex) u k z := by
    rw [ae_all_iff]
    intro k
    filter_upwards [hg0 k, ae_restrict_of_ae (hcanonical k),
      ae_restrict_of_ae hchart,
      ae_restrict_mem P.compact_buffer.measurableSet] with z hgz hcz hUz hz
    exact hgz.trans (hcz (hUz hz)).1
  have hvm := WeakLocalMultiplier.compactMultiplier_coe_ae
    P.compact_buffer
    ((boundaryCutoffValueCoeff_continuousOn e C F P).mono P.buffer_subset_target)
    (V ⟨u.1⟩)
  have hfm : ∀ᵐ z ∂μ.restrict P.buffer, ∀ k,
      FM k (G k ⟨u.1⟩) z =
        boundaryCutoffFirstCoeff e C F P k z * G k ⟨u.1⟩ z := by
    rw [ae_all_iff]
    intro k
    exact WeakLocalMultiplier.compactMultiplier_coe_ae P.compact_buffer
      ((boundaryCutoffFirstCoeff_continuousOn e C F P k).mono
        P.buffer_subset_target) (G k ⟨u.1⟩)
  have hfirstEq : ∀ᵐ z ∂μ.restrict P.buffer, ∀ k,
      boundaryCutoffFirstCoeff e C F P k z =
        cutoffFirstCoeff I b C F P.chartIndex P.cutoff k z := by
    rw [ae_all_iff]
    exact boundaryCutoffFirstCoeff_eq_ae e μ C F P
  have hsum := L2CoefficientFreezing.coeFn_finset_sum_ae
    (μ := μ.restrict P.buffer) Finset.univ
      (fun k : Fin 2 ↦ FM k (G k ⟨u.1⟩))
  have hadd := Lp.coeFn_add (VM (V ⟨u.1⟩))
    (∑ k, FM k (G k ⟨u.1⟩))
  rw [compactBoundaryCutoffCommutatorOperator]
  change ((VM (V ⟨u.1⟩) + ∑ k, FM k (G k ⟨u.1⟩) :
    Lp ℝ 2 (μ.restrict P.buffer)) : E → ℝ) =ᵐ[_] _
  filter_upwards [hadd, hsum, hvm, hfm, hv, hg, hfirstEq] with
      z ha hs hmv hmf hvz hgz hEq
  rw [cutoffCommutator_eq_regrouped]
  rw [ha]
  change (VM (V ⟨u.1⟩) : E → ℝ) z +
    ((∑ k, FM k (G k ⟨u.1⟩) : Lp ℝ 2 (μ.restrict P.buffer)) : E → ℝ) z = _
  rw [hs, hmv, hvz, boundaryCutoffValueCoeff_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hmf k, hEq k, hgz k]

/-- The boundary cutoff commutator composed with the exact compact W1,2
restriction of the quadratic carrier. -/
def quadraticBoundaryCutoffCommutatorOperator (P : Patch I C) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
      Lp ℝ 2 (μ.restrict P.buffer) :=
  (compactBoundaryCutoffCommutatorOperator e μ C F rho δ hE hrho hpos P).fromCompletion.comp
    (quadraticCompactW12Restriction I μ b F rho δ hE A
      (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target))

/-- On every original compatible element, the quadratic factorization still
has the genuine geometric cutoff commutator as its representative. -/
theorem quadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw
    (P : Patch I C) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (quadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos P
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u) : E → ℝ)
      =ᵐ[μ.restrict P.buffer]
        cutoffCommutator I μ b C F rho δ hE P.chartIndex P.cutoff u := by
  rw [quadraticBoundaryCutoffCommutatorOperator,
    ContinuousLinearMap.comp_apply, quadraticCompactW12Restriction_ofRaw,
    ContinuousLinearMap.fromCompletion_apply_coe]
  exact compactBoundaryCutoffCommutatorOperator_coe_ae_ofCompatible
    e μ C F rho δ hE hrho hpos P u

/-- Quantitative compact-remainder bound for the original boundary cutoff
commutator. -/
theorem norm_quadraticBoundaryCutoffCommutatorOperator_le (P : Patch I C)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖quadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos P x‖ ≤
      ‖(compactBoundaryCutoffCommutatorOperator
        e μ C F rho δ hE hrho hpos P).fromCompletion‖ *
      ‖quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C P.chartIndex P.compact_buffer
          P.buffer_subset_target) x‖ := by
  exact (compactBoundaryCutoffCommutatorOperator
    e μ C F rho δ hE hrho hpos P).fromCompletion.le_opNorm _

/-- Zero extension and the genuine centered boundary transport of the
compact cutoff commutator. -/
def centeredBoundaryCutoffCommutatorPostOperator (P : Patch I C) :
    UniformSpace.Completion
      (CW (e := e) (μ := μ) (C := C) (rho := rho) (δ := δ) (hE := hE) P) →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (transportL2 μ (volume : Measure CoordinatePlane)
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)).comp
    ((RestrictedL2ZeroExtension.zeroExtension μ
      P.compact_buffer.measurableSet).toContinuousLinearMap.comp
        (compactBoundaryCutoffCommutatorOperator
          e μ C F rho δ hE hrho hpos P).fromCompletion)

/-- The centered cutoff commutator on the quadratic geometric carrier. -/
def centeredQuadraticBoundaryCutoffCommutatorOperator (P : Patch I C) :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE A →L[ℝ]
      Lp ℝ 2 (volume : Measure CoordinatePlane) :=
  (centeredBoundaryCutoffCommutatorPostOperator
    e μ C F rho δ hE hrho hpos P).comp
      (quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C P.chartIndex P.compact_buffer P.buffer_subset_target))

/-- The centered commutator is controlled by exactly the compact W1,2
remainder used by the global Peetre estimate. -/
theorem norm_centeredQuadraticBoundaryCutoffCommutatorOperator_le
    (P : Patch I C)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE A) :
    ‖centeredQuadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos P x‖ ≤
      ‖centeredBoundaryCutoffCommutatorPostOperator
        e μ C F rho δ hE hrho hpos P‖ *
      ‖quadraticCompactW12Restriction I μ b F rho δ hE A
        (chartRegion I C P.chartIndex P.compact_buffer
          P.buffer_subset_target) x‖ := by
  exact (centeredBoundaryCutoffCommutatorPostOperator
    e μ C F rho δ hE hrho hpos P).le_opNorm _

/-- On original data, the centered compact factorization is the literal
geometric cutoff commutator in the boundary affine coordinates. -/
theorem centeredQuadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw
    (P : Patch I C) (u : CompatibleWeakW22 I b F A μ rho δ hE) :
    (centeredQuadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos P
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u) :
          CoordinatePlane → ℝ) =ᵐ[volume]
      P.buffer.indicator
        (cutoffCommutator I μ b C F rho δ hE
          P.chartIndex P.cutoff u) ∘
        (affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)).symm := by
  have hlocal := quadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw
    e μ C F rho δ hE hrho hpos P u
  have hzero := RestrictedL2ZeroExtension.zeroExtension_coe_ae μ
    P.compact_buffer.measurableSet
    (quadraticBoundaryCutoffCommutatorOperator
      e μ C F rho δ hE hrho hpos P
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u)) hlocal
  have hzero' :
      (((RestrictedL2ZeroExtension.zeroExtension μ
          P.compact_buffer.measurableSet).toContinuousLinearMap
        (quadraticBoundaryCutoffCommutatorOperator
          e μ C F rho δ hE hrho hpos P
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u)) :
          Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ]
        P.buffer.indicator
          (cutoffCommutator I μ b C F rho δ hE
            P.chartIndex P.cutoff u) := by
    simpa using hzero
  have htransport := transportL2_coe_ae μ (volume : Measure CoordinatePlane)
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    ((RestrictedL2ZeroExtension.zeroExtension μ
      P.compact_buffer.measurableSet).toContinuousLinearMap
      (quadraticBoundaryCutoffCommutatorOperator
        e μ C F rho δ hE hrho hpos P
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE A u))) hzero'
  rw [centeredQuadraticBoundaryCutoffCommutatorOperator,
    centeredBoundaryCutoffCommutatorPostOperator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, quadraticCompactW12Restriction_ofRaw,
    ContinuousLinearMap.fromCompletion_apply_coe]
  simpa only [quadraticBoundaryCutoffCommutatorOperator,
    ContinuousLinearMap.comp_apply, quadraticCompactW12Restriction_ofRaw,
    ContinuousLinearMap.fromCompletion_apply_coe] using htransport

end SteklovLean.FullChartBoundaryCutoffCommutator

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffValueCoeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffValueCoeff_eq

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_eq

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffValueCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffValueCoeff_continuousOn

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_continuousOn

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_eq_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.boundaryCutoffFirstCoeff_eq_ae

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.compactBoundaryCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.compactBoundaryCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.compactBoundaryCutoffCommutatorOperator_coe_ae_ofCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.compactBoundaryCutoffCommutatorOperator_coe_ae_ofCompatible

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.quadraticBoundaryCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.quadraticBoundaryCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.quadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.quadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.norm_quadraticBoundaryCutoffCommutatorOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.norm_quadraticBoundaryCutoffCommutatorOperator_le

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.centeredBoundaryCutoffCommutatorPostOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.centeredBoundaryCutoffCommutatorPostOperator

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.centeredQuadraticBoundaryCutoffCommutatorOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.centeredQuadraticBoundaryCutoffCommutatorOperator

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.norm_centeredQuadraticBoundaryCutoffCommutatorOperator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.norm_centeredQuadraticBoundaryCutoffCommutatorOperator_le

/-- info: 'SteklovLean.FullChartBoundaryCutoffCommutator.centeredQuadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryCutoffCommutator.centeredQuadraticBoundaryCutoffCommutatorOperator_coe_ae_ofRaw

end AxiomCheck
