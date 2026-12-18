module

public import SteklovLean.BasisPairJacobian
public import SteklovLean.RiemannianFullChartAffineWeakJet
public import SteklovLean.RiemannianFullChartInteriorPrincipalIdentity

@[expose] public section

/-!
# The coherent intrinsic weak jet in real pair coordinates

This is the `ℝ × ℝ` version of the standard-coordinate jet.  It uses the
same completed geometric carrier and the same seven coherent `L²` slots, but
transports them through `BasisPairJacobian.toPair`.  That coordinate map sends
the selected chart basis to the literal pair axes consumed by the local weak
divergence bootstrap.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianFullChartPairWeakJet

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open AffineHaarWeakTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

/-- The common intrinsic weak jet transported to the product plane. -/
def pairJet :
    X I μ b C rho δ hE →L[ℝ]
      (Lp ℝ 2 (volume : Measure (ℝ × ℝ)) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure (ℝ × ℝ)))) :=
  RiemannianFullChartAffineWeakJet.transportedJet
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ
      volume (BasisPairJacobian.toPair b) 0

def value := (ContinuousLinearMap.fst ℝ _ _).comp
  (pairJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ)

def first (i : Fin 2) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (pairJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ)))

def second (i j : Fin 2) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ Lp ℝ 2 (volume : Measure (ℝ × ℝ))) j).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ Fin 2 → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp
              (pairJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ))))

/-- All four ordered weak identities hold on the whole product plane when
the localization support stays in the interior chart buffer. -/
theorem weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho δ hE) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 volume
      (value I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i j x)
      (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j) univ := by
  have H := RiemannianFullChartAffineWeakJet.transportedJet_weak_univ
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ
      volume (BasisPairJacobian.toPair b) 0 hs x i j
  simpa [value, first, second, pairJet,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    BasisPairJacobian.toPair_basis] using H

/-- The value slots have their declared global `L²` representatives. -/
theorem value_memLp (x : X I μ b C rho δ hE) :
    MemLp (value I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x) 2 volume :=
  Lp.memLp _

theorem first_memLp (x : X I μ b C rho δ hE) (i : Fin 2) :
    MemLp (first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i x) 2 volume :=
  Lp.memLp _

theorem second_memLp (x : X I μ b C rho δ hE) (i j : Fin 2) :
    MemLp (second I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i j x) 2 volume :=
  Lp.memLp _

/-- The local-on-`univ` statement gives the global first weak derivative
identity required by the differentiated divergence equation. -/
theorem hasWeakLineDerivAt_first (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho δ hE) (i : Fin 2) :
    HasWeakLineDerivAt volume
      (value I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i x)
      (Basis.finTwoProd ℝ i) := by
  have H := weak_univ I μ b C rho δ hE hrho hpos n hK hKT ψ hψ hs x i i
  exact fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _)

/-- Every Hessian slot is the global weak derivative of the corresponding
first slot in its second direction. -/
theorem hasWeakLineDerivAt_second (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho δ hE) (i j : Fin 2) :
    HasWeakLineDerivAt volume
      (first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i j x)
      (Basis.finTwoProd ℝ j) := by
  have H := weak_univ I μ b C rho δ hE hrho hpos n hK hKT ψ hψ hs x i j
  exact fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)

/-- On an actual compatible representative, the pair-coordinate slots are
the literal localized scalar, gradient, and Hessian Leibniz readings. -/
theorem coe_ae_ofCompatible
    (u : Raw I μ b C rho δ hE) :
    let x : X I μ b C rho δ hE := u
    let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let L := BasisPairJacobian.toPair b
    ∀ᵐ y ∂volume,
      value I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x y =
        (K.indicator (fun z ↦ ψ z * f z)) (L.symm y) ∧
      (∀ i, first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i x y =
        (K.indicator (fun z ↦ ψ z * g i z +
          f z * fderiv ℝ ψ z (b i))) (L.symm y)) ∧
      ∀ i j, second I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i j x y =
        (K.indicator (fun z ↦ ψ z * s i j z +
          g i z * fderiv ℝ ψ z (b j) +
          g j z * fderiv ℝ ψ z (b i) +
          f z * fderiv ℝ (fun q ↦ fderiv ℝ ψ q (b i)) z (b j)))
            (L.symm y) := by
  have H := RiemannianFullChartAffineWeakJet.transportedJet_coe_ae_ofCompatible
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ
      volume (BasisPairJacobian.toPair b) 0 u
  simpa [value, first, second, pairJet,
    AffineHaarWeakTransport.affine_symm_apply] using H

/-- On a region contained in the carrier compact where the model cutoff is
locally one, the transported value slot is the literal unlocalized physical
scalar reading almost everywhere. -/
theorem value_ae_eq_on_plateau
    {U : Set (ℝ × ℝ)}
    (hUK : ∀ y ∈ U, (BasisPairJacobian.toPair b).symm y ∈ K)
    (hψone : ∀ y ∈ U, ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (u : Raw I μ b C rho δ hE) :
    ∀ᵐ y ∂volume, y ∈ U →
      value I μ b C rho δ hE hrho hpos n hK hKT ψ hψ
          (u : X I μ b C rho δ hE) y =
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm
            ((BasisPairJacobian.toPair b).symm y)) := by
  have H := coe_ae_ofCompatible I μ b C rho δ hE hrho hpos
    n hK hKT ψ hψ u
  filter_upwards [H] with y hy hyU
  have hzK := hUK y hyU
  have hone := (hψone y hyU).self_of_nhds
  rw [hy.1, Set.indicator_of_mem hzK, hone, one_mul]

/-- On a region contained in the carrier compact where the model cutoff is
locally one, the transported first slot is the literal unlocalized physical
gradient reading almost everywhere.  This is the representative bridge used
to replace the physical flux in the local divergence equation. -/
theorem first_ae_eq_on_plateau
    {U : Set (ℝ × ℝ)}
    (hUK : ∀ y ∈ U, (BasisPairJacobian.toPair b).symm y ∈ K)
    (hψone : ∀ y ∈ U, ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (u : Raw I μ b C rho δ hE) (i : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ U →
      first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i
          (u : X I μ b C rho δ hE) y =
        gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i
          ((BasisPairJacobian.toPair b).symm y) := by
  have H := coe_ae_ofCompatible I μ b C rho δ hE hrho hpos n hK hKT ψ hψ u
  filter_upwards [H] with y hy hyU
  let z := (BasisPairJacobian.toPair b).symm y
  have hzK : z ∈ K := hUK y hyU
  have hone := hψone y hyU
  have hval : ψ z = 1 := hone.self_of_nhds
  have hderiv : fderiv ℝ ψ z (b i) = 0 := by
    have hd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hone
    rw [hd]
    simp
  rw [hy.2.1 i]
  rw [Set.indicator_of_mem hzK, hval, hderiv]
  ring

/-- The preceding representative statement combines with weak-derivative
uniqueness to identify the pair first slot with the actual intrinsic covector
on the source chart.  The null set is transported through the genuine Haar
change of coordinates, including its nonunit Jacobian factor. -/
theorem first_ae_eq_physical_on_plateau
    {U : Set (ℝ × ℝ)}
    (hUK : ∀ y ∈ U, (BasisPairJacobian.toPair b).symm y ∈ K)
    (hUchart : ∀ y ∈ U,
      (BasisPairJacobian.toPair b).symm y ∈ ClosableManifold.chartU I (C.centres n))
    (hψone : ∀ y ∈ U, ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1)
    (u : Raw I μ b C rho δ hE) (i : Fin 2) :
    ∀ᵐ y ∂volume, y ∈ U →
      first I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i
          (u : X I μ b C rho δ hE) y =
        InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
          (InvariantWeakW22T.raw I μ b u.1).gradient i
            ((BasisPairJacobian.toPair b).symm y) := by
  let L := BasisPairJacobian.toPair b
  have hslot := first_ae_eq_on_plateau I μ b C rho δ hE hrho hpos
    n hK hKT ψ hψ hUK hψone u i
  have hstored :=
    RiemannianFullChartInteriorPrincipalIdentity.stored_eq_canonical_ae
      I μ b C rho δ hE n hrho.measurable hpos u
  have hq : Measure.QuasiMeasurePreserving L.symm volume μ := by
    refine ⟨L.symm.continuous.measurable, ?_⟩
    have hm := AffineHaarWeakTransport.map_affine volume μ L.symm 0
    have haff : AffineHaarWeakTransport.affine L.symm 0 = L.symm.toHomeomorph := by
      ext y
      simp [AffineHaarWeakTransport.affine_apply]
    rw [haff] at hm
    change Measure.map (⇑L.symm.toHomeomorph) volume ≪ μ
    rw [hm]
    exact Measure.smul_absolutelyContinuous
  have hstoredPair := QuasiMeasurePreserving.ae hq hstored
  filter_upwards [hslot, hstoredPair] with y hy hs hyU
  rw [hy hyU]
  have hzU : L.symm y ∈ ClosableManifold.chartU I (C.centres n) :=
    hUchart y hyU
  have he := (hs hzU i i).1
  simpa only [L, RiemannianCompatibleInteriorCanonicalReadings.first,
    InvariantFieldChartLimits.gradientFieldChartReading] using he

end SteklovLean.RiemannianFullChartPairWeakJet

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.weak_univ

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_first

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.hasWeakLineDerivAt_second

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.coe_ae_ofCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.coe_ae_ofCompatible

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.value_ae_eq_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.value_ae_eq_on_plateau

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.first_ae_eq_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.first_ae_eq_on_plateau

/-- info: 'SteklovLean.RiemannianFullChartPairWeakJet.first_ae_eq_physical_on_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartPairWeakJet.first_ae_eq_physical_on_plateau
