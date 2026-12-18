module

public import SteklovLean.RiemannianFixedZeroTraceConormal
public import SteklovLean.RiemannianPoissonGreenFormula
public import SteklovLean.BoundaryEnergyCutoffRegion

@[expose] public section

/-!
# Physical Green formula retained by a zero-trace Poisson patch

This module closes the existential seam between the compact Green witness of
the boundary `W²²` argument and the physical sourced Green formula.  The
inner coefficient cutoff is chosen by geometry; it is not an extra premise.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFixedZeroTracePoissonGreen

open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits RiemannianChartFlux RiemannianChartArea
open FullChartBoundaryParameter RiemannianChartConormal
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "ν" => volume.restrict upperHalfPlane

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]

/-- The same compact Green witness carries a zero value trace, a locally
`L²` physical conormal, the actual sourced flux divergence, and the full
Green formula on a nonempty boundary neighborhood. -/
structure PoissonGreenConormalData (c : M) (z : E) (S : Set M) (ρ : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (z₀ : CoordinatePlane) (s : ℝ) where
  χ : CoordinatePlane → ℝ
  O : Set CoordinatePlane
  χ_smooth : ContDiff ℝ ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support : tsupport χ ⊆ Metric.ball z₀ s
  O_open : IsOpen O
  center_mem : z₀ ∈ O
  O_subset : O ⊆ Metric.ball z₀ s
  χ_one : ∀ x ∈ O, χ x = 1
  H : Fin 2 → Fin 2 → CoordinatePlane → ℝ
  Q : UpperGreenW22Data (fun x ↦ χ x * v x)
    (fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i))
    (fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
      (coordinateAxis i) (coordinateAxis j))
  first_support : ∀ i, tsupport
    (LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)) ⊆ tsupport χ
  second_support : ∀ i j, tsupport
    (LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
      (coordinateAxis i) (coordinateAxis j)) ⊆ tsupport χ
  value_zero : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ O → Q.valueTrace t = 0
  reading_memLp : ∀ (K : Set ℝ), IsCompact K → K ⊆ parameterDomain e z c →
    MemLp (RiemannianFixedZeroTraceConormal.reading e c z Q) 2 (volume.restrict K)
  interval : ∃ ε : ℝ, 0 < ε ∧ Icc (-ε) ε ⊆ parameterDomain e z c ∧
    (∀ t ∈ Icc (-ε) ε, boundaryPoint t ∈ O) ∧
    MemLp (RiemannianFixedZeroTraceConormal.reading e c z Q) 2
      (volume.restrict (Icc (-ε) ε))
  a : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  a_smooth : ContDiff ℝ ∞ a
  a_compact : HasCompactSupport a
  U_open : IsOpen U
  center_mem_U : z₀ ∈ U
  U_subset : U ⊆ O
  U_target : ∀ x ∈ U ∩ upperHalfPlane,
    (T z).symm x ∈ (extChartAt (I e) c).target
  a_one : ∀ x ∈ U, a x = 1
  first_reading : ∀ x ∈ U ∩ upperHalfPlane, ∀ i,
    LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i) x =
      gradientFieldChartReading (I e) (b e) c G i ((T z).symm x)
  coefficient_regular :
    let A := fun i j x ↦ a x * fluxCoeff (I e) (b e) c i j
      ((extChartAt (I e) c).symm ((T z).symm x))
    ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane
  coefficient_compact :
    let A := fun i j x ↦ a x * fluxCoeff (I e) (b e) c i j
      ((extChartAt (I e) c).symm ((T z).symm x))
    ∀ i j, HasCompactSupport (A i j)
  source_memLp :
    let K := tsupport a ∩ upperHalfPlane
    let rawSource := fun x ↦ area (I e) (b e) c
      ((extChartAt (I e) c).symm ((T z).symm x)) *
      (S.indicator ρ) ((extChartAt (I e) c).symm ((T z).symm x))
    let R := K.indicator (fun x ↦ a x * rawSource x)
    MemLp R 2 ν
  formula :
    let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
      (coordinateAxis i) (coordinateAxis j)
    let K := tsupport a ∩ upperHalfPlane
    let A := fun i j x ↦ a x * fluxCoeff (I e) (b e) c i j
      ((extChartAt (I e) c).symm ((T z).symm x))
    let rawSource := fun x ↦ area (I e) (b e) c
      ((extChartAt (I e) c).symm ((T z).symm x)) *
      (S.indicator ρ) ((extChartAt (I e) c).symm ((T z).symm x))
    let R := K.indicator (fun x ↦ a x * rawSource x)
    (∀ᵐ x ∂ν, x ∈ U →
      HalfSpaceLocalFluxDivergence.divergence A q r x = -R x) ∧
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x ∂ν) =
        (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * Q.firstTrace j t)) *
          φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν

/-- Regard a source supported on `S` as a global load.  This changes only
its presentation: `univ.indicator (S.indicator ρ)` is definitionally reduced
by `simp` to the original physical source `S.indicator ρ`.  All geometric,
trace, flux and Green witnesses are retained verbatim. -/
def PoissonGreenConormalData.globalizeSource
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s) :
    PoissonGreenConormalData e c z Set.univ (S.indicator ρ) G v J z₀ s := by
  refine { D with source_memLp := ?_, formula := ?_ }
  · simpa only [Set.indicator_univ] using D.source_memLp
  · simpa only [Set.indicator_univ] using D.formula

@[simp] theorem PoissonGreenConormalData.globalizeSource_a
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s) :
    D.globalizeSource.a = D.a := rfl

@[simp] theorem PoissonGreenConormalData.globalizeSource_U
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s) :
    D.globalizeSource.U = D.U := rfl

/-- Every boundary parameter retained by the physical Poisson plateau is a
valid parameter for the actual inverse boundary chart.  The construction
already proves this target condition; the data structure retains it so later
physical conormal identifications do not need a new chart-domain hypothesis. -/
theorem PoissonGreenConormalData.parameter_mem_of_boundary_mem_U
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s t : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s)
    (htU : boundaryPoint t ∈ D.U) :
    t ∈ parameterDomain e z c := by
  change linePoint e z t ∈ (extChartAt (I e) c).target
  rw [linePoint_eq_inverse_affine]
  exact D.U_target (boundaryPoint t) ⟨htU, by simp [upperHalfPlane, boundaryPoint]⟩

/-- The retained Poisson Green formula is valid for compact tests which are
only `C¹` on the closed half-plane.  This is the exact regularity supplied by
pulling back a physical `C¹` function through a boundary chart. -/
theorem PoissonGreenConormalData.formula_c1
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s)
    (φ : CoordinatePlane → ℝ) (hφ : ContDiffOn ℝ 1 φ upperHalfPlane)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ D.U) :
    let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
    let K := tsupport D.a ∩ upperHalfPlane
    let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e) c i j
      ((extChartAt (I e) c).symm ((T z).symm x))
    let rawSource := fun x ↦ area (I e) (b e) c
      ((extChartAt (I e) c).symm ((T z).symm x)) *
      (S.indicator ρ) ((extChartAt (I e) c).symm ((T z).symm x))
    let R := K.indicator (fun x ↦ D.a x * rawSource x)
    (∫ x, ∑ i, ∑ j, A i j x * q j x * withinPartial φ i x ∂ν) =
      (∫ t, (-(∑ j, A 0 j (boundaryPoint t) * D.Q.firstTrace j t)) *
        φ (boundaryPoint t)) + ∫ x, R x * φ x ∂ν := by
  have hformula := D.formula
  have hA := D.coefficient_regular
  dsimp only at hformula hA ⊢
  exact HalfSpaceLocalFluxDivergence.green_of_divergence D.Q _ hA _
    hformula.1 hφ hφc hφU

/-- Propositional existence wrapper for the retained physical Green data. -/
def PoissonGreenConormalOn (c : M) (z : E) (S : Set M) (ρ : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (z₀ : CoordinatePlane) (s : ℝ) : Prop :=
  Nonempty (PoissonGreenConormalData e c z S ρ G v J z₀ s)

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)] in
/-- Geometry chooses an inner coefficient cutoff inside the Green plateau
and the valid physical chart, then the intrinsic Poisson equation supplies
the sourced divergence and Green formula for that very Green witness. -/
theorem exists_poisson_green_conormal
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
    ∀ (S : Set M), IsCompact S → ∀ ρ : M → ℝ, MemLp ρ 2 (μ.restrict S) →
    ∀ (c : M) (z : E), z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) c).target →
    ∀ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      (∀ w : DirichletEnergySeminorm.Test (I e) μ,
        Integrable (fun p ↦ G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) μ w) p)) μ ∧
        (∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) μ w) p) ∂μ) =
          ∫ p in S, ρ p * DirichletEnergySeminorm.fn (I e) μ w p ∂μ) →
    ∀ {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ},
      (∀ x i, J i x = gradientFieldChartReading
        (I e) (b e) c G i ((T z).symm x)) →
      z₀ = (T z) z →
      RiemannianFixedZeroTraceConormal.GreenConormalOn
        e c z v J z₀ s →
      PoissonGreenConormalOn e c z S ρ G v J z₀ s := by
  intro instMetric instContinuous instContDiff μ S hS ρ hρ c z hz hzT G hphys
    v J z₀ s hJ hz₀ hgreen
  obtain ⟨χ, O, hrest⟩ := hgreen
  have hχ := hrest.1
  have hχc := hrest.2.1
  have hχs := hrest.2.2.1
  have hO := hrest.2.2.2.1
  have hz₀O := hrest.2.2.2.2.1
  have hOs := hrest.2.2.2.2.2.1
  have hone := hrest.2.2.2.2.2.2.1
  have hpacket := hrest.2.2.2.2.2.2.2
  obtain ⟨H, hpacket⟩ := hpacket
  dsimp only at hpacket
  obtain ⟨Q, hq, hr, hzero, hreading, hε⟩ := hpacket
  obtain ⟨_r, _D, _K, Uc, η, _hr, _hD, _hK, _hconv, _hKT,
    hUc, hη, hηc, hηU, hηone, _hηrange, _hd, hchart, _hshift⟩ :=
    BoundaryEnergyCutoffRegion.exists_region e c z hzT hz
  have hzUc : (T z) z ∈ Uc := by
    apply hηU
    apply subset_tsupport η
    exact Function.mem_support.mpr (by rw [hηone.eq_of_nhds]; norm_num)
  let W := O ∩ Uc
  have hW : IsOpen W := hO.inter hUc
  have hz₀W : z₀ ∈ W := ⟨hz₀O, hz₀.symm ▸ hzUc⟩
  obtain ⟨a, _Da, ha, hac, haW, haone, _harange, _hDa, _hda⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := z₀)) hW
      (singleton_subset_iff.mpr hz₀W)
  let U := interior {x | a x = 1} ∩ W
  have hU : IsOpen U := isOpen_interior.inter hW
  have hz₀U : z₀ ∈ U := ⟨mem_interior_iff_mem_nhds.mpr
    (haone z₀ (mem_singleton z₀)), hz₀W⟩
  have hUO : U ⊆ O := fun _ hx ↦ hx.2.1
  have haU (x : CoordinatePlane) (hx : x ∈ U) : a x = 1 := by
    have hxset : x ∈ {y : CoordinatePlane | a y = 1} := interior_subset hx.1
    exact hxset
  have hWT (x : CoordinatePlane) (hx : x ∈ W ∩ upperHalfPlane) :
      (T z).symm x ∈ (extChartAt (I e) c).target := by
    apply hchart ((T z).symm x)
    · exact FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2
    · simpa only [Homeomorph.apply_symm_apply] using hx.1.2
  let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
  let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
    (coordinateAxis i) (coordinateAxis j)
  have hread (x : CoordinatePlane) (hx : x ∈ U ∩ upperHalfPlane) (i : Fin 2) :
      q i x = gradientFieldChartReading (I e) (b e) c G i ((T z).symm x) := by
    have hxO : x ∈ O := hUO hx.1
    have hlocal : χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      exact hone y hy
    exact (LocalWeakSecondCutoff.first_eq_of_eventually_one v (J i)
      (coordinateAxis i) hlocal).trans (hJ x i)
  let A := fun i j x ↦ a x * fluxCoeff (I e) (b e) c i j
    ((extChartAt (I e) c).symm ((T z).symm x))
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    RiemannianRobinGreenLocalization.coefficient_regular
      e c z hW hWT a ha haW i j
  have hAc (i j : Fin 2) : HasCompactSupport (A i j) := hac.mul_right
  have hformula := RiemannianPoissonGreenFormula.of_physical_solution
    (E := E) (M := M) e g S hS ρ c z hz hρ G hphys
      (v := fun x ↦ χ x * v x) (J := q) (H := r) Q
      (W := W) (O := U) hW hU (fun _ hx ↦ hx.2) hWT
      a ha hac haW haU (by
        intro i
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro hxU
        exact hread x ⟨hxU, hx⟩ i)
  exact ⟨{
    χ := χ
    O := O
    χ_smooth := hχ
    χ_compact := hχc
    χ_support := hχs
    O_open := hO
    center_mem := hz₀O
    O_subset := hOs
    χ_one := hone
    H := H
    Q := Q
    first_support := hq
    second_support := hr
    value_zero := hzero
    reading_memLp := hreading
    interval := hε
    a := a
    U := U
    a_smooth := ha
    a_compact := hac
    U_open := hU
    center_mem_U := hz₀U
    U_subset := hUO
    U_target := fun x hx ↦ hWT x ⟨hx.1.2, hx.2⟩
    a_one := haU
    first_reading := hread
    coefficient_regular := hA
    coefficient_compact := hAc
    source_memLp := hformula.1
    formula := hformula.2 }⟩

omit [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)] in
/-- The sourced Poisson Green packet can use two nested cutoffs fixed before
the physical solution: `χ` creates the zero-trace Green packet and `a`
localizes its metric flux.  The returned structure records literal equality
with all four prescribed geometric objects. -/
theorem exists_poisson_green_conormal_with_fixed_cutoffs
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let μ := Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)
    ∀ (S : Set M), IsCompact S → ∀ ρ : M → ℝ, MemLp ρ 2 (μ.restrict S) →
    ∀ (c : M) (z : E), z ∈ frontier (range (I e)) →
      z ∈ (extChartAt (I e) c).target →
    ∀ G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ,
      (∀ w : DirichletEnergySeminorm.Test (I e) μ,
        Integrable (fun p ↦ G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) μ w) p)) μ ∧
        (∫ p, G p (ContGrad.grad (I e)
          (DirichletEnergySeminorm.fn (I e) μ w) p) ∂μ) =
          ∫ p in S, ρ p * DirichletEnergySeminorm.fn (I e) μ w p ∂μ) →
    ∀ {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
      {z₀ : CoordinatePlane} {s : ℝ},
      (∀ x i, J i x = gradientFieldChartReading
        (I e) (b e) c G i ((T z).symm x)) →
      z₀ = (T z) z →
    ∀ (χ : CoordinatePlane → ℝ) (O : Set CoordinatePlane),
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Metric.ball z₀ s → IsOpen O → z₀ ∈ O →
      O ⊆ Metric.ball z₀ s → (∀ x ∈ O, χ x = 1) →
      RiemannianFixedZeroTraceConormal.GreenConormalWithFixedCutoff
        e c z v J χ O →
    ∀ (W : Set CoordinatePlane), IsOpen W → z₀ ∈ W → W ⊆ O →
      (∀ x ∈ W ∩ upperHalfPlane,
        (T z).symm x ∈ (extChartAt (I e) c).target) →
    ∀ (a : CoordinatePlane → ℝ), ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ W →
    ∀ (U : Set CoordinatePlane), IsOpen U → z₀ ∈ U → U ⊆ W →
      (∀ x ∈ U, a x = 1) →
      ∃ D : PoissonGreenConormalData e c z S ρ G v J z₀ s,
        D.χ = χ ∧ D.O = O ∧ D.a = a ∧ D.U = U := by
  intro instMetric instContinuous instContDiff μ S hS ρ hρ c z hz hzT G hphys
    v J z₀ s hJ hz₀ χ O hχ hχc hχs hO hz₀O hOs hone hgreen
    W hW hz₀W hWO hWT a ha hac haW U hU hz₀U hUW haU
  obtain ⟨H, hpacket⟩ := hgreen
  dsimp only at hpacket
  obtain ⟨Q, hq, hr, hzero, hreading, hε⟩ := hpacket
  let q := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
  let r := fun i j ↦ LocalWeakSecondCutoff.second χ v (J i) (J j) (H i j)
    (coordinateAxis i) (coordinateAxis j)
  have hUO : U ⊆ O := hUW.trans hWO
  have hread (x : CoordinatePlane) (hx : x ∈ U ∩ upperHalfPlane) (i : Fin 2) :
      q i x = gradientFieldChartReading (I e) (b e) c G i ((T z).symm x) := by
    have hxO : x ∈ O := hUO hx.1
    have hlocal : χ =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      exact hone y hy
    exact (LocalWeakSecondCutoff.first_eq_of_eventually_one v (J i)
      (coordinateAxis i) hlocal).trans (hJ x i)
  let A := fun i j x ↦ a x * fluxCoeff (I e) (b e) c i j
    ((extChartAt (I e) c).symm ((T z).symm x))
  have hA (i j : Fin 2) : ContDiffOn ℝ 1 (A i j) upperHalfPlane :=
    RiemannianRobinGreenLocalization.coefficient_regular
      e c z hW hWT a ha haW i j
  have hAc (i j : Fin 2) : HasCompactSupport (A i j) := hac.mul_right
  have hformula := RiemannianPoissonGreenFormula.of_physical_solution
    (E := E) (M := M) e g S hS ρ c z hz hρ G hphys
      (v := fun x ↦ χ x * v x) (J := q) (H := r) Q
      (W := W) (O := U) hW hU hUW hWT
      a ha hac haW haU (by
        intro i
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro hxU
        exact hread x ⟨hxU, hx⟩ i)
  let D : PoissonGreenConormalData e c z S ρ G v J z₀ s := {
    χ := χ
    O := O
    χ_smooth := hχ
    χ_compact := hχc
    χ_support := hχs
    O_open := hO
    center_mem := hz₀O
    O_subset := hOs
    χ_one := hone
    H := H
    Q := Q
    first_support := hq
    second_support := hr
    value_zero := hzero
    reading_memLp := hreading
    interval := hε
    a := a
    U := U
    a_smooth := ha
    a_compact := hac
    U_open := hU
    center_mem_U := hz₀U
    U_subset := hUO
    U_target := fun x hx ↦ hWT x ⟨hUW hx.1, hx.2⟩
    a_one := haU
    first_reading := hread
    coefficient_regular := hA
    coefficient_compact := hAc
    source_memLp := hformula.1
    formula := hformula.2 }
  exact ⟨D, rfl, rfl, rfl, rfl⟩

end SteklovLean.RiemannianFixedZeroTracePoissonGreen

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal_with_fixed_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal_with_fixed_cutoffs

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData.formula_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData.formula_c1

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData.parameter_mem_of_boundary_mem_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData.parameter_mem_of_boundary_mem_U
