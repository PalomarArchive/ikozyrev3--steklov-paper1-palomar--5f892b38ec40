module

public import SteklovLean.BasisPairJacobian
public import SteklovLean.RiemannianSmoothFluxRegularity

@[expose] public section

/-!
# Smooth compact extensions of intrinsic flux coefficients in pair coordinates

The weak difference-quotient bootstrap is formulated on `ℝ × ℝ`, whereas a
genuine manifold chart has an arbitrary two-dimensional model space `E` and a
chosen basis `b`.  `BasisPairJacobian.toPair b` is the exact linear coordinate
map sending that basis to the two standard pair axes.  A smooth cutoff whose
support remains in the image of the honest interior chart therefore turns the
actual area-weighted inverse metric into a globally smooth compactly supported
coefficient matrix on `ℝ × ℝ`.

On every plateau of the cutoff this extension is literally the geometric flux
matrix, rather than an unrelated extension with matching bounds.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPairSmoothFluxExtension

open ClosableManifold RiemannianChartArea RiemannianChartFlux
open RiemannianSmoothFluxRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)

local notation "L" => BasisPairJacobian.toPair b

/-- The genuine intrinsic flux coefficient, pulled to pair coordinates and
localized before the coordinate map can leave its honest chart domain. -/
def coefficient (χ : ℝ × ℝ → ℝ) (i j : Fin 2) (y : ℝ × ℝ) : ℝ :=
  χ y * fluxCoeff I b c i j
    ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y))

/-- A physical scalar density, including the Riemannian chart area, pulled
to pair coordinates and localized inside the honest chart. -/
def source (χ : ℝ × ℝ → ℝ) (ρ : M → ℝ) (y : ℝ × ℝ) : ℝ :=
  χ y * area I b c
      ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y)) *
    ρ ((extChartAt I c).symm ((BasisPairJacobian.toPair b).symm y))

/-- A cutoff supported in the pair-coordinate image of `chartU` produces a
globally smooth coefficient, including across the boundary of that image. -/
theorem contDiff_coefficient {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ L '' chartU I c)
    (i j : Fin 2) : ContDiff ℝ ∞ (coefficient I b c χ i j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · have hyU : (BasisPairJacobian.toPair b).symm y ∈ chartU I c := by
      obtain ⟨z, hzU, hzy⟩ := hχs hy
      rw [← hzy, (BasisPairJacobian.toPair b).symm_apply_apply]
      exact hzU
    have hfluxE : ContDiffAt ℝ ∞
        ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm)
          ((BasisPairJacobian.toPair b).symm y) :=
      ((contDiffOn_fluxCoeff_top I b c i j).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    have hflux : ContDiffAt ℝ ∞
        (((fluxCoeff I b c i j) ∘ (extChartAt I c).symm) ∘
          (BasisPairJacobian.toPair b).symm) y :=
      hfluxE.comp y (BasisPairJacobian.toPair b).symm.contDiff.contDiffAt
    exact hχ.contDiffAt.mul hflux
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change χ z = 0 at hz
    simp only [coefficient, hz, zero_mul]

/-- Compact support is inherited from the geometric cutoff. -/
theorem hasCompactSupport_coefficient {χ : ℝ × ℝ → ℝ}
    (hχc : HasCompactSupport χ) (i j : Fin 2) :
    HasCompactSupport (coefficient I b c χ i j) :=
  hχc.mul_right

/-- A smooth manifold load becomes a globally smooth pair-coordinate
source after multiplication by a cutoff supported in the genuine chart. -/
theorem contDiff_source {χ : ℝ × ℝ → ℝ} {ρ : M → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ L '' chartU I c)
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    ContDiff ℝ ∞ (source I b c χ ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · have hyU : (BasisPairJacobian.toPair b).symm y ∈ chartU I c := by
      obtain ⟨z, hzU, hzy⟩ := hχs hy
      rw [← hzy, (BasisPairJacobian.toPair b).symm_apply_apply]
      exact hzU
    have hareaE : ContDiffAt ℝ ∞
        ((area I b c) ∘ (extChartAt I c).symm)
          ((BasisPairJacobian.toPair b).symm y) :=
      ((RiemannianSmoothFluxRegularity.contDiffOn_area_top I b c).mono
        (chartU_subset_target I c)).contDiffAt
          ((isOpen_chartU I c).mem_nhds hyU)
    have hρE : ContDiffAt ℝ ∞
        (ρ ∘ (extChartAt I c).symm)
          ((BasisPairJacobian.toPair b).symm y) := by
      have hρOn : ContDiffOn ℝ ∞ (ρ ∘ (extChartAt I c).symm) (chartU I c) := by
        intro z hz
        have hzT : z ∈ (extChartAt I c).target := chartU_subset_target I c hz
        exact (hρ.contMDiffAt.comp_contMDiffWithinAt z
          (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c z hzT)).contDiffWithinAt.mono
            (chartU_subset_target I c)
      exact hρOn.contDiffAt ((isOpen_chartU I c).mem_nhds hyU)
    have hL : ContDiffAt ℝ ∞
        ((BasisPairJacobian.toPair b).symm : (ℝ × ℝ) → E) y :=
      (BasisPairJacobian.toPair b).symm.contDiff.contDiffAt
    have harea := hareaE.comp y hL
    have hload := hρE.comp y hL
    exact (hχ.contDiffAt.mul harea).mul hload
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change χ z = 0 at hz
    simp only [source, hz, zero_mul]

/-- Compact support of the localized source is inherited from its cutoff. -/
theorem hasCompactSupport_source {χ : ℝ × ℝ → ℝ} (hχc : HasCompactSupport χ)
    (ρ : M → ℝ) : HasCompactSupport (source I b c χ ρ) :=
  hχc.mul_right.mul_right

/-- A smooth physical load localized by a compactly supported chart cutoff
is an actual `L²` pair-coordinate source. -/
theorem memLp_source {χ : ℝ × ℝ → ℝ} {ρ : M → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ L '' chartU I c)
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    MeasureTheory.MemLp (source I b c χ ρ) 2 volume :=
  (contDiff_source I b c hχ hχs hρ).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_source I b c hχc ρ)

/-- On a cutoff plateau, the extension equals the genuine pulled-back flux
coefficient as a germ.  Consequently all classical derivatives agree there. -/
theorem coefficient_eventuallyEq {χ : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hχone : χ =ᶠ[𝓝 x] 1) (i j : Fin 2) :
    coefficient I b c χ i j =ᶠ[𝓝 x]
      ((fluxCoeff I b c i j) ∘ (extChartAt I c).symm ∘
        (BasisPairJacobian.toPair b).symm) := by
  filter_upwards [hχone] with y hy
  have hy' : χ y = (1 : ℝ) := by simpa using hy
  simp only [coefficient, hy', one_mul, comp_apply]

/-- The compact extension retains the symmetry of the actual inverse metric
at every point, including where the cutoff vanishes. -/
theorem coefficient_symm (χ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) (i j : Fin 2) :
    coefficient I b c χ i j y = coefficient I b c χ j i y := by
  simp only [coefficient]
  rw [fluxCoeff_symm I b c _ i j]

end SteklovLean.RiemannianPairSmoothFluxExtension

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.contDiff_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.contDiff_coefficient

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.hasCompactSupport_coefficient

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.contDiff_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.contDiff_source

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.hasCompactSupport_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.hasCompactSupport_source

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.memLp_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.memLp_source

/-- info: 'SteklovLean.RiemannianPairSmoothFluxExtension.coefficient_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPairSmoothFluxExtension.coefficient_eventuallyEq
