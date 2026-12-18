module

public import SteklovLean.RiemannianFullChartAffineWeakJet
public import SteklovLean.RiemannianChartFlux
public import SteklovLean.FrozenEllipticDistributionH2
public import SteklovLean.L2CoefficientFreezing

@[expose] public section

/-!
# Intrinsic frozen interior H² estimate

The intrinsic compatible weak jet is placed in standard Euclidean coordinates
and fed to the existing constant-coefficient Fourier estimate.  The frozen
matrix is the actual area-weighted inverse Riemannian metric; its ellipticity is
derived from positivity and the determinant-one identity.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFullChartInteriorH2Estimate

open GenuineWeakW22 InvariantWeakW22 BoundaryInteriorAtlas WeakDeriv
open AffineHaarWeakTransport RiemannianChartFlux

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
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (delta : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho delta hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion
  (Raw I μ b C rho delta hE)

/-- The standard Euclidean plane used by the Fourier estimate. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Linear coordinates sending the chosen chart basis to the standard
orthonormal basis. -/
def orthonormalizingEquiv : E ≃L[ℝ] Plane :=
  (b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

omit [MeasurableSpace E] [BorelSpace E] in
theorem orthonormalizingEquiv_basis (i : Fin 2) :
    orthonormalizingEquiv b (b i) =
      (EuclideanSpace.basisFun (Fin 2) ℝ) i := by
  change b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (Equiv.refl _) (b i) = _
  simp only [Module.Basis.equiv_apply, Equiv.refl_apply,
    OrthonormalBasis.coe_toBasis]

/-- The localized intrinsic seven-slot jet in standard Euclidean
coordinates. -/
def standardJet :
    X I μ b C rho delta hE →L[ℝ]
      (Lp ℝ 2 (volume : Measure Plane) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure Plane)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane))) :=
  RiemannianFullChartAffineWeakJet.transportedJet
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
      volume (orthonormalizingEquiv b) 0

def value := (ContinuousLinearMap.fst ℝ _ _).comp
  (standardJet I μ b C rho delta hE hrho hpos n hK hKT ψ hψ)

def first (i : Fin 2) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (standardJet I μ b C rho delta hE hrho hpos n hK hKT ψ hψ)))

def second (i j : Fin 2) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ Lp ℝ 2 (volume : Measure Plane)) j).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ Fin 2 → Lp ℝ 2 (volume : Measure Plane)) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            ((ContinuousLinearMap.snd ℝ _ _).comp
              (standardJet I μ b C rho delta hE hrho hpos n hK hKT ψ hψ))))

/-- All four standard-coordinate weak second derivative identities hold on
the whole plane. -/
theorem weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho delta hE) (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 volume
      (value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j) univ := by
  have H := RiemannianFullChartAffineWeakJet.transportedJet_weak_univ
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
      volume (orthonormalizingEquiv b) 0 hs x i j
  simpa [value, first, second, standardJet,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    orthonormalizingEquiv_basis] using H

/-- The standard-coordinate intrinsic jet has one common compact support. -/
theorem zero_ae_outside (x : X I μ b C rho delta hE) :
    ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ affine (orthonormalizingEquiv b) 0 '' K →
        value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x y = 0 ∧
        (∀ i, first I μ b C rho delta hE hrho hpos
          n hK hKT ψ hψ i x y = 0) ∧
        ∀ i j, second I μ b C rho delta hE hrho hpos
          n hK hKT ψ hψ i j x y = 0 := by
  have H := RiemannianFullChartAffineWeakJet.transportedJet_zero_ae_outside
    I μ b C rho hE hrho hpos n hK hKT ψ hψ
      volume (orthonormalizingEquiv b) 0 x
  simpa [value, first, second, standardJet,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using H

/-- The genuine intrinsic flux matrix frozen at a chart point. -/
def frozenFluxMatrix (z : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  RiemannianChartFlux.fluxMatrix I b (C.centres n)
    ((extChartAt I (C.centres n)).symm z)

theorem frozenFluxMatrix_symm (z : E) :
    frozenFluxMatrix I b C n z 1 0 = frozenFluxMatrix I b C n z 0 1 :=
  RiemannianChartFlux.fluxCoeff_symm I b (C.centres n) _ 1 0

theorem frozenFluxMatrix_det
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) :
    (frozenFluxMatrix I b C n z).det = 1 := by
  have hp : (extChartAt I (C.centres n)).symm z ∈
      (chartAt H (C.centres n)).source := by
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres n)).map_target (hKU hz).1
  exact RiemannianChartFlux.det_fluxMatrix I b (C.centres n) _ hp

/-- Positivity and determinant one give the exact hypotheses of the reused
frozen Fourier estimate, with one explicit trace bound. -/
theorem exists_frozenSymbol_bounds
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      (∀ ξ : Plane, 0 ≤ FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ)
        (frozenFluxMatrix I b C n z) ξ) ∧
      ∀ ξ : Plane, ‖ξ‖ ^ 2 ≤ C₀ *
        FrozenEllipticDistributionH2.quadraticSymbol
          (EuclideanSpace.basisFun (Fin 2) ℝ)
          (frozenFluxMatrix I b C n z) ξ := by
  let p := (extChartAt I (C.centres n)).symm z
  let A := frozenFluxMatrix I b C n z
  have hp : p ∈ (chartAt H (C.centres n)).source := by
    simpa only [p, extChartAt_source] using
      (extChartAt I (C.centres n)).map_target (hKU hz).1
  have hpd : A.PosDef := by
    simpa only [A, frozenFluxMatrix] using
      RiemannianChartFlux.flux_posDef I b (C.centres n) p hp
  have hq0 (ξ : Plane) :
      0 ≤ FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ := by
    let η : Fin 2 → ℝ := fun i ↦
      inner ℝ ξ ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
    have h := hpd.posSemidef.dotProduct_mulVec_nonneg η
    rw [FrozenEllipticDistributionH2.quadraticSymbol_eq_iterated_sum]
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Finset.mul_sum, mul_assoc] using h
  let C₀ := max (A 0 0 + A 1 1) 1
  have hC₀ : 1 ≤ C₀ := le_max_right _ _
  have hell (ξ : Plane) : ‖ξ‖ ^ 2 ≤ C₀ *
      FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ) A ξ := by
    have htrace := FrozenEllipticDistributionH2.norm_sq_le_trace_mul_quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ) A
      (by simpa only [A] using frozenFluxMatrix_symm I b C n z)
      (by
        have hd := frozenFluxMatrix_det
          I b C n (K := K) hKU z hz
        simpa only [A] using hd) ξ
    exact htrace.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (hq0 ξ))
  refine ⟨C₀, hC₀, ?_, ?_⟩
  · simpa only [A] using hq0
  · simpa only [A] using hell

/-- The four intrinsic Hessian readings satisfy the reused quantitative
frozen-coefficient H² estimate on the standard plane. -/
theorem exists_sum_norm_second_le_frozen
    (hs : tsupport ψ ⊆ interior K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (x : X I μ b C rho delta hE) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      (∑ ij : Fin 2 × Fin 2,
        ‖second I μ b C rho delta hE hrho hpos
          n hK hKT ψ hψ ij.1 ij.2 x‖) ≤
        4 * ((2 * Real.pi) ^ 2 * C₀) *
          (‖value I μ b C rho delta hE hrho hpos
              n hK hKT ψ hψ x‖ +
            ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
              ‖L2CoefficientFreezing.frozenRealReading
                (frozenFluxMatrix I b C n z)
                (second I μ b C rho delta hE hrho hpos
                  n hK hKT ψ hψ · · x)‖) := by
  obtain ⟨C₀, hC₀, hq0, hell⟩ :=
    exists_frozenSymbol_bounds I b C n (K := K) hKU z hz
  let T := affine (orthonormalizingEquiv b) 0
  have hTK : IsCompact (T '' K) := hK.image T.continuous
  have hweak : ∀ i j, HasWeakSecondLineDerivAt volume
      (value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j) := by
    intro i j
    have H := weak_univ I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ hs x i j
    exact ⟨fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _),
      fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)⟩
  have hbound := FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix
    (EuclideanSpace.basisFun (Fin 2) ℝ) (frozenFluxMatrix I b C n z) hTK
    (value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x)
    (first I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · x)
    (second I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · · x)
    (zero_ae_outside I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ x)
    hweak hq0 C₀ hC₀ hell
    (FrozenEllipticDistributionH2.inverseBesselSymbol_hasTemperateGrowth
      (EuclideanSpace.basisFun (Fin 2) ℝ)
      (frozenFluxMatrix I b C n z) hq0)
  rw [← L2CoefficientFreezing.complexify_frozenRealReading,
    RealLaplacianH2.norm_complexifyL2] at hbound
  exact ⟨C₀, hC₀, hbound⟩

/-- A prescribed ellipticity constant controls the frozen estimate uniformly
for every vector in the completed intrinsic carrier.  Keeping the constant
explicit allows the localization radius to be chosen afterwards. -/
theorem uniform_sum_norm_second_le_frozen_of_symbol_bounds
    (hs : tsupport ψ ⊆ interior K)
    (z : E)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hq0 : ∀ ξ : Plane, 0 ≤ FrozenEllipticDistributionH2.quadraticSymbol
      (EuclideanSpace.basisFun (Fin 2) ℝ)
      (frozenFluxMatrix I b C n z) ξ)
    (hell : ∀ ξ : Plane, ‖ξ‖ ^ 2 ≤ C₀ *
      FrozenEllipticDistributionH2.quadraticSymbol
        (EuclideanSpace.basisFun (Fin 2) ℝ)
        (frozenFluxMatrix I b C n z) ξ) :
    ∀ x : X I μ b C rho delta hE,
      (∑ ij : Fin 2 × Fin 2,
        ‖second I μ b C rho delta hE hrho hpos
          n hK hKT ψ hψ ij.1 ij.2 x‖) ≤
        4 * ((2 * Real.pi) ^ 2 * C₀) *
          (‖value I μ b C rho delta hE hrho hpos
              n hK hKT ψ hψ x‖ +
            ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
              ‖L2CoefficientFreezing.frozenRealReading
                (frozenFluxMatrix I b C n z)
                (second I μ b C rho delta hE hrho hpos
                  n hK hKT ψ hψ · · x)‖) := by
  intro x
  let T := affine (orthonormalizingEquiv b) 0
  have hTK : IsCompact (T '' K) := hK.image T.continuous
  have hweak : ∀ i j, HasWeakSecondLineDerivAt volume
      (value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j) := by
    intro i j
    have H := weak_univ I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ hs x i j
    exact ⟨fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _),
      fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)⟩
  have hbound := FrozenEllipticDistributionH2.sum_norm_second_le_frozen_matrix
    (EuclideanSpace.basisFun (Fin 2) ℝ) (frozenFluxMatrix I b C n z) hTK
    (value I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x)
    (first I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · x)
    (second I μ b C rho delta hE hrho hpos n hK hKT ψ hψ · · x)
    (zero_ae_outside I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ x)
    hweak hq0 C₀ hC₀ hell
    (FrozenEllipticDistributionH2.inverseBesselSymbol_hasTemperateGrowth
      (EuclideanSpace.basisFun (Fin 2) ℝ)
      (frozenFluxMatrix I b C n z) hq0)
  rw [← L2CoefficientFreezing.complexify_frozenRealReading,
    RealLaplacianH2.norm_complexifyL2] at hbound
  exact hbound

/-- One frozen ellipticity constant works for all completed intrinsic inputs. -/
theorem exists_uniform_sum_norm_second_le_frozen
    (hs : tsupport ψ ⊆ interior K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ x : X I μ b C rho delta hE,
        (∑ ij : Fin 2 × Fin 2,
          ‖second I μ b C rho delta hE hrho hpos
            n hK hKT ψ hψ ij.1 ij.2 x‖) ≤
          4 * ((2 * Real.pi) ^ 2 * C₀) *
            (‖value I μ b C rho delta hE hrho hpos
                n hK hKT ψ hψ x‖ +
              ‖ExplicitLaplacianH2.laplacianCoefficient‖ *
                ‖L2CoefficientFreezing.frozenRealReading
                  (frozenFluxMatrix I b C n z)
                  (second I μ b C rho delta hE hrho hpos
                    n hK hKT ψ hψ · · x)‖) := by
  obtain ⟨C₀, hC₀, hq0, hell⟩ :=
    exists_frozenSymbol_bounds I b C n (K := K) hKU z hz
  exact ⟨C₀, hC₀,
    uniform_sum_norm_second_le_frozen_of_symbol_bounds
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ
        hs z C₀ hC₀ hq0 hell⟩

end SteklovLean.RiemannianFullChartInteriorH2Estimate

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.weak_univ

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.zero_ae_outside

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_frozenSymbol_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_frozenSymbol_bounds

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_sum_norm_second_le_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_sum_norm_second_le_frozen

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.uniform_sum_norm_second_le_frozen_of_symbol_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.uniform_sum_norm_second_le_frozen_of_symbol_bounds

/-- info: 'SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_uniform_sum_norm_second_le_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFullChartInteriorH2Estimate.exists_uniform_sum_norm_second_le_frozen
