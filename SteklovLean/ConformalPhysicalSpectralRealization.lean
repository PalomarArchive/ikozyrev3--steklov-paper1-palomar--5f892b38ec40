module

public import SteklovLean.ConformalPhysicalH1Domain
public import SteklovLean.ConformalPhysicalGram
public import SteklovLean.ConformalCountingInequalities
public import SteklovLean.ConformalBoundaryL2Infinite

@[expose] public section

/-! # Actual physical Krein realizations on original boundary L²

The reference operator and conormal mode map are the constructed geometric
ones. These realizations keep the physical H¹ domain and smooth graph core.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology LinearPMap
namespace SteklovLean.ConformalPhysicalSpectralRealization
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions FinitePunctureStandingGeometry
open FinitePunctureConformalMetricOverlap FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily FinitePunctureSmoothEmbedding FinitePunctureOldChartGeometry
open ConformalNormalDerivativeFormula ConformalSmoothNormalTrace FullChartAffineWeakJet
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

variable
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))

open ConformalBoundaryChartMeasure ConformalDirichletModelTransport
open FullChartBoundaryParameter FinitePunctureChartedSpace

open FinitePunctureBoundary

open ConformalBoundedDirichletOperator ConformalSmoothNormalTrace

open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2
variable
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q, b ∈ (𝓡∂ 2).boundary M)
    (hμpos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < μ l z)
    (hb : IsCompact ((𝓡∂ 2).boundary M))
local notation "S₀" => ConformalPhysicalDtN.dtn p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "L" => boundedLift p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
local notation "ν" => ConformalBoundaryMeasure.measure (metricAtOne g) hb
local notation "ι" => toL2 (metricAtOne g) hb


local notation "H" => Lp ℝ 2 ν

open ConformalVariableOrderAsymptoticData ConformalPhysicalConormalDecomposition
open ConformalSmoothHarmonicSpace ConformalPhysicalGram ConformalKreinClassification
local notation "D₀" => ConformalPhysicalWeakDtN.operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb
local notation "h₀" => ConformalPhysicalWeakDtN.formBddBelow_zero p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb
variable {order : J → ℕ}
  (D : ConformalGlobalCorrectedModes.Data order R p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)))
local notation "Ψ" => psi g hb D
variable (A : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order)

/-- The literal smooth conormal operator with the physical finite-mode correction. -/
def smoothAction : smoothBoundaryData (M := M) →ₗ[ℝ] smoothBoundaryData (M := M) :=
  S₀ + (normalModes g D).comp
    ((coefficientLinearEquiv J order).toLinearMap.comp (A.comp (coreTranspose ι Ψ)))

/-- The smooth partial operator is defined independently of its closed realization. -/
def smoothOperator : H →ₗ.[ℝ] H :=
  LinearEmbeddedPMap.operator ι ((ι).comp (smoothAction p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A))
    (toL2_injective (metricAtOne g) hb)

variable (hA : A.IsSymmetric)

/-- The geometric reference DtN and actual smooth conormal modes instantiate
the existing compact-resolvent perturbation construction. -/
def operator : PMapSpectral.SteklovOperator (H) :=
  ConformalSpectralRealization.realization (D₀) (h₀) Ψ A hA

local notation "Op" => operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A hA
local notation "Ssm" => smoothAction p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A
local notation "Sop" => smoothOperator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A

theorem domain_eq : (Op).S.domain = (D₀).S.domain := rfl

theorem isSelfAdjoint : IsSelfAdjoint (Op).S := (Op).isSelfAdjoint

theorem hasCore_smooth : (Op).S.HasCore (LinearMap.range (ι)) :=
  ConformalSpectralRealization.realization_hasCore (D₀) (h₀) Ψ A hA _
    (ConformalPhysicalWeakDtN.hasCore_smooth p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb)

theorem smooth_mem_domain (f : smoothBoundaryData (M := M)) : ι f ∈ (Op).S.domain :=
  ConformalPhysicalWeakDtN.smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb f

/-- Equality with the article's smooth finite-mode formula, with its actual physical transpose. -/
theorem smooth_action (f : smoothBoundaryData (M := M)) :
    (Op).S ⟨ι f, smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A hA f⟩ =
      ι (Ssm f) := by
  unfold operator
  rw [ConformalSpectralRealization.realization_apply,
    ConformalPhysicalWeakDtN.smooth_action, psi_apply]
  simp only [smoothAction, LinearMap.add_apply, LinearMap.comp_apply, map_add, coreTranspose]
  rfl

/-- The actual smooth operator is essentially self-adjoint with exactly this closure. -/
theorem closure_eq : (Sop).IsClosable ∧ (Sop).closure = (Op).S :=
  LinearEmbeddedPMap.closure_eq ι ((ι).comp (Ssm)) (toL2_injective (metricAtOne g) hb)
    (Op).S (Op).isClosed
    (smooth_mem_domain p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A hA)
    (smooth_action p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A hA)
    (hasCore_smooth p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D A hA)

theorem formBddBelow : (Op).FormBddBelow (‖A.toContinuousLinearMap‖ * ‖(Ψ).adjoint.comp (Ψ)‖) :=
  ConformalSpectralRealization.realization_formBddBelow (D₀) (h₀) Ψ A hA

theorem counting_inequalities (τ : ℝ) :
    PMapSpectralCounting.count (D₀) τ - SymmetricInertia.nPlus A hA ≤ PMapSpectralCounting.count (Op) τ ∧
      PMapSpectralCounting.count (Op) τ ≤ PMapSpectralCounting.count (D₀) τ + SymmetricInertia.nMinus A hA :=
  ConformalCountingInequalities.counting_inequalities (D₀) (h₀) Ψ A hA τ

theorem negative_count_le : PMapSpectralCounting.count (Op) 0 ≤ SymmetricInertia.nMinus A hA :=
  ConformalCountingInequalities.negative_count_le (D₀) (h₀) Ψ A hA

theorem negative_count_le_rank : PMapSpectralCounting.count (Op) 0 ≤ Module.finrank ℝ (LinearMap.range A) :=
  ConformalCountingInequalities.negative_count_le_rank (D₀) (h₀) Ψ A hA

theorem spectrum_lower_bound {t : ℝ} (ht : t ∈ PMapRealSpectrum.spectrum (Op).S) :
    -(‖A.toContinuousLinearMap‖ * ‖(Ψ).adjoint.comp (Ψ)‖) ≤ t :=
  ConformalSpectralRealization.spectrum_lower_bound (D₀) (h₀) Ψ A hA ht

theorem compact_resolvent : IsCompactOperator ((Op).R : H → H) := (Op).R_compact

/-- Infinite-dimensionality is derived from the original nonempty boundary;
no abstract spectral dimension premise is supplied. -/
theorem exists_spectral_decomposition :
    ∃ σ : ℕ → ℝ, ∃ basis : HilbertBasis ℕ ℝ (H),
      Monotone σ ∧ Filter.Tendsto σ Filter.atTop Filter.atTop ∧
      (∀ n, ∃ hn : basis n ∈ (Op).S.domain, (Op).S ⟨basis n, hn⟩ = σ n • basis n) ∧
      Set.range σ = PMapRealSpectrum.spectrum (Op).S ∧
      (∀ t : ℝ, Nat.card {n : ℕ // σ n = t} = Module.finrank ℝ ((Op).eigenspace t)) := by
  obtain ⟨b, _, hbnd⟩ := hcomponent (Classical.arbitrary M)
  have hinf := ConformalBoundaryL2Infinite.not_finiteDimensional (𝓡∂ 2)
    (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm (metricAtOne g) hb ⟨b, hbnd⟩
  exact ConformalSpectralRealization.exists_spectral_decomposition (D₀) (h₀) Ψ A hA hinf

/-- One original-coordinate H¹ presentation works for every symmetric
finite-rank correction; its construction is independent of the matrix. -/
theorem exists_h1_presentation :
    ∃ P : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm ν,
      ∀ a : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order,
        ∀ ha : a.IsSymmetric, ∀ x : H,
          x ∈ (operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a ha).S.domain ↔ P.IsH1 x := by
  obtain ⟨P, hP, _⟩ := ConformalPhysicalH1Domain.exists_physical_domain_of_geometry
    p R geom hp hpInv g μ hconformal hμ hcomponent hμpos
  exact ⟨P, fun _ _ x ↦ hP x⟩

/-- Construct the modes and a common H¹ domain from the original geometry;
no reference spectral package or ready mode data are inputs. -/
theorem exists_geometric_family (order : J → ℕ) :
    ∃ D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g)) (boundaryRestriction (𝓡∂ 2)),
    ∃ P : ConformalBoundarySobolevPresentation.Presentation (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm ν,
      ∀ a : EuclideanCoefficients J order →ₗ[ℝ] EuclideanCoefficients J order,
        ∀ ha : a.IsSymmetric,
          (∀ x : H, x ∈ (operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a ha).S.domain ↔ P.IsH1 x) ∧
          (smoothOperator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a).IsClosable ∧
          (smoothOperator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a).closure =
            (operator p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a ha).S := by
  obtain ⟨D⟩ := ConformalArticleCorrectedModes.exists_correctedModes
    order p R geom hp hpInv hcomponent g μ hconformal hμ hμpos
  obtain ⟨P, hP⟩ := exists_h1_presentation p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D
  exact ⟨D, P, fun a ha ↦ ⟨hP a ha, closure_eq p R geom hp hpInv g μ hconformal hμ hcomponent hμpos hb D a ha⟩⟩

end SteklovLean.ConformalPhysicalSpectralRealization

/-- info: 'SteklovLean.ConformalPhysicalSpectralRealization.closure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSpectralRealization.closure_eq

/-- info: 'SteklovLean.ConformalPhysicalSpectralRealization.exists_spectral_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSpectralRealization.exists_spectral_decomposition

/-- info: 'SteklovLean.ConformalPhysicalSpectralRealization.exists_geometric_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPhysicalSpectralRealization.exists_geometric_family
