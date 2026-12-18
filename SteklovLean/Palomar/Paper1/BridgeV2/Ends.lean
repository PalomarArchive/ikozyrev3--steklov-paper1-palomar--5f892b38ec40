module
public import SteklovLean.Palomar.Paper1.BridgeV2.Metric
public import SteklovLean.IntrinsicRegularEndDefinition
public import SteklovLean.ConformalArticleAsymptoticExtraction
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Manifold Bundle Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [Nonempty M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)

abbrev endCharts := fun j : Fin L ↦ (G.ends j).chart
abbrev endRadii := fun j : Fin L ↦ Real.exp (-(G.ends j).t₀)

def commonRadius : ℝ := (1 + ∑ j : Fin L, (endRadii G j)⁻¹)⁻¹

theorem commonRadius_pos : 0 < commonRadius G := by
  unfold commonRadius endRadii
  positivity

theorem commonRadius_lt (j : Fin L) : commonRadius G < endRadii G j := by
  have hn : ∀ i : Fin L, 0 ≤ (endRadii G i)⁻¹ := fun i ↦ (inv_pos.mpr (Real.exp_pos _)).le
  have hs : (endRadii G j)⁻¹ ≤ ∑ i : Fin L, (endRadii G i)⁻¹ :=
    Finset.single_le_sum (fun i _ ↦ hn i) (Finset.mem_univ j)
  have hpos : 0 < 1 + ∑ i : Fin L, (endRadii G i)⁻¹ := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) ↦ hn i)
    linarith
  have hlt : (endRadii G j)⁻¹ < 1 + ∑ i : Fin L, (endRadii G i)⁻¹ := by linarith
  have h := (inv_lt_inv₀ hpos (inv_pos.mpr (Real.exp_pos (-(G.ends j).t₀)))).mpr hlt
  simpa only [commonRadius, endRadii, inv_inv] using h

theorem uniform_truncatedCore_eq (δ : ℝ) :
    FinitePunctureCompactness.truncatedCore (endCharts G) (fun _ ↦ δ) =
      G.core ∪ ⋃ j, {q ∈ (endCharts G j).source | δ ≤ ‖endCharts G j q‖} := by
  ext q
  change (∀ j, q ∈ (endCharts G j).source → δ ≤ ‖endCharts G j q‖) ↔ _
  constructor
  · intro hq
    by_cases hc : q ∈ G.core
    · exact Or.inl hc
    · have hout : q ∈ ⋃ j, (endCharts G j).source := by rw [← G.complement]; exact hc
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hout
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj, hq j hj⟩)
  · rintro (hc | ht)
    · intro j hj
      have hout : q ∈ G.coreᶜ := by rw [G.complement]; exact Set.mem_iUnion.mpr ⟨j,hj⟩
      exact False.elim (hout hc)
    · obtain ⟨j,hjs,hjδ⟩ := Set.mem_iUnion.mp ht
      intro i his
      by_cases hij : i = j
      · simpa only [hij] using hjδ
      · exact False.elim (Set.disjoint_left.mp (G.disjoint hij) his hjs)

def standingGeometry : FinitePunctureStandingGeometry.StandingEndGeometry (endCharts G) (endRadii G) where
  radius_pos := fun _ ↦ Real.exp_pos _
  target_eq := fun j ↦ (G.ends j).target
  source_disjoint := fun {i j} h ↦ G.disjoint h
  core := G.core
  core_compact := G.core_compact
  boundary_subset_core := G.boundary_core
  outside_core_eq := G.complement
  truncationRadius := fun _ ↦ commonRadius G
  truncationRadius_pos := fun _ ↦ commonRadius_pos G
  truncationRadius_lt := commonRadius_lt G
  truncatedCore_compact := by
    rw [uniform_truncatedCore_eq]
    exact G.truncations _ (commonRadius_pos G) (commonRadius_lt G)
  atInfinity := fun q j ↦ (G.ends j).infinity q

def regularEndData (j : Fin L) : IntrinsicRegularEndDefinition.Data
    (nativeMetric G.metric) (endCharts G j).source where
  multiplicity := (G.ends j).multiplicity
  multiplicity_pos := (G.ends j).multiplicity_pos
  t₀ := (G.ends j).t₀
  chart := (G.ends j).chart
  chart_source := rfl
  chart_target := (G.ends j).target
  chart_smooth := (G.ends j).smooth
  chart_symm_smooth := (G.ends j).inverse_smooth
  atInfinity := (G.ends j).infinity
  punctureFactor := (G.ends j).factor
  punctureFactor_pos := (G.ends j).factor_pos
  punctureFactor_smooth := (G.ends j).factor_smooth
  metric_conformal := by
    intro p hp v w
    change G.metric.tensor p v w = (G.ends j).factor ((G.ends j).chart p) *
      inner ℝ (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (G.ends j).chart p v)
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (G.ends j).chart p w)
    exact (G.ends j).conformal p hp v w
  leadingConstant := (G.ends j).leading
  leadingConstant_pos := (G.ends j).leading_pos
  decayRate := (G.ends j).epsilon
  relativeError := (G.ends j).error
  factor_asymptotic := by
    simpa only [IntrinsicRegularEndDefinition.cylinderMetricFactor,
      HuberOssermanBridge.cylinderPunctureCoord] using (G.ends j).expansion
  relativeError_decay :=
    { rate_pos := (G.ends j).epsilon_pos
      smooth := (G.ends j).error_smooth
      bound := (G.ends j).error_bounds }

def analyticGeometry : ConformalArticleAsymptoticExtraction.Geometry (endCharts G) (endRadii G) where
  standing := standingGeometry G
  chart_smooth := fun j ↦ (G.ends j).smooth
  chart_inverse_smooth := fun j ↦ (G.ends j).inverse_smooth
  metric := nativeMetric G.metric
  factor := fun j ↦ (G.ends j).factor
  conformal := by
    intro j p hp v w
    change G.metric.tensor p v w = (G.ends j).factor ((G.ends j).chart p) *
      inner ℝ (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (G.ends j).chart p v)
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) (G.ends j).chart p w)
    exact (G.ends j).conformal p hp v w
  factor_smooth := by
    intro j
    simpa only [(G.ends j).target] using (G.ends j).factor_smooth
  factor_pos := by
    intro j z hz
    apply (G.ends j).factor_pos z
    rwa [(G.ends j).target]
end Palomar.Paper1.BridgeV2
