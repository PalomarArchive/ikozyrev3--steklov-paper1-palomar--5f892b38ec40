module

public import SteklovLean.ImmersionChartFlux
public import SteklovLean.FullChartCompactBoundaryCompatibility
public import SteklovLean.FullChartBoundaryLengthMeasure

@[expose] public section

/-! # The geometric normal flux reads the original physical conormal trace
The inverse-metric flux uses the actual first traces of the compatible W22
completion. The boundary measure and conormal operator are the original ones.
Both integrals in the comparison are proved integrable on compact chart pieces.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.FullChartNormalFlux
open ImmersionCoordinates ImmersionChartFlux ImmersionChartConormal
open BoundaryInteriorAtlas FullChartAffineWeakJet FullChartBoundaryParameter
open FullChartBoundaryLength FullChartBoundaryLengthMeasure FullChartFiniteBoundaryCover
open FullChartCompactBoundaryCompatibility FullChartConormalTraceTransition
open FullChartBoundaryBuffer FullChartBoundaryTraceSupport FullChartBoundaryTraceOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "b" => halfSpaceBasis e
local notation "c" => C.centres P.chartIndex
local notation "z" => P.modelPoint
local notation "X" => Domain e μ C F rho δ hE
local notation "nu" => conormalLine e μ C F rho δ hE hrho hpos P
local notation "lambda" => density e z c F

/-- The inverse Gram normal row, contracted with the original two first traces. -/
def normalFlux (x : X) (t : ℝ) : ℝ :=
  -area F b c (physicalPoint e z c t) *
    ∑ j : Fin 2, (gram F b c (physicalPoint e z c t))⁻¹ 0 j *
      (firstTrace e μ C F rho δ hE hrho hpos P j x : ℝ → ℝ) t

/-- On the actual parameter domain, the normal row is precisely length times conormal. -/
theorem normalFlux_eq (x : X) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    normalFlux e μ C F rho δ hE hrho hpos P x t = lambda t * nu x t := by
  unfold normalFlux
  change _ = lambda t * ∑ j : Fin 2, lineCoeff e z c F j t *
    (firstTrace e μ C F rho δ hE hrho hpos P j x : ℝ → ℝ) t
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  exact (length_mul_conormalCoeff F b c _ (physicalPoint_mem_source e z c ht) j).symm

/-- This remains an almost-everywhere identity on the entire line: the actual
first traces vanish off the compact valid chart buffer. -/
theorem normalFlux_ae_eq (x : X) :
    normalFlux e μ C F rho δ hE hrho hpos P x =ᵐ[volume] fun t ↦ lambda t * nu x t := by
  have h0 := coordinateFirstTrace_zero_off_buffer e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    z x P.support_interior P.modelPoint_mem_frontier 0
  have h1 := coordinateFirstTrace_zero_off_buffer e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    z x P.support_interior P.modelPoint_mem_frontier 1
  filter_upwards [h0, h1] with t ht0 ht1
  by_cases ht : t ∈ parameterDomain e z c
  · exact normalFlux_eq e μ C F rho δ hE hrho hpos P x ht
  · have ho : t ∉ boundaryParameters e z P.buffer := fun h ↦ ht
      (boundaryParameters_subset_domain e z c P.buffer_subset_target h)
    simp only [normalFlux, FullChartCompactBoundaryCompatibility.conormalLine,
      conormalLineField, Fin.sum_univ_two, firstTrace, ht0 ho, ht1 ho, mul_zero, add_zero]

variable {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e P.modelPoint (C.centres P.chartIndex))
include hS hSD

/-- Local flux is a genuine L2 function, with finite density bounds derived from geometry. -/
theorem memLp_normalFlux (x : X) :
    MemLp (normalFlux e μ C F rho δ hE hrho hpos P x) 2 (volume.restrict S) := by
  have hc : ContinuousOn lambda S := fun t ht ↦
    (contDiffAt_density e z c F P.modelPoint_mem_frontier (t := t) (hSD ht)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  have htop : MemLp lambda ⊤ (volume.restrict S) :=
    memLp_top_of_bound (hc.aestronglyMeasurable hS.measurableSet) B
      ((ae_restrict_mem hS.measurableSet).mono fun t ht ↦ hB t ht)
  have hn := memLp_conormalLineField_on e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    z P.support_interior P.modelPoint_mem_frontier (P := S) hS hSD x
  exact (memLp_congr_ae (ae_restrict_of_ae (normalFlux_ae_eq e μ C F rho δ hE hrho hpos P x))).mpr
    (htop.fun_mul (r := 2) hn)

/-- Both sides of the physical boundary pairing are integrable for every
original completed input and every L2 scalar trace. -/
theorem integrable_pair (x : X) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun t ↦ v t * normalFlux e μ C F rho δ hE hrho hpos P x t) (volume.restrict S) ∧
      Integrable (fun t ↦ v t * nu x t) (lengthMeasure e z c F S) := by
  have hn := memLp_conormalLineField_on e μ C F rho δ hE hrho hpos
    P.chartIndex P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
    z P.support_interior P.modelPoint_mem_frontier (P := S) hS hSD x
  have hv := (Lp.memLp v).restrict S
  have hνv := (memLp_lengthMeasure_iff e z c F P.modelPoint_mem_frontier hS hSD).mpr hv
  have hνn := (memLp_lengthMeasure_iff e z c F P.modelPoint_mem_frontier hS hSD).mpr hn
  exact ⟨hv.integrable_mul (memLp_normalFlux e μ C F rho δ hE hrho hpos P hS hSD x),
    hνv.integrable_mul hνn⟩

/-- The inverse-metric flux pairing is exactly the original conormal pairing
with induced boundary length; the preceding theorem supplies both integrabilities. -/
theorem integral_pair_eq_length (x : X) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ t, v t * normalFlux e μ C F rho δ hE hrho hpos P x t ∂(volume.restrict S) =
      ∫ t, v t * nu x t ∂(lengthMeasure e z c F S) := by
  have hc : ContinuousOn (fun t ↦ ENNReal.ofReal (lambda t)) S := fun t ht ↦
    (ENNReal.continuous_ofReal.continuousAt.comp
      (contDiffAt_density e z c F P.modelPoint_mem_frontier (t := t) (hSD ht)).continuousAt).continuousWithinAt
  rw [lengthMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (hc.aemeasurable hS.measurableSet) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with t ht
  rw [normalFlux_eq e μ C F rho δ hE hrho hpos P x (hSD ht),
    ENNReal.toReal_ofReal (density_pos e z c F (hSD ht)).le, smul_eq_mul]
  ring

end SteklovLean.FullChartNormalFlux

/-- info: 'SteklovLean.FullChartNormalFlux.normalFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.normalFlux

/-- info: 'SteklovLean.FullChartNormalFlux.normalFlux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.normalFlux_eq

/-- info: 'SteklovLean.FullChartNormalFlux.normalFlux_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.normalFlux_ae_eq

/-- info: 'SteklovLean.FullChartNormalFlux.memLp_normalFlux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.memLp_normalFlux

/-- info: 'SteklovLean.FullChartNormalFlux.integrable_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.integrable_pair

/-- info: 'SteklovLean.FullChartNormalFlux.integral_pair_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartNormalFlux.integral_pair_eq_length
