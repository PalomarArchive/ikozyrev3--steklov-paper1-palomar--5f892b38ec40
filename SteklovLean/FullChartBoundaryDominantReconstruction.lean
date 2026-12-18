module

public import SteklovLean.FullChartBoundaryDominantCollar
public import SteklovLean.FullChartBoundaryLocalizedLowerControl

@[expose] public section

/-!
# Reconstruction of the original boundary jet on dominant collars

The localized boundary Peetre estimate controls the jet after multiplication
by a genuine member of the physical partition.  On the compact collar where
that member is dominant, the full original coordinate jet is controlled by
the same localized one-sided `W²,²` size.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryDominantReconstruction

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryLocalizationSystem
open FullChartBoundaryDominantCollar FullChartBoundaryLocalizedLowerControl
open FullChartBoundaryLocalizedOddExtension FullChartAffineWeakJet
open FullChartBoundaryDensity FullChartBoundaryGreen FullChartCompactBoundaryCompatibility
open HalfSpaceW22Extension HalfSpaceGreenMultiplier
open HalfSpaceTangentialGreenMultiplier
open AffineHaarWeakTransport
open GenuineWeakW22
open ImmersionCoordinates
open FullChartCoherentWeakJet FullChartCoreJet
open InvariantWeakW22 LeviCompatibleWeakW22

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The complete original centered coordinate jet, restricted to the collar
where the `i`-th physical partition member is quantitatively dominant. -/
def coordinateJetCollarSize {r : ℕ} (P : Fin r → Patch I C)
    (Q : Partition I C P) (x : Domain e μ C F rho δ hE) (i : Fin r) : ℝ :=
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  weakLpTerm f ν +
    ∑ k : Fin 2, weakLpTerm (v.2.1 k : CoordinatePlane → ℝ) ν +
      ∑ k : Fin 2, ∑ l : Fin 2,
        weakLpTerm (v.2.2 k l : CoordinatePlane → ℝ) ν

/-- Local `L²` transport through the actual affine coordinate change.  If
the affine image of a source set lies in `D`, the source restricted norm is
controlled by the target restricted norm with the genuine Haar Jacobian
factor. -/
theorem weakLpTerm_restrict_le_affine
    {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (ν' : Measure F') [ν'.IsAddHaarMeasure]
    (L : E' ≃L[ℝ] F') (a : F') {S : Set E'} {D : Set F'}
    (hSD : affine L a '' S ⊆ D) (f : E' → ℝ)
    (hf : MemLp f 2 (μ'.restrict S))
    (hqD : MemLp (f ∘ (affine L a).symm) 2 (ν'.restrict D)) :
    weakLpTerm f (μ'.restrict S) ≤
      (haarFactor μ' ν' L).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm (f ∘ (affine L a).symm) (ν'.restrict D) := by
  let T := affine L a
  let q := f ∘ T.symm
  have hpre : T ⁻¹' (T '' S) = S := preimage_image_eq _ T.injective
  have hmap : Measure.map T (μ'.restrict S) =
      haarFactor μ' ν' L • ν'.restrict (T '' S) := by
    calc
      _ = (Measure.map T μ').restrict (T '' S) := by
        have hm := T.measurableEmbedding.restrict_map μ' (T '' S)
        change (Measure.map T μ').restrict (T '' S) =
          Measure.map T (μ'.restrict (T ⁻¹' (T '' S))) at hm
        rw [hpre] at hm
        exact hm.symm
      _ = _ := by rw [map_affine μ' ν' L a, Measure.restrict_smul]
  have hqmeas : AEStronglyMeasurable q (Measure.map T (μ'.restrict S)) := by
    rw [T.measurableEmbedding.aestronglyMeasurable_map_iff]
    have hcomp : q ∘ T = f := by funext x; simp [q]
    simpa only [hcomp] using hf.aestronglyMeasurable
  have heq : eLpNorm f 2 (μ'.restrict S) =
      eLpNorm q 2 (Measure.map T (μ'.restrict S)) := by
    have hcomp : q ∘ T = f := by funext x; simp [q]
    rw [eLpNorm_map_measure hqmeas T.continuous.aemeasurable, hcomp]
  have hmono : eLpNorm q 2 (ν'.restrict (T '' S)) ≤ eLpNorm q 2 (ν'.restrict D) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hSD le_rfl)
  have hENN : eLpNorm f 2 (μ'.restrict S) ≤
      (haarFactor μ' ν' L) ^ (1 / (2 : ℝ≥0∞)).toReal •
        eLpNorm q 2 (ν'.restrict D) := by
    rw [heq, hmap,
      eLpNorm_smul_measure_of_ne_zero (haarFactor_pos μ' ν' L).ne']
    gcongr
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (haarFactor_ne_top μ' ν' L)) hqD.eLpNorm_ne_top) hENN
  simpa only [q, T, weakLpTerm, ENNReal.smul_def, ENNReal.toReal_mul,
    ENNReal.toReal_rpow, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] using hreal

/-- The target `L²` hypothesis in `weakLpTerm_restrict_le_affine` already
implies the source `L²` hypothesis.  This form is convenient when the source
reading is only identified with a controlled target reading on the restricted
set. -/
theorem weakLpTerm_restrict_le_affine_of_target
    {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (ν' : Measure F') [ν'.IsAddHaarMeasure]
    (L : E' ≃L[ℝ] F') (a : F') {S : Set E'} {D : Set F'}
    (hSD : affine L a '' S ⊆ D) (f : E' → ℝ)
    (hqD : MemLp (f ∘ (affine L a).symm) 2 (ν'.restrict D)) :
    weakLpTerm f (μ'.restrict S) ≤
      (haarFactor μ' ν' L).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm (f ∘ (affine L a).symm) (ν'.restrict D) := by
  let T := affine L a
  let q := f ∘ T.symm
  have hpre : T ⁻¹' (T '' S) = S := preimage_image_eq _ T.injective
  have hmap : Measure.map T (μ'.restrict S) =
      haarFactor μ' ν' L • ν'.restrict (T '' S) := by
    calc
      _ = (Measure.map T μ').restrict (T '' S) := by
        have hm := T.measurableEmbedding.restrict_map μ' (T '' S)
        change (Measure.map T μ').restrict (T '' S) =
          Measure.map T (μ'.restrict (T ⁻¹' (T '' S))) at hm
        rw [hpre] at hm
        exact hm.symm
      _ = _ := by rw [map_affine μ' ν' L a, Measure.restrict_smul]
  have hqImage : MemLp q 2 (ν'.restrict (T '' S)) :=
    hqD.mono_measure (Measure.restrict_mono hSD le_rfl)
  have hqMap : MemLp q 2 (Measure.map T (μ'.restrict S)) := by
    rw [hmap]
    exact hqImage.smul_measure (haarFactor_ne_top μ' ν' L)
  have hf : MemLp f 2 (μ'.restrict S) := by
    have hcomp : q ∘ T = f := by funext x; simp [q, T]
    rw [← hcomp]
    exact T.measurableEmbedding.memLp_map_measure_iff.mp hqMap
  exact weakLpTerm_restrict_le_affine μ' ν' L a hSD f hf hqD

include hrho hpos in
/-- The chart value on a plateau contained in a dominant collar is
controlled by the original centered value on that collar.  Unlike the older
plateau estimate, this keeps the target norm restricted and does not pass to
the global reflected reading. -/
theorem value_term_le_dominantHalfCollar {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU I (C.centres (P i).chartIndex))
    (hDK : D ⊆ (P i).buffer)
    (hone : ∀ y ∈ D, (P i).cutoff =ᶠ[𝓝 y] 1)
    (hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) '' D ⊆
      dominantHalfCollar e C P Q i)
    (u : CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE) :
    weakLpTerm
        (fun y ↦ (InvariantWeakW22T.raw I μ (halfSpaceBasis e) u.1).fn
          ((extChartAt I (C.centres (P i).chartIndex)).symm y)) (μ.restrict D) ≤
      (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm
          (coordinateValue e μ C F rho δ hE (P i).chartIndex
            (K := (P i).buffer) (P i).cutoff (P i).modelPoint
              (u : UniformSpace.Completion
                (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE)))
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  let w := coherentJet I μ (halfSpaceBasis e) C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  let J := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  let rawChart : E → ℝ := fun y ↦
    (InvariantWeakW22T.raw I μ (halfSpaceBasis e) u.1).fn
      ((extChartAt I (C.centres (P i).chartIndex)).symm y)
  let q : CoordinatePlane → ℝ :=
    (w.1 : E → ℝ) ∘
      (affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)).symm
  have hc := coherentJet_coe_on_one I μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos (P i).chartIndex u (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff 0 0
  have heq : (w.1 : E → ℝ) =ᵐ[μ.restrict D] rawChart := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    exact (hy (hDU hyD) (hDK hyD) (hone y hyD)).1
  have hqJ : q =ᵐ[volume] (J.1 : CoordinatePlane → ℝ) := by
    have ht := transportL2_coe_ae μ volume (coordinateFrame e)
      (-coordinateFrame e (P i).modelPoint) w.1
      (.rfl : (w.1 : E → ℝ) =ᵐ[μ] (w.1 : E → ℝ))
    exact ht.symm
  have hJvalue : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume]
      coordinateValue e μ C F rho δ hE (P i).chartIndex
        (K := (P i).buffer) (P i).cutoff (P i).modelPoint
          (u : UniformSpace.Completion
            (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE)) := by
    exact coordinateValue_ae e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint _
  have hqvalue := hqJ.trans hJvalue
  have hqmem : MemLp q 2
      (volume.restrict (dominantHalfCollar e C P Q i)) := by
    have hJmem : MemLp (J.1 : CoordinatePlane → ℝ) 2
        (volume.restrict (dominantHalfCollar e C P Q i)) :=
      (Lp.memLp J.1).mono_measure Measure.restrict_le_self
    exact hJmem.ae_eq (ae_restrict_of_ae hqJ.symm)
  have hwmem : MemLp (w.1 : E → ℝ) 2 (μ.restrict D) :=
    (Lp.memLp w.1).mono_measure Measure.restrict_le_self
  have haff := weakLpTerm_restrict_le_affine μ volume (coordinateFrame e)
    (-coordinateFrame e (P i).modelPoint) hTD (w.1 : E → ℝ) hwmem hqmem
  have hleft : weakLpTerm rawChart (μ.restrict D) =
      weakLpTerm (w.1 : E → ℝ) (μ.restrict D) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae heq.symm]
  have hright : weakLpTerm q
      (volume.restrict (dominantHalfCollar e C P Q i)) =
      weakLpTerm
        (coordinateValue e μ C F rho δ hE (P i).chartIndex
          (K := (P i).buffer) (P i).cutoff (P i).modelPoint
            (u : UniformSpace.Completion
              (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE)))
        (volume.restrict (dominantHalfCollar e C P Q i)) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hqvalue)]
  change weakLpTerm rawChart (μ.restrict D) ≤ _
  rw [hleft]
  change weakLpTerm (w.1 : E → ℝ) (μ.restrict D) ≤
    _ * weakLpTerm q (volume.restrict (dominantHalfCollar e C P Q i)) at haff
  rw [hright] at haff
  exact haff

/-- A reusable slotwise form of the plateau-to-collar argument.  An `Lp`
class in chart coordinates, its actual affine transport, and any a.e.-equal
source and target representatives satisfy the restricted estimate. -/
theorem weakLpTerm_plateauSlot_le_dominantHalfCollar
    (w : Lp ℝ 2 μ) (J : Lp ℝ 2 (volume : Measure CoordinatePlane))
    (z : E) {D : Set E} {U : Set CoordinatePlane}
    (hDU : affine (coordinateFrame e) (-coordinateFrame e z) '' D ⊆ U)
    (raw : E → ℝ) (q : CoordinatePlane → ℝ)
    (hraw : (w : E → ℝ) =ᵐ[μ.restrict D] raw)
    (hJ : J = transportL2 μ volume (coordinateFrame e) (-coordinateFrame e z) w)
    (hq : (J : CoordinatePlane → ℝ) =ᵐ[volume] q) :
    weakLpTerm raw (μ.restrict D) ≤
      (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm q (volume.restrict U) := by
  let q0 : CoordinatePlane → ℝ :=
    (w : E → ℝ) ∘
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm
  have hq0J : q0 =ᵐ[volume] (J : CoordinatePlane → ℝ) := by
    have ht := transportL2_coe_ae μ volume (coordinateFrame e)
      (-coordinateFrame e z) w (.rfl : (w : E → ℝ) =ᵐ[μ] (w : E → ℝ))
    rw [hJ]
    exact ht.symm
  have hq0q := hq0J.trans hq
  have hq0mem : MemLp q0 2 (volume.restrict U) := by
    have hJmem : MemLp (J : CoordinatePlane → ℝ) 2 (volume.restrict U) :=
      (Lp.memLp J).mono_measure Measure.restrict_le_self
    exact hJmem.ae_eq (ae_restrict_of_ae hq0J.symm)
  have hwmem : MemLp (w : E → ℝ) 2 (μ.restrict D) :=
    (Lp.memLp w).mono_measure Measure.restrict_le_self
  have haff := weakLpTerm_restrict_le_affine μ volume (coordinateFrame e)
    (-coordinateFrame e z) hDU (w : E → ℝ) hwmem hq0mem
  have hleft : weakLpTerm raw (μ.restrict D) =
      weakLpTerm (w : E → ℝ) (μ.restrict D) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae hraw.symm]
  have hright : weakLpTerm q0 (volume.restrict U) =
      weakLpTerm q (volume.restrict U) := by
    unfold weakLpTerm
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hq0q)]
  rw [hleft]
  change weakLpTerm (w : E → ℝ) (μ.restrict D) ≤
    _ * weakLpTerm q0 (volume.restrict U) at haff
  rw [hright] at haff
  exact haff

include hrho hpos in
/-- Each canonical first chart reading on a plateau whose centered image is
dominant is controlled by the corresponding original centered first slot on
the restricted collar. -/
theorem first_term_le_dominantHalfCollar {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU I (C.centres (P i).chartIndex))
    (hDK : D ⊆ (P i).buffer)
    (hone : ∀ y ∈ D, (P i).cutoff =ᶠ[𝓝 y] 1)
    (hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) '' D ⊆
      dominantHalfCollar e C P Q i)
    (u : CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE)
    (k : Fin 2) :
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
    weakLpTerm
        (CompatibleInteriorCanonicalReadings.first I μ (halfSpaceBasis e) F rho δ hE C
          (C.centres (P i).chartIndex) u k) (μ.restrict D) ≤
      (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm (v.2.1 k : CoordinatePlane → ℝ)
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  dsimp only
  let w := coherentJet I μ (halfSpaceBasis e) C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  have hc := coherentJet_coe_on_one I μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos (P i).chartIndex u (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff k k
  have heq : (w.2.1 k : E → ℝ) =ᵐ[μ.restrict D]
      CompatibleInteriorCanonicalReadings.first I μ (halfSpaceBasis e) F rho δ hE C
        (C.centres (P i).chartIndex) u k := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    exact (hy (hDU hyD) (hDK hyD) (hone y hyD)).2.1
  exact weakLpTerm_plateauSlot_le_dominantHalfCollar e μ
    (w.2.1 k) (v.2.1 k) (P i).modelPoint hTD _ _ heq rfl .rfl

include hrho hpos in
/-- Each canonical ordered second chart reading has the same restricted
affine estimate on the dominant collar. -/
theorem second_term_le_dominantHalfCollar {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r)
    {D : Set E} (hD : MeasurableSet D)
    (hDU : D ⊆ ClosableManifold.chartU I (C.centres (P i).chartIndex))
    (hDK : D ⊆ (P i).buffer)
    (hone : ∀ y ∈ D, (P i).cutoff =ᶠ[𝓝 y] 1)
    (hTD : affine (coordinateFrame e) (-coordinateFrame e (P i).modelPoint) '' D ⊆
      dominantHalfCollar e C P Q i)
    (u : CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE)
    (k l : Fin 2) :
    let v := coordinateJet e μ C F rho δ hE hrho hpos
      (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
      (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
    weakLpTerm
        (CompatibleInteriorCanonicalReadings.second I μ (halfSpaceBasis e) F rho δ hE C
          (C.centres (P i).chartIndex) u k l) (μ.restrict D) ≤
      (haarFactor μ volume (coordinateFrame e)).toReal ^ (1 / (2 : ℝ)) *
        weakLpTerm (v.2.2 k l : CoordinatePlane → ℝ)
          (volume.restrict (dominantHalfCollar e C P Q i)) := by
  dsimp only
  let w := coherentJet I μ (halfSpaceBasis e) C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I (halfSpaceBasis e) F (C.fullAtlas I) μ rho δ hE))
  have hc := coherentJet_coe_on_one I μ (halfSpaceBasis e) C F rho δ hE
    hrho hpos (P i).chartIndex u (P i).compact_buffer
      (P i).buffer_subset_target (P i).cutoff (P i).smooth_cutoff k l
  have heq : (w.2.2 k l : E → ℝ) =ᵐ[μ.restrict D]
      CompatibleInteriorCanonicalReadings.second I μ (halfSpaceBasis e) F rho δ hE C
        (C.centres (P i).chartIndex) u k l := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hD] with y hy hyD
    exact (hy (hDU hyD) (hDK hyD) (hone y hyD)).2.2
  exact weakLpTerm_plateauSlot_le_dominantHalfCollar e μ
    (w.2.2 k l) (v.2.2 k l) (P i).modelPoint hTD _ _ heq rfl .rfl

/-- Removing the genuine partition multiplier costs one finite geometric
constant and recovers all seven slots of the original coordinate jet on the
dominant collar.  The right side is exactly the localized size already
controlled by the boundary Peetre estimate. -/
theorem exists_coordinateJetCollarSize_le_localizedOneSidedW22Size {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    (x : Domain e μ C F rho δ hE) (i : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧
      coordinateJetCollarSize e μ C F rho δ hE hrho hpos P Q x i ≤
        A * localizedOneSidedW22Size e μ C F rho δ hE hrho hpos P Q x i := by
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let g : Fin 2 → CoordinatePlane → ℝ := fun k ↦ v.2.1 k
  let h : Fin 2 → Fin 2 → CoordinatePlane → ℝ := fun k l ↦ v.2.2 k l
  let G0 := coordinateGreen e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    (P i).support_interior (P i).modelPoint_mem_frontier
  let LG := localizedCoordinateGreen e μ C F rho δ hE hrho hpos
    P Q x i
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  have hsub : ν ≤ volume.restrict upperHalfPlane := by
    exact Measure.restrict_mono inter_subset_left le_rfl
  have hf : MemLp f 2 ν := by
    exact G0.value_memLp.mono_measure hsub
  have hg : ∀ k, MemLp (g k) 2 ν := fun k ↦
    (G0.first_memLp k).mono_measure hsub
  have hh : ∀ k l, AEStronglyMeasurable (h k l) ν := fun k l ↦
    ((G0.second_memLp k l).mono_measure hsub).aestronglyMeasurable
  have hmv : MemLp (mulValue (tangentialLift (weight e C P Q i)) f) 2 ν := by
    simpa only [LG, f] using LG.value_memLp.mono_measure hsub
  have hmg : ∀ k, MemLp
      (mulFirst (tangentialLift (weight e C P Q i)) f g k) 2 ν := fun k ↦ by
    simpa only [LG, f, g, v] using (LG.first_memLp k).mono_measure hsub
  have hmh : ∀ k l, MemLp
      (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) 2 ν := fun k l ↦ by
    simpa only [LG, f, g, h, v, localizedCoordinateSecond] using
      (LG.second_memLp k l).mono_measure hsub
  obtain ⟨A, hA, hrec⟩ :=
    exists_completeJet_le_localized_on_dominantHalfCollar e C P Q i f g h
      hf hg hh hmv hmg hmh
  refine ⟨A, hA, ?_⟩
  have hvle : weakLpTerm
      (mulValue (tangentialLift (weight e C P Q i)) f) ν ≤
      weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono LG.value_memLp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hsub)
  have hgle (k : Fin 2) : weakLpTerm
      (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν ≤
      weakLpTerm (mulFirst (tangentialLift (weight e C P Q i)) f g k)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono (LG.first_memLp k).eLpNorm_ne_top
      (eLpNorm_mono_measure _ hsub)
  have hhle (k l : Fin 2) : weakLpTerm
      (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν ≤
      weakLpTerm (mulSecond (tangentialLift (weight e C P Q i)) f g h k l)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono (LG.second_memLp k l).eLpNorm_ne_top
      (eLpNorm_mono_measure _ hsub)
  apply hrec.trans
  apply mul_le_mul_of_nonneg_left _ hA
  simp only [Fin.sum_univ_two]
  have hg0 := hgle 0
  have hg1 := hgle 1
  have hh00 := hhle 0 0
  have hh01 := hhle 0 1
  have hh10 := hhle 1 0
  have hh11 := hhle 1 1
  have hfirst := add_le_add hg0 hg1
  have hsecond := add_le_add (add_le_add hh00 hh01) (add_le_add hh10 hh11)
  have hsum := add_le_add (add_le_add hvle hfirst) hsecond
  simpa only [localizedOneSidedW22Size, localizedCoordinateSecond,
    f, g, h, v, weakLpTerm, Fin.sum_univ_two] using hsum


/-- The multiplier-removal constant is uniform over the entire completed
compatible carrier; it depends only on the fixed finite boundary geometry. -/
theorem exists_uniform_coordinateJetCollarSize_le_localizedOneSidedW22Size {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P) (i : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Domain e μ C F rho δ hE,
      coordinateJetCollarSize e μ C F rho δ hE hrho hpos P Q x i ≤
        A * localizedOneSidedW22Size e μ C F rho δ hE hrho hpos P Q x i := by
  obtain ⟨A, hA, hrec⟩ :=
    exists_uniform_completeJet_le_localized_on_dominantHalfCollar e C P Q i
  refine ⟨A, hA, fun x ↦ ?_⟩
  let v := coordinateJet e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
  let f := coordinateValue e μ C F rho δ hE (P i).chartIndex
    (K := (P i).buffer) (P i).cutoff (P i).modelPoint x
  let g : Fin 2 → CoordinatePlane → ℝ := fun k ↦ v.2.1 k
  let h : Fin 2 → Fin 2 → CoordinatePlane → ℝ := fun k l ↦ v.2.2 k l
  let G0 := coordinateGreen e μ C F rho δ hE hrho hpos
    (P i).chartIndex (P i).compact_buffer (P i).buffer_subset_target
    (P i).cutoff (P i).smooth_cutoff (P i).modelPoint x
    (P i).support_interior (P i).modelPoint_mem_frontier
  let LG := localizedCoordinateGreen e μ C F rho δ hE hrho hpos P Q x i
  let ν := volume.restrict (dominantHalfCollar e C P Q i)
  have hsub : ν ≤ volume.restrict upperHalfPlane :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hf : MemLp f 2 ν := G0.value_memLp.mono_measure hsub
  have hg : ∀ k, MemLp (g k) 2 ν := fun k ↦ (G0.first_memLp k).mono_measure hsub
  have hh : ∀ k l, AEStronglyMeasurable (h k l) ν := fun k l ↦
    ((G0.second_memLp k l).mono_measure hsub).aestronglyMeasurable
  have hmv : MemLp (mulValue (tangentialLift (weight e C P Q i)) f) 2 ν := by
    simpa only [LG, f] using LG.value_memLp.mono_measure hsub
  have hmg : ∀ k, MemLp
      (mulFirst (tangentialLift (weight e C P Q i)) f g k) 2 ν := fun k ↦ by
    simpa only [LG, f, g, v] using (LG.first_memLp k).mono_measure hsub
  have hmh : ∀ k l, MemLp
      (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) 2 ν := fun k l ↦ by
    simpa only [LG, f, g, h, v, localizedCoordinateSecond] using
      (LG.second_memLp k l).mono_measure hsub
  have hlocal := hrec f g h hf hg hh hmv hmg hmh
  have hvle : weakLpTerm
      (mulValue (tangentialLift (weight e C P Q i)) f) ν ≤
      weakLpTerm (mulValue (tangentialLift (weight e C P Q i)) f)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono LG.value_memLp.eLpNorm_ne_top (eLpNorm_mono_measure _ hsub)
  have hgle (k : Fin 2) : weakLpTerm
      (mulFirst (tangentialLift (weight e C P Q i)) f g k) ν ≤
      weakLpTerm (mulFirst (tangentialLift (weight e C P Q i)) f g k)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono (LG.first_memLp k).eLpNorm_ne_top (eLpNorm_mono_measure _ hsub)
  have hhle (k l : Fin 2) : weakLpTerm
      (mulSecond (tangentialLift (weight e C P Q i)) f g h k l) ν ≤
      weakLpTerm (mulSecond (tangentialLift (weight e C P Q i)) f g h k l)
        (volume.restrict upperHalfPlane) := by
    exact ENNReal.toReal_mono (LG.second_memLp k l).eLpNorm_ne_top (eLpNorm_mono_measure _ hsub)
  apply hlocal.trans
  apply mul_le_mul_of_nonneg_left _ hA
  simp only [Fin.sum_univ_two]
  have hfirst := add_le_add (hgle 0) (hgle 1)
  have hsecond := add_le_add (add_le_add (hhle 0 0) (hhle 0 1))
    (add_le_add (hhle 1 0) (hhle 1 1))
  have hsum := add_le_add (add_le_add hvle hfirst) hsecond
  simpa only [localizedOneSidedW22Size, localizedCoordinateSecond,
    f, g, h, v, weakLpTerm, Fin.sum_univ_two] using hsum

end SteklovLean.FullChartBoundaryDominantReconstruction

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.coordinateJetCollarSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.coordinateJetCollarSize

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.weakLpTerm_restrict_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.weakLpTerm_restrict_le_affine

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.value_term_le_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.value_term_le_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.weakLpTerm_plateauSlot_le_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.weakLpTerm_plateauSlot_le_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.first_term_le_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.first_term_le_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.second_term_le_dominantHalfCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.second_term_le_dominantHalfCollar

/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.exists_coordinateJetCollarSize_le_localizedOneSidedW22Size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.exists_coordinateJetCollarSize_le_localizedOneSidedW22Size


/-- info: 'SteklovLean.FullChartBoundaryDominantReconstruction.exists_uniform_coordinateJetCollarSize_le_localizedOneSidedW22Size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryDominantReconstruction.exists_uniform_coordinateJetCollarSize_le_localizedOneSidedW22Size

end AxiomCheck
