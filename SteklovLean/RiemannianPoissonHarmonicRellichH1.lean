module

public import SteklovLean.RiemannianPoissonHarmonicRellichGlobal
public import SteklovLean.RiemannianPoissonHarmonicRellichRemainder
public import SteklovLean.BoundaryMeasureH1Assembly
public import SteklovLean.RiemannianPoissonHarmonicRellichCutoffL2
public import SteklovLean.RiemannianPoissonHarmonicRellichCutoffH1
public import SteklovLean.FullChartBoundaryCutoffOverlapWeights

@[expose] public section

/-!
# Physical H¹ assembly from the finite harmonic Rellich family

The final Rellich packets are weak line pairs for the original physical
boundary datum.  Their representatives need agree only beneath the true
partition weights; the assembly cores constructed with the packets make
that weighted identity exact almost everywhere.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonHarmonicRellichH1

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FullChartBoundaryLocalizationSystem
open FullChartBoundaryParameter
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open RiemannianPoissonHarmonicRellichPatch
open HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e

/-- The value trace of a final compact Rellich packet is globally the
literal compact cutoff times the original physical boundary field.  The
support trace patch makes this valid on the whole cutoff support. -/
theorem packet_valueTrace_eq_cutoff_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    (i : Fin FC.data.r) :
    (FC.data.localized i).localization.packet.valueTrace =ᵐ[volume]
      fun t ↦ (FC.data.localized i).localization.a (boundaryPoint t) *
        (phi : M → ℝ) (physicalPoint e
          (FC.data.localized i).base.P.modelPoint
            (C.centres (FC.data.localized i).base.P.chartIndex) t) := by
  let L := FC.data.localized i
  have hp :=
    RiemannianPoissonHarmonicRellichRemainder.LocalizedData.packet_valueTrace_ae_poisson
      e L
  have hc :=
    RiemannianPoissonHarmonicRellichGlobal.cutoff_poissonGreen_valueTrace_eq_physical
      e metric C hb FC phi htrace i
  exact hp.trans hc

/-- Beneath every true partition weight, the value trace of the compact
harmonic Rellich packet is the original physical boundary field. -/
theorem weighted_packet_valueTrace_eq_physical
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    (Q : Partition (I e) C FC.data.assemblyPatch)
    (i : Fin FC.data.r) :
    (fun t ↦ weight e C FC.data.assemblyPatch Q i t *
      (FC.data.localized i).localization.packet.valueTrace t) =ᵐ[volume]
    fun t ↦ weight e C FC.data.assemblyPatch Q i t *
      (phi : M → ℝ) (physicalPoint e
        (FC.data.assemblyPatch i).modelPoint
          (C.centres (FC.data.assemblyPatch i).chartIndex) t) := by
  let F := FC.data
  let L := F.localized i
  have hp :=
    RiemannianPoissonHarmonicRellichRemainder.LocalizedData.packet_valueTrace_ae_poisson
      e L
  have hw :=
    RiemannianPoissonHarmonicRellichGlobal.weighted_poissonGreen_valueTrace_eq_physical
      e metric C hb FC phi htrace Q i
  filter_upwards [hp, hw] with t hp_t hw_t
  calc
    weight e C F.assemblyPatch Q i t * L.localization.packet.valueTrace t =
        weight e C F.assemblyPatch Q i t *
          (L.localization.a (boundaryPoint t) *
            L.base.paired.poissonGreen.valueTrace t) := by rw [hp_t]
    _ = (weight e C F.assemblyPatch Q i t *
          L.localization.a (boundaryPoint t)) *
            L.base.paired.poissonGreen.valueTrace t := by ring
    _ = weight e C F.assemblyPatch Q i t *
          L.base.paired.poissonGreen.valueTrace t := by
      rw [BoundaryMeasureH1Assembly.weight_mul_cutoff
        e C F.assemblyPatch Q (fun j ↦ (F.localized j).localization.a)
          (F.assembly_core_one_centeredChart e) i t]
    _ = weight e C F.assemblyPatch Q i t *
        (phi : M → ℝ) (physicalPoint e L.base.P.modelPoint
          (C.centres L.base.P.chartIndex) t) := hw_t
    _ = weight e C F.assemblyPatch Q i t *
        (phi : M → ℝ) (physicalPoint e (F.assemblyPatch i).modelPoint
          (C.centres (F.assemblyPatch i).chartIndex) t) := by
      rw [F.assembly_modelPoint i, F.assembly_chartIndex i]

/-- The finite harmonic Rellich packets reconstruct an actual physical H¹
element for the original boundary datum.  The estimate retains the exact
line value and tangential derivative energies of those same packets. -/
theorem exists_physical_h1_of_rellich_packets
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    (Q : Partition (I e) C FC.data.assemblyPatch) (scale : ℝ)
    (A : Localization e C metric hb FC.data.assemblyPatch Q scale) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∃ v : A.Space (by norm_num : (0 : ℝ) ≤ 1),
        A.physical (by norm_num) v = phi ∧
        ‖v‖^2 ≤ B * (‖phi‖^2 +
          ∑ i, ((∫ t,
              (FC.data.localized i).localization.packet.valueTrace t ^ 2) +
            ∫ t,
              (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2)) := by
  obtain ⟨B, hB, hassembly⟩ :=
    BoundaryMeasureH1Assembly.exists_bound_of_local_pairs
      e C (boundaryMeasure e C metric hb) FC.data.assemblyPatch Q A
  refine ⟨B, hB, ?_⟩
  apply hassembly phi
    (fun i ↦ (FC.data.localized i).localization.packet.valueTrace)
    (fun i ↦ (FC.data.localized i).localization.packet.firstTrace 1)
  · exact fun i ↦ (FC.data.localized i).localization.packet.valueTrace_memLp
  · exact fun i ↦ (FC.data.localized i).localization.packet.firstTrace_memLp 1
  · exact fun i ↦
      RiemannianPoissonHarmonicRellichRemainder.LocalizedData.tangential_weakLine
        e (FC.data.localized i)
  · exact fun i ↦ weighted_packet_valueTrace_eq_physical
      e metric C hb FC phi htrace Q i

/-- For a physical boundary H¹ input, the complete finite family of
tangential Rellich packet energies is bounded by one constant chosen before
the input. -/
theorem exists_sum_packet_firstTrace_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u = phi) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∑ i, ∫ t,
        (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2) ≤
          K * ‖u‖ ^ 2 := by
  subst phi
  choose K hK hbound using fun i ↦
    RiemannianPoissonHarmonicRellichCutoffH1.exists_packet_firstTrace_energy_bound
      e metric C hb P Q R A (FC.data.localized i) u
        (packet_valueTrace_eq_cutoff_physical e metric C hb FC
          (A.physical (by norm_num : (0 : ℝ) ≤ 1) u) htrace i)
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, ?_⟩
  calc
    (∑ i, ∫ t,
        (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2)
        ≤ ∑ i, K i * ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = (∑ i, K i) * ‖u‖ ^ 2 := by rw [Finset.sum_mul]

/-- A single constant, selected before the input field, controls the complete
value and tangential energies of the finite Rellich family. -/
theorem exists_uniform_sum_packet_energy_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (F : RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData
      e C hE S f G)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : A.Space (by norm_num : (0 : ℝ) ≤ 1)),
      (∀ i, (F.localized i).localization.packet.valueTrace =ᵐ[volume]
        (fun t ↦ (F.localized i).localization.a (boundaryPoint t) *
          (A.physical (by norm_num : (0 : ℝ) ≤ 1) u : M → ℝ)
            (physicalPoint e (F.localized i).base.P.modelPoint
              (C.centres (F.localized i).base.P.chartIndex) t))) →
      (∑ i, ((∫ t, (F.localized i).localization.packet.valueTrace t ^ 2) +
        ∫ t, (F.localized i).localization.packet.firstTrace 1 t ^ 2)) ≤
          K * ‖u‖ ^ 2 := by
  choose K hK hbound using fun i ↦
    RiemannianPoissonHarmonicRellichCutoffH1.exists_uniform_packet_value_firstTrace_energy_bound
      e metric C hb P Q R A (F.localized i)
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, ?_⟩
  intro u hpacket
  calc
    (∑ i, ((∫ t, (F.localized i).localization.packet.valueTrace t ^ 2) +
        ∫ t, (F.localized i).localization.packet.firstTrace 1 t ^ 2))
        ≤ ∑ i, K i * ‖u‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hbound i u (hpacket i)
    _ = (∑ i, K i) * ‖u‖ ^ 2 := by rw [Finset.sum_mul]

/-- The finite packet estimate applied to the actual physical Poisson trace
uses the same source H¹ field and introduces no representative hypothesis. -/
theorem exists_sum_packet_energy_bound_of_physical_h1
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u = phi) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∑ i, ((∫ t,
          (FC.data.localized i).localization.packet.valueTrace t ^ 2) +
        ∫ t,
          (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2)) ≤
            K * ‖u‖ ^ 2 := by
  subst phi
  obtain ⟨K, hK, hbound⟩ := exists_uniform_sum_packet_energy_bound
    e metric C hb FC.data P Q R A
  refine ⟨K, hK, hbound u ?_⟩
  intro i
  exact packet_valueTrace_eq_cutoff_physical e metric C hb FC
    (A.physical (by norm_num : (0 : ℝ) ≤ 1) u) htrace i

/-- The packet assembly therefore transfers a given physical boundary H¹
input to the Rellich assembly localization with a quantitative norm bound.
All constants are selected from the fixed finite geometric family. -/
theorem exists_assembled_h1_bound_of_physical_h1
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : Lp ℝ 2 (boundaryMeasure e C metric hb)}
    (FC : RiemannianPoissonHarmonicRellichConormal.FiniteConormalEstimatedData
      e metric C hb hE S f G n)
    (phi : BoundaryL2 e C metric hb)
    (htrace : RiemannianPoissonHarmonicGreen.HasPhysicalPoissonTrace
      e metric C hb hE FC.data.u phi)
    (Qa : Partition (I e) C FC.data.assemblyPatch) (assemblyScale : ℝ)
    (Aa : Localization e C metric hb FC.data.assemblyPatch Qa assemblyScale)
    {r : ℕ} (P : Fin r → Patch (I e) C) (Q : Partition (I e) C P)
    (R : Plateau Q) {sourceScale : ℝ}
    (A : Localization e C metric hb P Q sourceScale)
    (u : A.Space (by norm_num : (0 : ℝ) ≤ 1))
    (hphysical : A.physical (by norm_num : (0 : ℝ) ≤ 1) u = phi) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∃ v : Aa.Space (by norm_num : (0 : ℝ) ≤ 1),
        Aa.physical (by norm_num : (0 : ℝ) ≤ 1) v = phi ∧
        ‖v‖ ^ 2 ≤ D * ‖u‖ ^ 2 := by
  obtain ⟨Ba, hBa, v, hv, hvbound⟩ :=
    exists_physical_h1_of_rellich_packets e metric C hb FC phi htrace
      Qa assemblyScale Aa
  obtain ⟨K, hK, hpack⟩ :=
    exists_sum_packet_energy_bound_of_physical_h1 e metric C hb FC phi
      htrace P Q R A u hphysical
  let D := Ba * (1 + K)
  have hD : 0 ≤ D := mul_nonneg hBa (by positivity)
  refine ⟨D, hD, v, hv, ?_⟩
  have hphys : ‖phi‖ ≤ ‖u‖ := by
    rw [← hphysical]
    exact A.norm_physical_le (by norm_num) u
  have hphysSq : ‖phi‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (a := ‖phi‖) (b := ‖u‖)
      (norm_nonneg phi) (norm_nonneg u)).2 hphys
  apply hvbound.trans
  calc
    Ba * (‖phi‖ ^ 2 +
        ∑ i, ((∫ t,
          (FC.data.localized i).localization.packet.valueTrace t ^ 2) +
        ∫ t,
          (FC.data.localized i).localization.packet.firstTrace 1 t ^ 2))
        ≤ Ba * (‖u‖ ^ 2 + K * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hphysSq hpack) hBa
    _ = D * ‖u‖ ^ 2 := by ring

end SteklovLean.RiemannianPoissonHarmonicRellichH1

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.packet_valueTrace_eq_cutoff_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.packet_valueTrace_eq_cutoff_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.weighted_packet_valueTrace_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.weighted_packet_valueTrace_eq_physical

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_physical_h1_of_rellich_packets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_physical_h1_of_rellich_packets

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_sum_packet_firstTrace_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_sum_packet_firstTrace_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_uniform_sum_packet_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_uniform_sum_packet_energy_bound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_sum_packet_energy_bound_of_physical_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_sum_packet_energy_bound_of_physical_h1

/-- info: 'SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_assembled_h1_bound_of_physical_h1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicRellichH1.exists_assembled_h1_bound_of_physical_h1
