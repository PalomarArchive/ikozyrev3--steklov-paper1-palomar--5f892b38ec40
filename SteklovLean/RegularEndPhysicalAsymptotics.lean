module

public import SteklovLean.RegularEndReciprocalCoordinate
public import SteklovLean.PolarTailDerivatives

@[expose] public section

/-! # All differentiated coordinate errors on the original physical end

The actual puncture chart is read in the original graph polar coordinates.
The logarithmic radius, periodic angular correction and puncture error have
all mixed radial and angular decay estimates on one entire physical tail.
-/
noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Topology Manifold
namespace SteklovLean.RegularEndPhysicalAsymptotics
open ImmersionCoordinates ImmersionMinimalCoordinates RegularEndCompactCore
open RegularEndGraph RegularEndConformalEmbedding RegularEndPhysicalChart
open RegularEndClosedTail RegularEndSmoothParametrization RegularEndCartesianParametrization
open ExteriorPunctureChart PuncturedInverseRemainder HorizontalConjugateMetric
open PolarReciprocalCoordinate PolarTailDerivatives

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M] [IsManifold I ∞ M]
  {F : C2Immersion (M := M) I}

/-- The literal original physical point at graph polar coordinates. -/
def physicalPoint (D : ExteriorRegularGraphEnd F) (r φ : ℝ) : M :=
  cartesianParam D (polarBase r φ)

/-- The original puncture chart evaluated at the original physical polar point. -/
def punctureReading (D : ExteriorRegularGraphEnd F) (p : OpenPartialHomeomorph M ℂ)
    (r φ : ℝ) : ℂ := p (physicalPoint D r φ)

/-- The actual cylindrical time of the physical puncture coordinate. -/
def cylinderTime (D : ExteriorRegularGraphEnd F) (p : OpenPartialHomeomorph M ℂ)
    (r φ : ℝ) : ℝ := -Real.log ‖punctureReading D p r φ‖

/-- The frame coordinate of the physical polar point is literally the polar base
point. This is the geometric bridge used to transport a chart tail estimate stated
in Cartesian frame coordinates to the physical rays `θ = π` and `θ = π / 2`. -/
theorem frameBase_physicalPoint (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hR : D.R < r) (hr : 1 < r) (φ : ℝ) :
    frameBase D (physicalPoint D r φ) = polarBase r φ := by
  have hbase : D.R < ‖polarBase r φ‖ ∧ 1 < ‖polarBase r φ‖ := by
    rw [norm_polarBase r φ (zero_lt_one.trans hr)]
    exact ⟨hR, hr⟩
  unfold physicalPoint
  rw [cartesianParam_chart D ⟨_, hbase⟩, frameBase_chart]

/-- The physical polar point lies on the actual end for every radius past the
puncture scale and every angle. -/
theorem physicalPoint_mem_endSet (D : ExteriorRegularGraphEnd F) {r : ℝ}
    (hR : D.R < r) (hr : 1 < r) (φ : ℝ) :
    physicalPoint D r φ ∈ D.endSet := by
  have hbase : D.R < ‖polarBase r φ‖ ∧ 1 < ‖polarBase r φ‖ := by
    rw [norm_polarBase r φ (zero_lt_one.trans hr)]
    exact ⟨hR, hr⟩
  have heq : physicalPoint D r φ = (D.chart ⟨_, hbase⟩ : M) := cartesianParam_chart D ⟨_, hbase⟩
  rw [heq]
  exact (D.chart ⟨_, hbase⟩).2

/-- All physical coordinate estimates for a fixed chart and its already constructed genuine
reciprocal analytic inverse. The chart is kept unchanged throughout the derivative argument. -/
theorem exists_asymptotics_for_chart (D : ExteriorRegularGraphEnd F)
    (e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)))
    (p : OpenPartialHomeomorph M ℂ) (a : OpenPartialHomeomorph ℂ ℂ)
    (δ S₀ : ℝ) (hai0 : a.symm 0 = 0) (hδ : 0 < δ) (hS₀ : 0 < S₀)
    (hia : AnalyticOnNhd ℝ a.symm (ball 0 δ))
    (hid : HasFDerivAt a.symm (ContinuousLinearMap.id ℝ ℂ) 0)
    (hQ : let Q := fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)
      AnalyticOnNhd ℝ Q (ball 0 δ) ∧ Q 0 = 0 ∧ HasFDerivAt Q (0 : ℂ →L[ℝ] ℂ) 0 ∧
      ∀ ξ ∈ ball 0 δ, a.symm ξ = ξ * (1 + Q ξ))
    (htail : ∀ q ∈ D.endSet, S₀ < frameRadius D q →
      q ∈ p.source ∧ p q ∈ a.source ∧
      (baseComplex (frameBase D q))⁻¹ ∈ ball 0 (δ / 2) ∧
      a (p q) = (baseComplex (frameBase D q))⁻¹ ∧
      a.symm ((baseComplex (frameBase D q))⁻¹) = p q) :
    ∃ L : ℂ → ℂ, ∃ θ : ℝ → ℝ → ℝ, ∃ ρ S : ℝ,
      L = LogarithmicCorrection.correction
        (fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)) ∧
      0 < δ ∧ 0 < ρ ∧ ρ < δ ∧ 0 < S ∧ D.R ≤ S ∧ 1 ≤ S ∧ 2 / ρ ≤ S ∧
      AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧ AnalyticOnNhd ℝ L (ball 0 ρ) ∧
      L 0 = 0 ∧ HasFDerivAt L (0 : ℂ →L[ℝ] ℂ) 0 ∧
      (∀ r φ : ℝ, θ r φ = φ - (L (reciprocal r φ)).im) ∧
      (∀ r φ : ℝ, θ r (φ + 2 * Real.pi) = θ r φ + 2 * Real.pi) ∧
      (∀ r : ℝ, S < r → ∀ φ : ℝ,
        physicalPoint D r φ ∈ D.endSet ∧ frameRadius D (physicalPoint D r φ) = r ∧
        physicalPoint D r φ ∈ p.source ∧ punctureReading D p r φ = a.symm (reciprocal r φ) ∧
        cylinderTime D p r φ = Real.log r - (L (reciprocal r φ)).re ∧
        punctureReading D p r φ = Complex.exp (-(cylinderTime D p r φ : ℂ) - (θ r φ : ℂ) * Complex.I)) ∧
      ∀ k ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, S < r → ∀ φ : ℝ,
        |mixedPartial (fun s ψ ↦ cylinderTime D p s ψ - Real.log s) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        |mixedPartial (fun s ψ ↦ θ s ψ - ψ) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        ‖mixedPartial (fun s ψ ↦ punctureReading D p s ψ - reciprocal s ψ) k ℓ r φ‖ ≤ C / r ^ (k + 2) := by
  let Q := fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)
  obtain ⟨hQa, hQ0, hQd, hQfac⟩ := hQ
  obtain ⟨ρ, hρ, hρδ, hlog, hLa, hL0, hLd, _, _⟩ :=
    LogarithmicCorrection.exists_disk hδ hQa hQ0 hQd
  let L := LogarithmicCorrection.correction Q
  change AnalyticOnNhd ℝ L (ball 0 ρ) at hLa
  change L 0 = 0 at hL0
  change HasFDerivAt L (0 : ℂ →L[ℝ] ℂ) 0 at hLd
  let θ := fun r φ : ℝ ↦ φ - (L (reciprocal r φ)).im
  let S := max S₀ (max D.R (max 1 (2 / ρ)))
  have hSS₀ : S₀ ≤ S := le_max_left _ _
  have hSD : D.R ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS1 : 1 ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSρ : 2 / ρ ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS : 0 < S := hS₀.trans_le hSS₀
  have hphysical (r : ℝ) (hr : S < r) (φ : ℝ) :
      physicalPoint D r φ ∈ D.endSet ∧ frameRadius D (physicalPoint D r φ) = r ∧
      physicalPoint D r φ ∈ p.source ∧ punctureReading D p r φ = a.symm (reciprocal r φ) ∧
      cylinderTime D p r φ = Real.log r - (L (reciprocal r φ)).re ∧
      punctureReading D p r φ = Complex.exp (-(cylinderTime D p r φ : ℂ) - (θ r φ : ℂ) * Complex.I) := by
    have hr0 : 0 < r := hS.trans hr
    have hbase : D.R < ‖polarBase r φ‖ ∧ 1 < ‖polarBase r φ‖ := by
      rw [norm_polarBase r φ hr0]
      exact ⟨hSD.trans_lt hr, hS1.trans_lt hr⟩
    have hpoint : physicalPoint D r φ = (D.chart ⟨polarBase r φ, hbase⟩ : M) :=
      cartesianParam_chart D ⟨_, hbase⟩
    have hqend : physicalPoint D r φ ∈ D.endSet := by rw [hpoint]; exact (D.chart ⟨_, hbase⟩).2
    have hqr : frameRadius D (physicalPoint D r φ) = r := by
      rw [hpoint, frameRadius_chart, norm_polarBase r φ hr0]
    have hqb : frameBase D (physicalPoint D r φ) = polarBase r φ := by rw [hpoint, frameBase_chart]
    obtain ⟨hqp, _, hξδ, _, hB⟩ := htail _ hqend (by rw [hqr]; exact hSS₀.trans_lt hr)
    rw [hqb, ← reciprocal_eq_inv_polar] at hB hξδ
    have hz : punctureReading D p r φ = a.symm (reciprocal r φ) := hB.symm
    have hsmall : r⁻¹ < ρ / 2 := (inv_lt_comm₀ hr0 (half_pos hρ)).mpr
      (by simpa only [inv_div] using hSρ.trans_lt hr)
    have hξρ : reciprocal r φ ∈ ball 0 ρ := by
      simpa only [mem_ball, dist_zero_right, norm_reciprocal hr0] using hsmall.trans (half_lt_self hρ)
    have hfactor := hz.trans (hQfac _ (ball_subset_ball hρδ.le hξρ))
    have hcyl := corrected_cylinder (Q := Q) (z := punctureReading D p r φ)
      hr0 φ (hlog _ hξρ).2.1 hfactor
    refine ⟨hqend, hqr, hqp, hz, hcyl.1, ?_⟩
    rw [show cylinderTime D p r φ = Real.log r - (L (reciprocal r φ)).re from hcyl.1]
    exact hcyl.2
  have hcomponent (B : ℂ →L[ℝ] ℝ) :
      AnalyticOnNhd ℝ (B ∘ L) (ball 0 ρ) ∧ (B ∘ L) 0 = 0 ∧
        HasFDerivAt (B ∘ L) (0 : ℂ →L[ℝ] ℝ) 0 := by
    refine ⟨fun ξ hξ ↦ (B.analyticAt _).comp (hLa ξ hξ), by simp [hL0], ?_⟩
    convert! B.hasFDerivAt.comp 0 hLd using 1
    simp
  have ht := hcomponent (-Complex.reCLM)
  have hθ := hcomponent (-Complex.imCLM)
  have hZa : AnalyticOnNhd ℝ (fun ξ ↦ a.symm ξ - ξ) (ball 0 ρ) :=
    fun ξ hξ ↦ (hia ξ (ball_subset_ball hρδ.le hξ)).sub analyticAt_id
  have hZ0 : a.symm 0 - 0 = 0 := by simp [hai0]
  have hZd : HasFDerivAt (fun ξ ↦ a.symm ξ - ξ) (0 : ℂ →L[ℝ] ℂ) 0 := by
    convert! hid.sub (hasFDerivAt_id (0 : ℂ)) using 1
    simp
  refine ⟨L, θ, ρ, S, rfl, hδ, hρ, hρδ, hS, hSD, hS1, hSρ, hia, hLa, hL0, hLd,
    fun _ _ ↦ rfl, ?_, hphysical, ?_⟩
  · intro r φ
    dsimp only [θ]
    rw [periodic r φ]
    ring
  · intro k ℓ
    obtain ⟨Ct, hCt, hct⟩ := exists_bound_of_reading hρ hS.le hSρ ht.1 ht.2.1 ht.2.2
      (F := fun s ψ ↦ cylinderTime D p s ψ - Real.log s) (by
        intro r hr φ
        rw [(hphysical r hr φ).2.2.2.2.1]
        change Real.log r - (L (reciprocal r φ)).re - Real.log r = -(L (reciprocal r φ)).re
        ring) k ℓ
    obtain ⟨Ca, hCa, hca⟩ := exists_bound_of_reading hρ hS.le hSρ hθ.1 hθ.2.1 hθ.2.2
      (F := fun s ψ ↦ θ s ψ - ψ) (by
        intro r _ φ
        change φ - (L (reciprocal r φ)).im - φ = -(L (reciprocal r φ)).im
        ring) k ℓ
    obtain ⟨Cz, hCz, hcz⟩ := exists_bound_of_reading hρ hS.le hSρ hZa hZ0 hZd
      (F := fun s ψ ↦ punctureReading D p s ψ - reciprocal s ψ) (by
        intro r hr φ
        rw [(hphysical r hr φ).2.2.2.1]) k ℓ
    refine ⟨max Ct (max Ca Cz), hCt.trans (le_max_left _ _), ?_⟩
    intro r hr φ
    have hden : 0 ≤ r ^ (k + 2) := pow_nonneg (hS.trans hr).le _
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using (hct r hr φ).trans
        (div_le_div_of_nonneg_right (le_max_left Ct (max Ca Cz)) hden)
    · simpa only [Real.norm_eq_abs] using (hca r hr φ).trans
        (div_le_div_of_nonneg_right ((le_max_left Ca Cz).trans (le_max_right Ct (max Ca Cz))) hden)
    · exact (hcz r hr φ).trans
        (div_le_div_of_nonneg_right ((le_max_right Ca Cz).trans (le_max_right Ct (max Ca Cz))) hden)

/-- Original geometry constructs the true physical coordinate errors and
proves all their mixed derivative decay estimates on one fixed radial tail.
The angular lift has its genuine period; no global inverse angle is assumed. -/
theorem exists_original_asymptotics (D : ExteriorRegularGraphEnd F)
    (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2) (hminimal : IsMinimalImmersion F hE) :
    ∃ u : WithLp 2 (ℝ × ℝ) → ℝ,
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ)),
    ∃ c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ)),
    ∃ p : OpenPartialHomeomorph M ℂ, ∃ a : OpenPartialHomeomorph ℂ ℂ,
    ∃ L : ℂ → ℂ, ∃ θ : ℝ → ℝ → ℝ, ∃ δ ρ S : ℝ,
      (∀ x, e x = coordinateMap u x) ∧ c = (physicalChart D).trans e ∧
      e.target = {y | targetRadius D < ‖y‖} ∧
      c.source = D.endSet ∩ (frameBase D) ⁻¹' e.source ∧
      (∀ q, p q = (baseComplex (c q))⁻¹) ∧
      (∀ z, p.symm z = c.symm (baseComplex.symm z⁻¹)) ∧
      p.source = c.source ∧ p.target = {z : ℂ | z ≠ 0 ∧ ‖z‖ < (targetRadius D)⁻¹} ∧
      ContMDiffOn I 𝓘(ℝ, ℂ) 2 p p.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I 2 p.symm p.target ∧
      (∀ z ∈ p.target, baseComplex (frameBase D (p.symm z)) = z⁻¹ + remainder e z) ∧
      (∀ z, a z = ReciprocalRemainderMap.coord (Function.update (remainder e) 0 0) z) ∧
      L = LogarithmicCorrection.correction
        (fun ξ ↦ a.symm ξ * Function.update (remainder e) 0 0 (a.symm ξ)) ∧
      0 < δ ∧ 0 < ρ ∧ ρ < δ ∧ 0 < S ∧ D.R ≤ S ∧ 1 ≤ S ∧ 2 / ρ ≤ S ∧
      AnalyticOnNhd ℝ a.symm (ball 0 δ) ∧ AnalyticOnNhd ℝ L (ball 0 ρ) ∧
      L 0 = 0 ∧ HasFDerivAt L (0 : ℂ →L[ℝ] ℂ) 0 ∧
      (∀ r φ : ℝ, θ r φ = φ - (L (reciprocal r φ)).im) ∧
      (∀ r φ : ℝ, θ r (φ + 2 * Real.pi) = θ r φ + 2 * Real.pi) ∧
      (∀ r : ℝ, S < r → ∀ φ : ℝ,
        physicalPoint D r φ ∈ D.endSet ∧ frameRadius D (physicalPoint D r φ) = r ∧
        physicalPoint D r φ ∈ p.source ∧ punctureReading D p r φ = a.symm (reciprocal r φ) ∧
        cylinderTime D p r φ = Real.log r - (L (reciprocal r φ)).re ∧
        punctureReading D p r φ = Complex.exp (-(cylinderTime D p r φ : ℂ) - (θ r φ : ℂ) * Complex.I)) ∧
      ∀ k ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, S < r → ∀ φ : ℝ,
        |mixedPartial (fun s ψ ↦ cylinderTime D p s ψ - Real.log s) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        |mixedPartial (fun s ψ ↦ θ s ψ - ψ) k ℓ r φ| ≤ C / r ^ (k + 2) ∧
        ‖mixedPartial (fun s ψ ↦ punctureReading D p s ψ - reciprocal s ψ) k ℓ r φ‖ ≤ C / r ^ (k + 2) := by
  obtain ⟨u, e, c, p, a, ε, δ, S₀, heq, hceq, het, hcs, hp, hpi, hps, hpt,
    hpc, hpic, hreading, _, ha, _, hai0, _, hδ, hS₀, _, _, _, hia, hid, hQdata, htail⟩ :=
    RegularEndReciprocalCoordinate.exists_original_inverse D hE hminimal
  obtain ⟨hQa, hQ0, hQd, hQfac, _, _⟩ := hQdata
  obtain ⟨L, θ, ρ, S, hrest⟩ := exists_asymptotics_for_chart D e p a δ S₀ hai0 hδ hS₀
    hia hid ⟨hQa, hQ0, hQd, hQfac⟩ htail
  exact ⟨u, e, c, p, a, L, θ, δ, ρ, S, heq, hceq, het, hcs, hp, hpi, hps, hpt,
    hpc, hpic, hreading, ha, hrest⟩

end SteklovLean.RegularEndPhysicalAsymptotics

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.physicalPoint

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.punctureReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.punctureReading

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.cylinderTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.cylinderTime

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.frameBase_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.frameBase_physicalPoint

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.physicalPoint_mem_endSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.physicalPoint_mem_endSet

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.exists_original_asymptotics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.exists_original_asymptotics

/-- info: 'SteklovLean.RegularEndPhysicalAsymptotics.exists_asymptotics_for_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndPhysicalAsymptotics.exists_asymptotics_for_chart
