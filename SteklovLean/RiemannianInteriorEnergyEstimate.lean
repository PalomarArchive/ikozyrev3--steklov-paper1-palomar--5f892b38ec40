module

public import SteklovLean.PairInteriorCutoffs
public import SteklovLean.RiemannianFlatLocalization
public import SteklovLean.RiemannianPairFluxBounds
public import SteklovLean.PlaneWeakEnergyEstimate

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Topology BigOperators
namespace SteklovLean.RiemannianInteriorEnergyEstimate
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E) (c : M)


/-- Literal scalar cutoff reading used by the original approximation. -/
def scalar (ψ f : E → ℝ) (y : ℝ × ℝ) : ℝ :=
  ψ ((BasisPairJacobian.toPair b).symm y)*f ((BasisPairJacobian.toPair b).symm y)

/-- Literal first Leibniz reading, retaining the original geometric covector. -/
def first (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (i : Fin 2) (y : ℝ × ℝ) : ℝ :=
  OriginalFlatLocalization.first I b c ψ f G i ((BasisPairJacobian.toPair b).symm y)

/-- The unlocalized original weak covector reading in pair coordinates. -/
def raw_first (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (i : Fin 2) (y : ℝ × ℝ) : ℝ :=
  InvariantFieldChartLimits.gradientFieldChartReading I b c G i ((BasisPairJacobian.toPair b).symm y)

/-- With the jointly chosen cutoffs and actual localized H1 approximation,
the intrinsic Riemannian weak equation yields a uniform gradient-difference
energy bound for the unlocalized original covector readings. No coefficient bounds or target energy estimates are inputs. -/
theorem on_cutoffs (ψ f : E → ℝ) (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (ρ η : ℝ × ℝ → ℝ)
    (x : E) (r : ℝ) (hr : 0 < r)
    (houter : Metric.closedBall x (4*r) ⊆ ClosableManifold.chartU I c)
    (hψs : tsupport ψ ⊆ ClosableManifold.chartU I c)
    (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ BasisPairJacobian.toPair b '' Metric.closedBall x (2*r))
    (hrange : ∀ y, η y^2 ≤ 1) (δf : ℝ) (hδf : 0 < δf)
    (hflat : ∀ y ∈ tsupport η, ∀ (v : ℝ × ℝ) (h : ℝ), ‖h•v‖ < δf →
      (ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm y)] fun _ ↦ 1) ∧
      (ψ =ᶠ[𝓝 ((BasisPairJacobian.toPair b).symm (y+h•v))] fun _ ↦ 1))
    (u : ℕ → ℝ × ℝ → ℝ) (hu : ∀ n, ContDiff ℝ 2 (u n))
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp (scalar b ψ f) 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun y ↦ u n y-scalar b ψ f y) 2 volume).toReal) atTop (𝓝 0))
    (hDu : ∀ n i, MemLp (fun y ↦ fderiv ℝ (u n) y (BasisPairJacobian.toPair b (b i))) 2 volume)
    (hJ : ∀ i, MemLp (first I b c ψ f G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun y ↦
      fderiv ℝ (u n) y (BasisPairJacobian.toPair b (b i))-first I b c ψ f G i y) 2 volume).toReal)
      atTop (𝓝 0))
    (hρ : ∀ S : Set (ℝ × ℝ), IsCompact S → S ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c →
      MemLp ρ 2 (volume.restrict S))
    (hA : ∀ S : Set (ℝ × ℝ), IsCompact S → S ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c →
      ∀ i, MemLp (fun y ↦ RiemannianWeakFluxL2.flux I b c G i ((BasisPairJacobian.toPair b).symm y))
        2 (volume.restrict S))
    (Hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ BasisPairJacobian.toPair b '' ClosableManifold.chartU I c →
      (∑ i : Fin 2, ∫ y, fderiv ℝ φ y (BasisPairJacobian.toPair b (b i))*
        RiemannianWeakFluxL2.flux I b c G i ((BasisPairJacobian.toPair b).symm y)) = ∫ y, φ y*ρ y) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ (k : Fin 2) (h : ℝ),
      ‖h•BasisPairJacobian.toPair b (b k)‖ < δ →
      IntegrableOn (fun y ↦ η y^2*∑ i : Fin 2,
        (PlaneDifferenceIntegration.quotient (raw_first I b c G i) (BasisPairJacobian.toPair b (b k)) h y)^2)
        (BasisPairJacobian.toPair b '' Metric.closedBall x (2*r)) volume ∧
      (∫ y in BasisPairJacobian.toPair b '' Metric.closedBall x (2*r), η y^2*∑ i : Fin 2,
        (PlaneDifferenceIntegration.quotient (raw_first I b c G i) (BasisPairJacobian.toPair b (b k)) h y)^2) ≤ M := by
  let K := BasisPairJacobian.toPair b '' Metric.closedBall x (2*r)
  let U := BasisPairJacobian.toPair b '' ClosableManifold.chartU I c
  let w := fun i ↦ BasisPairJacobian.toPair b (b i)
  have hK : IsCompact K := (isCompact_closedBall x (2*r)).image (BasisPairJacobian.toPair b).continuous
  have hKU : K ⊆ U := image_mono ((Metric.closedBall_subset_closedBall (by linarith)).trans houter)
  have hU : IsOpen U := (BasisPairJacobian.toPair b).toHomeomorph.isOpenMap _ (ChartBridge.isOpen_chartU' I c)
  obtain ⟨κ, C, B, δa, hκ, hC, hB, hδa, hcoeff⟩ := RiemannianPairFluxBounds.on_ball (I := I) b c x r hr houter
  obtain ⟨D, hD, hdη⟩ := PairInteriorCutoffs.derivative_bound b η hη hK
  have hloc {z : E} (hz : ψ =ᶠ[𝓝 z] fun _ ↦ 1) : z ∈ ClosableManifold.chartU I c := by
    apply hψs
    apply subset_tsupport ψ
    show ψ z ≠ 0
    rw [hz.self_of_nhds]
    norm_num
  have hf0 y (hy : y ∈ tsupport η) := (hflat y hy 0 0 (by simpa using hδf)).1
  have hflux y (hy : y ∈ tsupport η) (i : Fin 2) :=
    RiemannianFlatLocalization.flux_eq I b c ψ f G i (hloc (hf0 y hy)) (hf0 y hy)
  have hshift k h (hh : ‖h•w k‖ < min δf δa) y (hy : y ∈ tsupport η) (i : Fin 2) :=
    RiemannianFlatLocalization.flux_eq I b c ψ f G i
      (hloc (hflat y hy (w k) h (lt_of_lt_of_le hh (min_le_left _ _))).2)
      (hflat y hy (w k) h (lt_of_lt_of_le hh (min_le_left _ _))).2
  have hc k h (hh : ‖h•w k‖ < min δf δa) := hcoeff k h (lt_of_lt_of_le hh (min_le_right _ _))
  obtain ⟨Ds, hDs, δ, hδ, S, hS, hSU, hb⟩ := PlaneWeakEnergyEstimate.bound η hη hK hηs
    hu w huL hf hv hDu hJ hd hU hKU hρ
    (fun i y ↦ RiemannianWeakFluxL2.flux I b c G i ((BasisPairJacobian.toPair b).symm y))
    (RiemannianPairFluxBounds.coeff (I := I) b c) hA Hweak κ C B D (min δf δa) hκ hC.le hD.le
    (lt_min hδf hδa) (fun y _ ↦ hrange y) hflux hshift
    (fun k h hh ↦ (hc k h hh).1) (fun k h hh ↦ (hc k h hh).2.1)
    (fun k h hh y hy ↦ ((hc k h hh).2.2 y hy).1)
    (fun k h hh y hy ↦ ((hc k h hh).2.2 y hy).2.1)
    (fun k h hh y hy ↦ ((hc k h hh).2.2 y hy).2.2) hdη
  let R := fun k : Fin 2 ↦ (2+κ)*B*(∫ y in K, ∑ i : Fin 2, (first I b c ψ f G i y)^2)+
    ((2*C+κ)*4*D+2*κ^2*Ds)*(∫ y, (first I b c ψ f G k y)^2)+4*(∫ y in S, (ρ y)^2)
  have hR (k : Fin 2) : R k ≤ |R 0|+|R 1|+1 := by
    fin_cases k
    · change R 0 ≤ |R 0|+|R 1|+1
      linarith [le_abs_self (R 0), abs_nonneg (R 1)]
    · change R 1 ≤ |R 0|+|R 1|+1
      linarith [le_abs_self (R 1), abs_nonneg (R 0)]
  refine ⟨(|R 0|+|R 1|+1)/(κ^2/2), min δ δf, by positivity, lt_min hδ hδf, ?_⟩
  intro k h hh
  have hhδ := lt_of_lt_of_le hh (min_le_left _ _)
  have hhf := lt_of_lt_of_le hh (min_le_right _ _)
  obtain ⟨hi, he⟩ := hb k h hhδ
  have hread : (fun y ↦ η y^2*∑ i : Fin 2,
      (PlaneDifferenceIntegration.quotient (first I b c ψ f G i) (w k) h y)^2) =
      (fun y ↦ η y^2*∑ i : Fin 2,
        (PlaneDifferenceIntegration.quotient (raw_first I b c G i) (w k) h y)^2) := by
    funext y
    by_cases hy : y ∈ tsupport η
    · obtain ⟨h0, h1⟩ := hflat y hy (w k) h hhf
      have hq (i : Fin 2) := (OriginalFlatLocalization.differences I b c ψ f G i y (w k) h
        (hloc h0) (hloc h1) h0 h1).2
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z : ℝ ↦ z^2) (show PlaneDifferenceIntegration.quotient
        (first I b c ψ f G i) (w k) h y = PlaneDifferenceIntegration.quotient
          (raw_first I b c G i) (w k) h y from hq i)
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_pow (by decide : 2 ≠ 0), zero_mul]
  rw [hread] at hi he
  refine ⟨hi, (le_div_iff₀ (by positivity : 0 < κ^2/2)).mpr ?_⟩
  have hbound := he.trans (hR k)
  simpa only [K, w, mul_comm] using hbound

end SteklovLean.RiemannianInteriorEnergyEstimate

/-- info: 'SteklovLean.RiemannianInteriorEnergyEstimate.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorEnergyEstimate.scalar

/-- info: 'SteklovLean.RiemannianInteriorEnergyEstimate.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorEnergyEstimate.first

/-- info: 'SteklovLean.RiemannianInteriorEnergyEstimate.raw_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorEnergyEstimate.raw_first

/-- info: 'SteklovLean.RiemannianInteriorEnergyEstimate.on_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorEnergyEstimate.on_cutoffs
