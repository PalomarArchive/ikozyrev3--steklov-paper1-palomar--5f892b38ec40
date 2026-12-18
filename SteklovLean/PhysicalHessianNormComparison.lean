module

public import SteklovLean.OriginalCorrectedHessianLocalL2

@[expose] public section

noncomputable section
open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.PhysicalHessianNormComparison

/-- Pulling a model tensor into a two-dimensional orthonormal frame costs at
most twice its operator norm times the square of the coordinate-map norm. -/
theorem frame_bound {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OrthonormalBasis (Fin 2) ℝ V) (L : V →L[ℝ] E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (B (L (e i)) (L (e j)))^2) ≤
      2 * ‖B‖ * ‖L‖^2 := by
  have hb (i j : Fin 2) : ‖B (L (e i)) (L (e j))‖ ≤ ‖B‖ * ‖L‖^2 := by
    have hi : ‖L (e i)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (e i)
    have hj : ‖L (e j)‖ ≤ ‖L‖ := by simpa using L.le_opNorm (e j)
    calc
      ‖B (L (e i)) (L (e j))‖ ≤ ‖B‖ * ‖L (e i)‖ * ‖L (e j)‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖L‖ * ‖L‖ := by gcongr
      _ = ‖B‖ * ‖L‖^2 := by ring
  have hsq (i j : Fin 2) : (B (L (e i)) (L (e j)))^2 ≤ (‖B‖ * ‖L‖^2)^2 := by
    have := hb i j
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (B (L (e i)) (L (e j))), abs_nonneg (B (L (e i)) (L (e j)))]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hsq i j))
    simp only [Fin.sum_univ_two] at hh ⊢
    nlinarith

open ImmersionCoordinates ImmersionPullbackMetric InducedCorrectedHessianBundle
open WeakCorrectedHessianGluing
open GenuineWeakW22
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- On a compact chart piece, the four readings of a symmetric covariant tensor in the chart
frame control its intrinsic Hilbert--Schmidt norm with one uniform constant. -/
theorem exists_uniform_frame_bound
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (hE : finrank ℝ E = 2) (c : M) (b : Basis (Fin 2) ℝ E)
    {D : Set M} (hD : IsCompact D)
    (hDs : D ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D,
      ∀ B : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
      (∀ v w, B v w = B w v) →
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2,
          (B ((SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p) i)
            ((SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p) j)) ^ 2) ≤
        C * ∑ i : Fin 2, ∑ j : Fin 2,
          |B (RiemannianGradient.frame
              (trivializationAt E (TangentSpace I (M := M)) c) b i p)
            (RiemannianGradient.frame
              (trivializationAt E (TangentSpace I (M := M)) c) b j p)| := by
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  obtain ⟨A, hA, hcoord⟩ :=
    RiemannianGradient.exists_uniform_coord_bound τ b hD hDs
  refine ⟨2 * A ^ 2, mul_nonneg (by positivity) (sq_nonneg A), fun p hp B hsymm ↦ ?_⟩
  let q := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  let S : ℝ := ∑ i : Fin 2, ∑ j : Fin 2,
    |B (RiemannianGradient.frame τ b i p) (RiemannianGradient.frame τ b j p)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcomponent (a k : Fin 2) : |B (q a) (q k)| ≤ A ^ 2 * S := by
    have hfirst : ‖B (q a)‖ ≤ A * ∑ j, |B (q a) (RiemannianGradient.frame τ b j p)| :=
      hcoord p hp (B (q a))
    have hswap : (∑ j, |B (q a) (RiemannianGradient.frame τ b j p)|) =
        ∑ j, |B (RiemannianGradient.frame τ b j p) (q a)| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hsymm]
    have hrow (j : Fin 2) :
        |B (RiemannianGradient.frame τ b j p) (q a)| ≤
          ‖B (RiemannianGradient.frame τ b j p)‖ := by
      rw [← Real.norm_eq_abs]
      simpa only [q, OrthonormalBasis.norm_eq_one, mul_one] using
        (B (RiemannianGradient.frame τ b j p)).le_opNorm (q a)
    have hrows : (∑ j, |B (RiemannianGradient.frame τ b j p) (q a)|) ≤
        A * S := by
      calc
        _ ≤ ∑ j, ‖B (RiemannianGradient.frame τ b j p)‖ :=
          Finset.sum_le_sum fun j _ ↦ hrow j
        _ ≤ ∑ j, A * ∑ i,
            |B (RiemannianGradient.frame τ b j p)
              (RiemannianGradient.frame τ b i p)| :=
          Finset.sum_le_sum fun j _ ↦ hcoord p hp (B (RiemannianGradient.frame τ b j p))
        _ = A * S := by
          simp only [Finset.mul_sum, S]
    calc
      |B (q a) (q k)| ≤ ‖B (q a)‖ := by
        rw [← Real.norm_eq_abs]
        simpa only [q, OrthonormalBasis.norm_eq_one, mul_one] using (B (q a)).le_opNorm (q k)
      _ ≤ A * ∑ j, |B (q a) (RiemannianGradient.frame τ b j p)| := hfirst
      _ = A * ∑ j, |B (RiemannianGradient.frame τ b j p) (q a)| := by rw [hswap]
      _ ≤ A * (A * S) := mul_le_mul_of_nonneg_left hrows hA
      _ = A ^ 2 * S := by ring
  have hsq (a k : Fin 2) : (B (q a) (q k)) ^ 2 ≤ (A ^ 2 * S) ^ 2 := by
    have h := hcomponent a k
    nlinarith [sq_abs (B (q a) (q k)), abs_nonneg (B (q a) (q k)), sq_nonneg (A ^ 2 * S)]
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · have hsum := Finset.sum_le_sum
        (fun a (_ : a ∈ (Finset.univ : Finset (Fin 2))) ↦
          Finset.sum_le_sum
            (fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) ↦ hsq a k))
    have hfinal : (∑ a : Fin 2, ∑ k : Fin 2, (B (q a) (q k)) ^ 2) ≤
        (2 * A ^ 2 * S) ^ 2 := by
      simp only [Fin.sum_univ_two] at hsum ⊢
      nlinarith [hS, hA]
    simpa only [q, S] using hfinal

/-- The pointwise compact frame comparison integrates to an L2 estimate by the four physical
chart-frame readings. -/
theorem exists_weakLpTerm_le_four_frame
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    (hE : finrank ℝ E = 2) (c : M) (b : Basis (Fin 2) ℝ E)
    (ν : Measure M) {D : Set M} (hD : IsCompact D)
    (hDs : D ⊆ (chartAt H c).source) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ G : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
      (∀ p v w, G p v w = G p w v) →
      (∀ i j, MemLp (fun p ↦ G p
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I (M := M)) c) b i p)
        (RiemannianGradient.frame (trivializationAt E (TangentSpace I (M := M)) c) b j p))
          2 (ν.restrict D)) →
      AEStronglyMeasurable (intrinsicHessianHilbertSchmidtNorm (I := I) hE G) (ν.restrict D) →
      weakLpTerm (intrinsicHessianHilbertSchmidtNorm (I := I) hE G) (ν.restrict D) ≤
        C * ∑ i : Fin 2, ∑ j : Fin 2,
          weakLpTerm (fun p ↦ G p
            (RiemannianGradient.frame
              (trivializationAt E (TangentSpace I (M := M)) c) b i p)
            (RiemannianGradient.frame
              (trivializationAt E (TangentSpace I (M := M)) c) b j p)) (ν.restrict D) := by
  obtain ⟨C, hC, hframe⟩ := exists_uniform_frame_bound I hE c b hD hDs
  refine ⟨C, hC, fun G hsymm hmem hmeas ↦ ?_⟩
  let τ := trivializationAt E (TangentSpace I (M := M)) c
  let f : Fin 2 → Fin 2 → M → ℝ := fun i j p ↦ G p (RiemannianGradient.frame τ b i p)
    (RiemannianGradient.frame τ b j p)
  let q : Fin 2 → Fin 2 → M → ℝ := fun i j p ↦ |f i j p|
  let s : M → ℝ := q 0 0 + q 0 1 + (q 1 0 + q 1 1)
  have hf : ∀ i j, MemLp (f i j) 2 (ν.restrict D) := hmem
  have hq : ∀ i j, MemLp (q i j) 2 (ν.restrict D) := fun i j ↦ (hf i j).norm
  have hs : MemLp s 2 (ν.restrict D) := ((hq 0 0).add (hq 0 1)).add ((hq 1 0).add (hq 1 1))
  have hmono : eLpNorm (intrinsicHessianHilbertSchmidtNorm (I := I) hE G) 2
      (ν.restrict D) ≤ eLpNorm (C • s) 2 (ν.restrict D) := by
    apply eLpNorm_mono_ae hmeas
    filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
    have ht := hframe p hp (G p) (hsymm p)
    have hs0 : 0 ≤ s p := by
      change 0 ≤ q 0 0 p + q 0 1 p + (q 1 0 p + q 1 1 p)
      exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    change ‖intrinsicHessianHilbertSchmidtNorm (I := I) hE G p‖ ≤ ‖C * s p‖
    rw [Real.norm_of_nonneg
        (show 0 ≤ intrinsicHessianHilbertSchmidtNorm (I := I) hE G p by
          exact Real.sqrt_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hC hs0)]
    simpa only [intrinsicHessianHilbertSchmidtNorm, f, q, s, τ, Fin.sum_univ_two,
      Pi.add_apply] using ht
  have hreal := ENNReal.toReal_mono (hs.const_smul C).eLpNorm_ne_top hmono
  change weakLpTerm _ _ ≤ weakLpTerm (C • s) _ at hreal
  rw [weakLpTerm_smul, abs_of_nonneg hC] at hreal
  have hleft := weakLpTerm_add_le (hq 0 0) (hq 0 1)
  have hright := weakLpTerm_add_le (hq 1 0) (hq 1 1)
  have hall := weakLpTerm_add_le ((hq 0 0).add (hq 0 1)) ((hq 1 0).add (hq 1 1))
  have hqeq (i j : Fin 2) : weakLpTerm (q i j) (ν.restrict D) =
      weakLpTerm (f i j) (ν.restrict D) := by
    unfold weakLpTerm q
    change (eLpNorm (fun p ↦ ‖f i j p‖) 2 (ν.restrict D)).toReal = _
    rw [eLpNorm_norm _ (hf i j).aestronglyMeasurable]
  apply hreal.trans
  apply mul_le_mul_of_nonneg_left (hall.trans (add_le_add hleft hright)) hC |>.trans_eq
  rw [hqeq 0 0, hqeq 0 1, hqeq 1 0, hqeq 1 1]
  simp only [Fin.sum_univ_two, f, τ]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] in
/-- At each chart centre, a neighbourhood admits a uniform comparison of the
actual physical Hilbert--Schmidt norm with every model bilinear tensor norm. -/
theorem exists_neighbourhood (F : C2Immersion (M := M) I)
    (hE : finrank ℝ E = 2) (c : M) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ p ∈ U, ∀ B : E →L[ℝ] E →L[ℝ] ℝ,
        intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (fun q ↦ chartCovariantTwoTensor F c q B) p ≤ C * ‖B‖ := by
  intro g instMetric
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨D, hD, hd⟩ := eventually_norm_trivializationAt_lt E (fun p : M ↦ TangentSpace I p) c
  obtain ⟨U, hUsub, hU, hc⟩ := mem_nhds_iff.mp hd
  refine ⟨2 * D^2, by positivity, U, hU, hc, ?_⟩
  intro p hp B
  let e := SecondOrderPre.pointwiseOrthonormalBasisFin2 I hE p
  let L := (trivializationAt E (TangentSpace I (M := M)) c).continuousLinearMapAt ℝ p
  have hbound := frame_bound e L B
  change Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (B (L (e i)) (L (e j)))^2) ≤ _
  apply hbound.trans
  have hLp : ‖L‖ ≤ D := (hUsub hp).le
  have hsq : ‖L‖^2 ≤ D^2 := by nlinarith [norm_nonneg L]
  nlinarith [norm_nonneg B]

/-- Actual weak second data supply a local L2 majorant for the physical
Hilbert--Schmidt reading. Measurability of that reading is a separate step. -/
theorem exists_local_majorant (F : C2Immersion (M := M) I)
    (μ : Measure E) (b : Basis (Fin 2) ℝ E) (hE : finrank ℝ E = 2)
    (c : M) (f : M → ℝ) (first : Fin 2 → E → ℝ)
    (second : Fin 2 → Fin 2 → E → ℝ) (S : Set E)
    (Hweak : ∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ
      (ClosableManifold.chartRep I c f) (first i) (second i j) (b i) (b j) S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ D : E → ℝ,
      (∀ K : Set E, IsCompact K → K ⊆ S → K ⊆ (extChartAt I c).target →
        MemLp D 2 (μ.restrict K)) ∧
      ∀ y ∈ (extChartAt I c).target, (extChartAt I c).symm y ∈ U →
        intrinsicHessianHilbertSchmidtNorm (I := I) hE
          (localCorrectedHessianFromChart F b c first second) ((extChartAt I c).symm y) ≤ D y := by
  intro g instMetric
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
  obtain ⟨C, hC, U, hU, hc, hbound⟩ := exists_neighbourhood I F hE c
  let A := fun y ↦ CovariantHessianTransition.correctedChartHessian
    (WeakCotangentTransition.basisCovector b (fun i ↦ first i y))
    (WeakCorrectedHessianTransition.basisBilinear b (fun i j ↦ second i j y))
    (InducedLeviChristoffelTransition.inducedLeviChristoffel F c ((extChartAt I c).symm y))
  refine ⟨U, hU, hc, (fun y ↦ C * ‖A y‖), ?_, ?_⟩
  · intro K hK hKS hKT
    exact (OriginalCorrectedHessianLocalL2.tensor I F μ b c f first second hK hKS hKT Hweak).norm.const_mul C
  · intro y hy hyU
    have hb := hbound _ hyU (A y)
    convert hb using 1
    unfold intrinsicHessianHilbertSchmidtNorm
    dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold localCorrectedHessianFromChart localCorrectedHessian
    dsimp only
    rw [(extChartAt I c).right_inv hy]

end SteklovLean.PhysicalHessianNormComparison

/-- info: 'SteklovLean.PhysicalHessianNormComparison.frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormComparison.frame_bound

/-- info: 'SteklovLean.PhysicalHessianNormComparison.exists_uniform_frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormComparison.exists_uniform_frame_bound

/-- info: 'SteklovLean.PhysicalHessianNormComparison.exists_weakLpTerm_le_four_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormComparison.exists_weakLpTerm_le_four_frame

/-- info: 'SteklovLean.PhysicalHessianNormComparison.exists_neighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormComparison.exists_neighbourhood

/-- info: 'SteklovLean.PhysicalHessianNormComparison.exists_local_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PhysicalHessianNormComparison.exists_local_majorant
