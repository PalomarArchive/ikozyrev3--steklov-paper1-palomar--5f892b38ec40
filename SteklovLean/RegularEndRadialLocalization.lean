module

public import SteklovLean.RegularEndRadialCutoff
public import SteklovLean.RegularEndWeightGrowth
public import SteklovLean.WeakCutoffEnergy

@[expose] public section

/-! # Localization of the actual radial derivative integral to end tails
A threshold depending only on the finite original end geometry makes the
cutoff covector vanish off the genuine radial tails. On each tail the physical
weak integral has the literal radial profile coefficient and radius covector.
No cut-conormal or asymptotic-flux identification is assumed here.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.RegularEndRadialLocalization
open ImmersionCoordinates RegularEndCompactCore RegularEndCutoffWeight RegularEndClosedTail
open RegularEndWeightGrowth CutoffInfinity.Witness WeakW12Carrier WeakCovectorPairing

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H} [ChartedSpace H M]
  {F : C2Immersion (M := M) I}

/-- The open tail in the original surface, beyond the actual end-weight transition. -/
def tail (D : ExteriorRegularGraphEnd F) (R₀ : ℝ) : Set M :=
  D.endSet ∩ {p | 2 * R₀ < frameRadius D p}

variable [T2Space M] {J : Type*} [Fintype J]
  (D : J → ExteriorRegularGraphEnd F) (R₀ : J → ℝ)
  (hdisj : Pairwise (fun a c ↦ Disjoint (D a).endSet (D c).endSet))
  (hDR : ∀ a, (D a).R < R₀ a) (hR₀ : ∀ a, 1 < R₀ a)

include hdisj hDR hR₀

/-- A single geometric threshold makes the actual covector vanish everywhere
off the disjoint end tails, before choosing any weak inputs. -/
theorem eventually_derivative_zero_off_tails :
    ∀ᶠ n in atTop, ∀ p : M, (∀ a, p ∉ tail (D a) (R₀ a)) →
      mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p = 0 := by
  classical
  let B : ℝ := 1 + ∑ a, 2 * R₀ a
  have hs (a : J) (_ : a ∈ Finset.univ) : 0 ≤ 2 * R₀ a :=
    mul_nonneg (by norm_num) (zero_le_one.trans (hR₀ a).le)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg hs)
  have hweight (p : M) (hp : ∀ a, p ∉ tail (D a) (R₀ a)) : globalWeight D R₀ p ≤ B := by
    by_cases he : ∃ a, p ∈ (D a).endSet
    · obtain ⟨a, ha⟩ := he
      have hr : frameRadius (D a) p ≤ 2 * R₀ a :=
        le_of_not_gt (fun h ↦ hp a ⟨ha, h⟩)
      rw [globalWeight_on_end D R₀ hdisj a ha]
      exact (radialWeight_le_one_add (show 0 ≤ frameRadius (D a) p by
        rw [frameRadius_eq_norm]; exact norm_nonneg _)).trans
          ((add_le_add le_rfl hr).trans
            (add_le_add le_rfl (Finset.single_le_sum hs (Finset.mem_univ a))))
    · have hw : globalWeight D R₀ p = 1 := by
        have hz (a : J) := endWeight_of_not_mem (D a) (R₀ a) (fun h ↦ he ⟨a, h⟩)
        simp only [globalWeight, hz, Finset.prod_const_one]
      exact hw.le.trans hB
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log B)
  filter_upwards [eventually_ge_atTop N] with n hn p hp
  have hw := one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p
  have ht : Real.log (globalWeight D R₀ p) / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) psiB.rIn := by
    change dist (Real.log (globalWeight D R₀ p) / ((n : ℝ) + 1)) 0 < (1 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hw) (npos n).le),
      div_lt_one (npos n)]
    exact (Real.log_le_log (zero_lt_one.trans_le hw) (hweight p hp)).trans_lt
      ((hN.trans (Nat.cast_le.mpr hn)).trans_lt (lt_add_one _))
  have hd : deriv (psiB : ℝ → ℝ) (Real.log (globalWeight D R₀ p) / ((n : ℝ) + 1)) = 0 := by
    simpa using (psiB.eventuallyEq_one_of_mem_ball ht).deriv_eq
  ext v
  simp only [RegularEndRadialCutoff.mvfderiv_chi D R₀ hDR hR₀, hd, zero_div,
    zero_mul, zero_apply]

section Metric
variable [RiemannianBundle (fun p : M ↦ TangentSpace I p)]

/-- Literal radial derivative density on one original end, with the full weak
covectors paired by the surface metric. It is still a volume integrand. -/
def radialDensity (D : ExteriorRegularGraphEnd F) (n : ℕ)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) (p : M) : ℝ :=
  (deriv (psiB : ℝ → ℝ) (Real.log (frameRadius D p) / ((n : ℝ) + 1)) /
    (((n : ℝ) + 1) * frameRadius D p)) *
      (fu p * pair I p (dv p) (mvfderiv I (frameRadius D) p) -
        fv p * pair I p (du p) (mvfderiv I (frameRadius D) p))

include hdisj hDR hR₀ in
private theorem density_eq_on_tail (a : J) (n : ℕ)
    (fu fv : M → ℝ) (du dv : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    {p : M} (hp : p ∈ tail (D a) (R₀ a)) :
    fu p * pair I p (dv p) (mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p) -
      fv p * pair I p (du p) (mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p) =
      radialDensity (D a) n fu fv du dv p := by
  have hd : mvfderiv I (RegularEndRadialCutoff.chi D R₀ n) p =
      (deriv (psiB : ℝ → ℝ) (Real.log (frameRadius (D a) p) / ((n : ℝ) + 1)) /
        (((n : ℝ) + 1) * frameRadius (D a) p)) • mvfderiv I (frameRadius (D a)) p := by
    ext v
    exact RegularEndRadialCutoff.mvfderiv_chi_on_end D R₀ hdisj hDR hR₀ a n hp.1 hp.2 v
  rw [hd, pair_symm I p (dv p), pair_symm I p (du p)]
  change fu p * (_ * pair I p (mvfderiv I (frameRadius (D a)) p) (dv p)) -
    fv p * (_ * pair I p (mvfderiv I (frameRadius (D a)) p) (du p)) = _
  rw [pair_symm I p (mvfderiv I (frameRadius (D a)) p) (dv p),
    pair_symm I p (mvfderiv I (frameRadius (D a)) p) (du p)]
  unfold radialDensity
  ring

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p)]
  (μ : Measure (WithLp 2 (ℝ × ℝ))) [μ.IsAddHaarMeasure]
  (b : Module.Basis (Fin 2) ℝ (WithLp 2 (ℝ × ℝ)))

/-- The physical integral of every full weak pair localizes to the sum of
literal radial tail densities. All integrabilities follow from weak energy
estimates and the geometric compact support, without a ready flux premise. -/
theorem eventually_integral_eq_sum_tails
    (hproper : IsProperMap F.toFun) {K : Set M} (hK : IsCompact K)
    (hcover : K ∪ ⋃ a, (D a).endSet = Set.univ) (δ : ℝ) :
    ∀ᶠ n in atTop, ∀ u v : Carrier I μ b (globalWeight D R₀) δ,
      let rm := Pointwise.riemannianMeasure I μ b
      let fu := (raw I μ b u).1
      let fv := (raw I μ b v).1
      let du := (raw I μ b u).2
      let dv := (raw I μ b v).2
      let χ := RegularEndRadialCutoff.chi D R₀ n
      Integrable (fun p ↦ fu p * pair I p (dv p) (mvfderiv I χ p) -
        fv p * pair I p (du p) (mvfderiv I χ p)) rm ∧
      (∀ a, IntegrableOn (radialDensity (D a) n fu fv du dv) (tail (D a) (R₀ a)) rm) ∧
      (∫ p, fu p * pair I p (dv p) (mvfderiv I χ p) -
        fv p * pair I p (du p) (mvfderiv I χ p) ∂rm) =
        ∑ a, ∫ p in tail (D a) (R₀ a), radialDensity (D a) n fu fv du dv p ∂rm := by
  classical
  have ht (a : J) : MeasurableSet (tail (D a) (R₀ a)) :=
    ((D a).endSet_open.inter (isOpen_lt continuous_const (continuous_frameRadius (D a)))).measurableSet
  have htd : Pairwise (fun a c ↦ Disjoint (tail (D a) (R₀ a)) (tail (D c) (R₀ c))) :=
    fun a c hac ↦ (hdisj hac).mono inter_subset_left inter_subset_left
  filter_upwards [eventually_derivative_zero_off_tails D R₀ hdisj hDR hR₀] with n hn
  intro u v rm fu fv du dv χ
  let f : M → ℝ := fun p ↦ fu p * pair I p (dv p) (mvfderiv I χ p) -
    fv p * pair I p (du p) (mvfderiv I χ p)
  have hrho := (contMDiff_two_globalWeight D R₀ hDR hR₀).continuous
  have hpos (p : M) := zero_lt_one.trans_le (one_le_globalWeight D R₀ (fun a ↦ (hR₀ a).le) p)
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ := (RegularEndRadialCutoff.contMDiff_chi D R₀ hDR hR₀ n).of_le (by norm_num)
  have hχc := RegularEndRadialCutoff.hasCompactSupport_chi D R₀ hdisj hDR hR₀ hproper hK hcover n
  have hi : Integrable f rm :=
    (WeakCutoffEnergy.split_energy I μ b hrho hpos hχ hχc v u).2.1.sub
      (WeakCutoffEnergy.split_energy I μ b hrho hpos hχ hχc u v).2.1
  have he (a : J) : f =ᵐ[rm.restrict (tail (D a) (R₀ a))] radialDensity (D a) n fu fv du dv :=
    (ae_restrict_iff' (ht a)).mpr (Eventually.of_forall fun p hp ↦
      density_eq_on_tail D R₀ hdisj hDR hR₀ a n fu fv du dv hp)
  have hz (p : M) (hp : p ∉ ⋃ a, tail (D a) (R₀ a)) : f p = 0 := by
    have hd := hn p (fun a ha ↦ hp (mem_iUnion.mpr ⟨a, ha⟩))
    change fu p * pair I p (dv p) (mvfderiv I χ p) -
      fv p * pair I p (du p) (mvfderiv I χ p) = 0
    rw [hd, pair_symm I p (dv p) 0, pair_symm I p (du p) 0]
    simp only [pair, zero_apply, mul_zero, sub_self]
  refine ⟨hi, fun a ↦ hi.integrableOn.congr (he a), ?_⟩
  exact (WeakSupportedVolume.integrable_integral_of_zero_off rm (MeasurableSet.iUnion ht)
    hi.integrableOn (Eventually.of_forall hz)).2.trans
      ((integral_iUnion_fintype ht htd (fun _ ↦ hi.integrableOn)).trans
        (Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (he a)))

end Metric
end SteklovLean.RegularEndRadialLocalization

/-- info: 'SteklovLean.RegularEndRadialLocalization.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialLocalization.tail

/-- info: 'SteklovLean.RegularEndRadialLocalization.eventually_derivative_zero_off_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialLocalization.eventually_derivative_zero_off_tails

/-- info: 'SteklovLean.RegularEndRadialLocalization.radialDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialLocalization.radialDensity

/-- info: 'SteklovLean.RegularEndRadialLocalization.eventually_integral_eq_sum_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialLocalization.eventually_integral_eq_sum_tails
