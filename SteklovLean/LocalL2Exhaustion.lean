module

public import SteklovLean.ChartLimitConsistency

@[expose] public section

/-!
# Gluing local L² limits over an open test domain

Compact exhaustion and almost-everywhere gluing are performed in the model
space. No global integrability bound or manifold completeness is asserted.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SteklovLean.LocalL2Exhaustion

section Exhaustion

variable {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
  [SecondCountableTopology E]

/-- An open set admits ambient compact pieces, nested inside the next interior,
whose interiors eventually contain every compact subset of the open set. -/
theorem exists_compact_exhaustion {U : Set E} (hU : IsOpen U) :
    ∃ K : ℕ → Set E,
      (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧ Monotone K ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (∀ x ∈ U, ∃ n, x ∈ K n) ∧
      (∀ S : Set E, IsCompact S → S ⊆ U → ∃ n, S ⊆ interior (K n)) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let Q := CompactExhaustion.choice U
  let K : ℕ → Set E := fun n ↦ Subtype.val '' Q n
  have hK : ∀ n, IsCompact (K n) := fun n ↦ (Q.isCompact n).image continuous_subtype_val
  have hKU : ∀ n, K n ⊆ U := fun _ _ hx ↦ by
    obtain ⟨x, _, rfl⟩ := hx
    exact x.property
  have hmono : Monotone K := fun _ _ h ↦ image_mono (Q.subset h)
  have hnext : ∀ n, K n ⊆ interior (K (n + 1)) := by
    intro n
    apply (image_mono (Q.subset_interior_succ n)).trans
    exact interior_maximal (image_mono interior_subset)
      (hU.isOpenMap_subtype_val _ isOpen_interior)
  have hcover : ∀ x ∈ U, ∃ n, x ∈ K n := by
    intro x hx
    obtain ⟨n, hn⟩ := Q.exists_mem ⟨x, hx⟩
    exact ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  refine ⟨K, hK, hKU, hmono, hnext, hcover, ?_⟩
  intro S hS hSU
  refine hS.elim_directed_cover (interior ∘ K) (fun _ ↦ isOpen_interior) ?_ ?_
  · intro x hx
    obtain ⟨n, hn⟩ := hcover x (hSU hx)
    exact mem_iUnion.2 ⟨n + 1, hnext n hn⟩
  · exact Monotone.directed_le fun _ _ h ↦ interior_mono (hmono h)

end Exhaustion

section Glue

variable {E : Type*} [MeasurableSpace E]

/-- Select the first compact containing a point of the open domain and use zero
outside it. Only a.e. compatibility, not pointwise matching, will be required. -/
def exhaustionGlue (U : Set E) (K : ℕ → Set E)
    (hcover : ∀ x ∈ U, ∃ n, x ∈ K n) (f : ℕ → E → ℝ) : E → ℝ := by
  classical
  exact fun x ↦ if hx : x ∈ U then f (Nat.find (hcover x hx)) x else 0

/-- First-piece selection agrees a.e. with every compatible local representative.
No Borel representative of the functions is needed for this equality statement. -/
theorem exhaustionGlue_ae_eq (μ : Measure E) (U : Set E) (K : ℕ → Set E)
    (hcover : ∀ x ∈ U, ∃ n, x ∈ K n) (f : ℕ → E → ℝ)
    (hK : ∀ n, MeasurableSet (K n)) (hKU : ∀ n, K n ⊆ U)
    (hcompat : ∀ m n, f m =ᵐ[μ.restrict (K m ∩ K n)] f n) (n : ℕ) :
    exhaustionGlue U K hcover f =ᵐ[μ.restrict (K n)] f n := by
  classical
  apply (ae_restrict_iff' (hK n)).2
  have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, x ∈ K m ∩ K n → f m x = f n x := by
    apply ae_all_iff.2
    intro m
    exact (ae_restrict_iff' ((hK m).inter (hK n))).1 (hcompat m n)
  filter_upwards [hall] with x hx hxn
  have hxU := hKU n hxn
  simp only [exhaustionGlue, dite_eq_left hxU]
  exact hx _ ⟨Nat.find_spec (hcover x hxU), hxn⟩

end Glue

section LocalLimits

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  (μ : Measure E)

omit [NormedAddCommGroup E] in
/-- Two actual L² limits of the same functions agree almost everywhere. -/
theorem ae_eq_of_L2_limits {f : ℕ → E → ℝ} {f₀ f₁ : E → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (h₀ : MemLp f₀ 2 μ) (h₁ : MemLp f₁ 2 μ)
    (hl₀ : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - f₀ x) 2 μ).toReal) atTop (𝓝 0))
    (hl₁ : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - f₁ x) 2 μ).toReal) atTop (𝓝 0)) :
    f₀ =ᵐ[μ] f₁ := by
  let q := fun k ↦ (hf k).toLp (f k)
  have hq₀ : Tendsto q atTop (𝓝 (h₀.toLp f₀)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [q, Lp.dist_edist, Lp.edist_toLp_toLp]
    exact hl₀
  have hq₁ : Tendsto q atTop (𝓝 (h₁.toLp f₁)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [q, Lp.dist_edist, Lp.edist_toLp_toLp]
    exact hl₁
  exact (MemLp.toLp_eq_toLp_iff h₀ h₁).mp (tendsto_nhds_unique hq₀ hq₁)

/-- Compact-local L² limits are unique on the whole open domain, independently
of the exhaustion and of the local representatives selected in its construction. -/
theorem ae_eq_of_locallyL2_limits [LocallyCompactSpace E] [SecondCountableTopology E]
    {U : Set E} (hU : IsOpen U) {f : ℕ → E → ℝ} {f₀ f₁ : E → ℝ}
    (hf : ∀ k (S : Set E), IsCompact S → S ⊆ U → MemLp (f k) 2 (μ.restrict S))
    (h₀ : ∀ S : Set E, IsCompact S → S ⊆ U → MemLp f₀ 2 (μ.restrict S))
    (h₁ : ∀ S : Set E, IsCompact S → S ⊆ U → MemLp f₁ 2 (μ.restrict S))
    (hl₀ : WeakDerivativeLimits.TendstoLocallyL2 μ U f f₀)
    (hl₁ : WeakDerivativeLimits.TendstoLocallyL2 μ U f f₁) :
    f₀ =ᵐ[μ.restrict U] f₁ := by
  obtain ⟨K, hK, hKU, _, _, hcover, _⟩ := exists_compact_exhaustion hU
  have hUnion : ⋃ n, K n = U := by
    apply Subset.antisymm (iUnion_subset hKU)
    intro x hx
    exact mem_iUnion.2 (hcover x hx)
  rw [← hUnion, ae_eq_restrict_iUnion_iff]
  intro n
  exact ae_eq_of_L2_limits (μ.restrict (K n)) (fun k ↦ hf k (K n) (hK n) (hKU n))
    (h₀ (K n) (hK n) (hKU n)) (h₁ (K n) (hK n) (hKU n))
    (hl₀ (K n) (hK n) (hKU n)) (hl₁ (K n) (hK n) (hKU n))

/-- Compatible limits on an exhaustion give an actual compact-locally L² limit
of the original functions. Finiteness is established before comparing real norms. -/
theorem exists_locallyL2_limit_of_exhaustion
    (U : Set E) (K : ℕ → Set E)
    (hK : ∀ n, MeasurableSet (K n)) (hKU : ∀ n, K n ⊆ U)
    (hcover : ∀ x ∈ U, ∃ n, x ∈ K n)
    (hcofinal : ∀ S : Set E, IsCompact S → S ⊆ U → ∃ n, S ⊆ K n)
    (f : ℕ → E → ℝ)
    (q : ∀ n, ℕ → Lp ℝ 2 (μ.restrict (K n)))
    (v : ∀ n, Lp ℝ 2 (μ.restrict (K n)))
    (hq : ∀ n k, (q n k : E → ℝ) =ᵐ[μ.restrict (K n)] f k)
    (hlim : ∀ n, Tendsto (q n) atTop (𝓝 (v n)))
    (hcompat : ∀ m n, (v m : E → ℝ) =ᵐ[μ.restrict (K m ∩ K n)] v n) :
    ∃ f₀ : E → ℝ,
      (∀ S : Set E, IsCompact S → S ⊆ U → MemLp f₀ 2 (μ.restrict S)) ∧
      WeakDerivativeLimits.TendstoLocallyL2 μ U f f₀ := by
  let f₀ := exhaustionGlue U K hcover (fun n ↦ (v n : E → ℝ))
  have heq : ∀ n, f₀ =ᵐ[μ.restrict (K n)] v n :=
    exhaustionGlue_ae_eq μ U K hcover _ hK hKU hcompat
  have hmem : ∀ n, MemLp f₀ 2 (μ.restrict (K n)) :=
    fun n ↦ (Lp.memLp (v n)).ae_eq (heq n).symm
  have hfmem : ∀ n k, MemLp (f k) 2 (μ.restrict (K n)) :=
    fun n k ↦ (Lp.memLp (q n k)).ae_eq (hq n k)
  have hlocal : ∀ n, Tendsto
      (fun k ↦ (eLpNorm (fun x ↦ f k x - f₀ x) 2 (μ.restrict (K n))).toReal)
      atTop (𝓝 0) := by
    intro n
    have h := tendsto_iff_dist_tendsto_zero.mp (hlim n)
    simp only [Lp.dist_def] at h
    apply h.congr
    intro k
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [hq n k, heq n] with x hx hy
    exact congrArg₂ (fun a b : ℝ ↦ a - b) hx hy.symm
  refine ⟨f₀, ?_, ?_⟩
  · intro S hS hSU
    obtain ⟨n, hSK⟩ := hcofinal S hS hSU
    exact (hmem n).mono_measure (Measure.restrict_mono hSK (le_refl μ))
  · intro S hS hSU
    obtain ⟨n, hSK⟩ := hcofinal S hS hSU
    apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ (hlocal n)
    intro k
    apply ENNReal.toReal_mono ((hfmem n k).sub (hmem n)).eLpNorm_ne_top
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hSK (le_refl μ))

end LocalLimits

section Manifold

open Bundle Manifold GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22
  CompactChartL2Transport ChartLimitConsistency WeakDerivativeLimits
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A global compatible graph Cauchy sequence has a scalar/first/second weak
limit on the entire test domain of a chart, with compact-local convergence of
the actual readings. The limit triple is constructed, not supplied as input. -/
theorem exists_weak_limit_on_testDomain_of_cauchy
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ) (i j : Fin 2)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ f₀ g₀ h₀ : E → ℝ,
      WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ f₀ g₀ h₀ (b i) (b j)
        (WeakW22Atlas.testDomain I A n) ∧
      TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ ClosableManifold.chartRep I (A.centres n)
          (InvariantWeakW22T.raw I μ b (u k).1).fn) f₀ ∧
      TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i) g₀ ∧
      TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j) h₀ := by
  let U := WeakW22Atlas.testDomain I A n
  obtain ⟨K, hK, hKU, hmono, _, hcover, hcofinal'⟩ :=
    exists_compact_exhaustion (WeakW22Atlas.isOpen_testDomain I A n)
  have hcofinal : ∀ S : Set E, IsCompact S → S ⊆ U → ∃ m, S ⊆ K m := by
    intro S hS hSU
    obtain ⟨m, hm⟩ := hcofinal' S hS hSU
    exact ⟨m, hm.trans interior_subset⟩
  let R := fun m ↦ chartReadingsToHaarL2 I μ b F rho δ hE hrho hpos A n i j (hK m) (hKU m)
  choose v hv using fun m ↦ exists_chartReadings_limit_of_cauchy I μ b F rho δ hE
    hrho hpos A n i j (hK m) (hKU m) hu
  have hrestrict : ∀ m l (hml : m ≤ l), restrictTriple μ (hmono hml) (v l) = v m := by
    intro m l hml
    exact restrictTriple_chartReadings_limit I μ b F rho δ hE hrho hpos A n i j
      (hK m) (hK l) (hmono hml) (hKU l) (hv m) (hv l)
  have hcompat : ∀ m l, ∀ᵐ x ∂μ.restrict (K m ∩ K l),
      (v m).1 x = (v l).1 x ∧ (v m).2.1 x = (v l).2.1 x ∧
        (v m).2.2 x = (v l).2.2 x := by
    intro m l
    rcases le_total m l with hml | hlm
    · have h := restrictTriple_coe_ae μ (hmono hml) (v l)
      rw [hrestrict m l hml] at h
      exact ae_restrict_of_ae_restrict_of_subset inter_subset_left h
    · have h := restrictTriple_coe_ae μ (hmono hlm) (v m)
      rw [hrestrict l m hlm] at h
      exact (ae_restrict_of_ae_restrict_of_subset inter_subset_right h).mono
        (fun _ hx ↦ ⟨hx.1.symm, hx.2.1.symm, hx.2.2.symm⟩)
  have hread := fun m k ↦ chartReadingsToHaarL2_coe_ae I μ b F rho δ hE hrho hpos
    A n i j (hK m) (hKU m) (u k)
  obtain ⟨f₀, hfmem, hf⟩ := exists_locallyL2_limit_of_exhaustion μ U K
    (fun m ↦ (hK m).measurableSet) hKU hcover hcofinal
    (fun k ↦ ClosableManifold.chartRep I (A.centres n) (InvariantWeakW22T.raw I μ b (u k).1).fn)
    (fun m k ↦ (R m (u k)).1) (fun m ↦ (v m).1)
    (fun m k ↦ (hread m k).mono (fun _ hx ↦ hx.1))
    (fun m ↦ (continuous_fst.tendsto (v m)).comp (hv m))
    (fun m l ↦ (hcompat m l).mono (fun _ hx ↦ hx.1))
  obtain ⟨g₀, hgmem, hg⟩ := exists_locallyL2_limit_of_exhaustion μ U K
    (fun m ↦ (hK m).measurableSet) hKU hcover hcofinal
    (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i)
    (fun m k ↦ (R m (u k)).2.1) (fun m ↦ (v m).2.1)
    (fun m k ↦ (hread m k).mono (fun _ hx ↦ hx.2.1))
    (fun m ↦ ((continuous_fst.comp continuous_snd).tendsto (v m)).comp (hv m))
    (fun m l ↦ (hcompat m l).mono (fun _ hx ↦ hx.2.1))
  obtain ⟨h₀, hhmem, hh⟩ := exists_locallyL2_limit_of_exhaustion μ U K
    (fun m ↦ (hK m).measurableSet) hKU hcover hcofinal
    (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j)
    (fun m k ↦ (R m (u k)).2.2) (fun m ↦ (v m).2.2)
    (fun m k ↦ (hread m k).mono (fun _ hx ↦ hx.2.2))
    (fun m ↦ ((continuous_snd.comp continuous_snd).tendsto (v m)).comp (hv m))
    (fun m l ↦ (hcompat m l).mono (fun _ hx ↦ hx.2.2))
  refine ⟨f₀, g₀, h₀, ?_, hf, hg, hh⟩
  exact weakSecond_of_tendstoLocallyL2 μ
    (fun k ↦ (InvariantWeakW22T.data I μ b (u k).1).weak_reading n i j)
    (fun S hS hSU ↦ ⟨hfmem S hS hSU, hgmem S hS hSU, hhmem S hS hSU⟩) hf hg hh

/-- All basis directions on a chart use one common scalar limit and one first
derivative family. The ordered second identities are proved again from the
original sequence with these common choices. -/
theorem exists_weak_family_on_testDomain_of_cauchy
    (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) (n : ℕ)
    {u : ℕ → CompatibleWeakW22 I b F A μ rho δ hE} (hu : CauchySeq u) :
    ∃ (f₀ : E → ℝ) (g₀ : Fin 2 → E → ℝ) (h₀ : Fin 2 → Fin 2 → E → ℝ),
      (∀ i j, WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 μ f₀ (g₀ i) (h₀ i j)
        (b i) (b j) (WeakW22Atlas.testDomain I A n)) ∧
      TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ ClosableManifold.chartRep I (A.centres n)
          (InvariantWeakW22T.raw I μ b (u k).1).fn) f₀ ∧
      (∀ i, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i) (g₀ i)) ∧
      (∀ i j, TendstoLocallyL2 μ (WeakW22Atlas.testDomain I A n)
        (fun k ↦ rawSecondChartReading I (InvariantWeakW22T.raw I μ b (u k).1) n i j) (h₀ i j)) := by
  choose f g h hw hf hg hh using fun i j ↦
    exists_weak_limit_on_testDomain_of_cauchy I μ b F rho δ hE hrho hpos A n i j hu
  refine ⟨f 0 0, (fun i ↦ g i 0), h, ?_, hf 0 0, (fun i ↦ hg i 0), hh⟩
  intro i j
  exact weakSecond_of_tendstoLocallyL2 μ
    (fun k ↦ (InvariantWeakW22T.data I μ b (u k).1).weak_reading n i j)
    (fun S hS hSU ↦ ⟨((hw 0 0).2 S hS hSU).1, ((hw i 0).2 S hS hSU).2.1,
      ((hw i j).2 S hS hSU).2.2⟩) (hf 0 0) (hg i 0) (hh i j)

end Manifold

/-- info: 'SteklovLean.LocalL2Exhaustion.exists_compact_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compact_exhaustion

/-- info: 'SteklovLean.LocalL2Exhaustion.exhaustionGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exhaustionGlue

/-- info: 'SteklovLean.LocalL2Exhaustion.exhaustionGlue_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exhaustionGlue_ae_eq

/-- info: 'SteklovLean.LocalL2Exhaustion.ae_eq_of_L2_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_of_L2_limits

/-- info: 'SteklovLean.LocalL2Exhaustion.ae_eq_of_locallyL2_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_of_locallyL2_limits

/-- info: 'SteklovLean.LocalL2Exhaustion.exists_locallyL2_limit_of_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_locallyL2_limit_of_exhaustion

/-- info: 'SteklovLean.LocalL2Exhaustion.exists_weak_limit_on_testDomain_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_weak_limit_on_testDomain_of_cauchy

/-- info: 'SteklovLean.LocalL2Exhaustion.exists_weak_family_on_testDomain_of_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_weak_family_on_testDomain_of_cauchy

end SteklovLean.LocalL2Exhaustion
