module

public import SteklovLean.PlaneDifferenceIntegration
public import SteklovLean.CompactAffineL2Convergence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace SteklovLean.PlaneDifferenceConvergence
open PlaneDifferenceIntegration

local instance : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant)

/-- The fixed-step difference is a continuous linear operator on the actual plane L2. -/
def operator (v : ℝ × ℝ) (h : ℝ) :
    Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
  h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
    (measurePreserving_add_right volume (h • v))).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ _)

/-- This operator represents the literal difference quotient, not a chosen alternative reading. -/
theorem reading (v : ℝ × ℝ) (h : ℝ) (u : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    (operator v h u : ℝ × ℝ → ℝ) =ᵐ[volume] quotient u v h := by
  have hs := Lp.coeFn_compMeasurePreserving u
    (measurePreserving_add_right volume (h • v))
  have hm := Lp.coeFn_smul h⁻¹
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
      (measurePreserving_add_right volume (h • v))) u - u)
  have hd := Lp.coeFn_sub
    ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
      (measurePreserving_add_right volume (h • v))) u) u
  filter_upwards [hs, hm, hd] with x hs hm hd
  change (h⁻¹ • ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
    (measurePreserving_add_right volume (h • v))) u - u) : Lp ℝ 2 volume) x = _
  rw [hm]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
    (measurePreserving_add_right volume (h • v))) u - u : Lp ℝ 2 volume) x) = _
  rw [hd]
  change h⁻¹ * (((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
    (measurePreserving_add_right volume (h • v))) u : Lp ℝ 2 volume) x - u x) = _
  change ((Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ × ℝ ↦ x + h • v)
    (measurePreserving_add_right volume (h • v))) u : Lp ℝ 2 volume) x = u (x + h • v) at hs
  rw [hs]
  simp only [quotient, div_eq_mul_inv, mul_comm]

/-- L2 approximation survives each fixed finite difference. No bound uniform in h is claimed. -/
theorem tendsto {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 volume).toReal)
      atTop (𝓝 0)) (v : ℝ × ℝ) (h : ℝ) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ quotient (f n) v h x - quotient g v h x)
      2 volume).toReal) atTop (𝓝 0) := by
  have hLp : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply ht.congr
    intro n
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change f n x - g x = ((hf n).toLp (f n) : ℝ × ℝ → ℝ) x - (hg.toLp g : ℝ × ℝ → ℝ) x
    rw [hx, hy]
  have he (u : ℝ × ℝ → ℝ) (hu : MemLp u 2 volume) :
      (operator v h (hu.toLp u) : ℝ × ℝ → ℝ) =ᵐ[volume] quotient u v h := by
    have hh := (measurePreserving_add_right volume (h • v)).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
    filter_upwards [reading v h (hu.toLp u), hu.coeFn_toLp, hh] with x hr hx hy
    rw [hr]
    simp only [quotient]
    dsimp only [Function.comp_apply] at hy
    rw [hx, hy]
  have hd := tendsto_iff_dist_tendsto_zero.mp
    (((operator v h).continuous.tendsto (hg.toLp g)).comp hLp)
  apply hd.congr
  intro n
  rw [Lp.dist_def]
  congr 1
  apply eLpNorm_congr_ae
  filter_upwards [he (f n) (hf n), he g hg] with x hx hy
  change (operator v h ((hf n).toLp (f n)) : ℝ × ℝ → ℝ) x -
    (operator v h (hg.toLp g) : ℝ × ℝ → ℝ) x = _
  rw [hx, hy]

/-- Compact-local approximation is sufficient: cutoff, zero extension and the
actual affine coordinate transport supply the global L2 input to finite differences. -/
theorem localized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃L[ℝ] (ℝ × ℝ)) (a : ℝ × ℝ)
    {K : Set E} (hK : IsCompact K) (ψ : E → ℝ) (hψ : Continuous ψ)
    {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)) (v : ℝ × ℝ) (h : ℝ) :
    let F := fun n ↦ (K.indicator (fun x ↦ ψ x * f n x)) ∘
      (AffineHaarWeakTransport.affine L a).symm
    let G := (K.indicator (fun x ↦ ψ x * g x)) ∘
      (AffineHaarWeakTransport.affine L a).symm
    MemLp (quotient G v h) 2 volume ∧
      (∀ n, MemLp (quotient (F n) v h) 2 volume) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ quotient (F n) v h x - quotient G v h x)
        2 volume).toReal) atTop (𝓝 0) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  obtain ⟨hG, hF, hT⟩ := CompactAffineL2Convergence.tendsto μ volume L a hK ψ hψ hf hg ht
  exact ⟨PlaneDifferenceIntegration.memLp hG v h,
    fun n ↦ PlaneDifferenceIntegration.memLp (hF n) v h, tendsto hF hG hT v h⟩

end SteklovLean.PlaneDifferenceConvergence

/-- info: 'SteklovLean.PlaneDifferenceConvergence.reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceConvergence.reading

/-- info: 'SteklovLean.PlaneDifferenceConvergence.tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceConvergence.tendsto

/-- info: 'SteklovLean.PlaneDifferenceConvergence.localized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceConvergence.localized
