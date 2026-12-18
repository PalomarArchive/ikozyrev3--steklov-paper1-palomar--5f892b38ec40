module

public import SteklovLean.AffineHaarWeakTransport
public import SteklovLean.RiemannianFullChartCoherentWeakJet
public import SteklovLean.RiemannianFullChartInteriorWeak
public import SteklovLean.FullChartAffineWeakJet
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

/-!
# Affine transport of the common geometric weak jet

All seven slots are transported by one actual affine map and its derived Haar
measure comparison. The global scalar projection is preserved, and weak tests
remain inside the transformed model. A centered half-space model is handled
without assuming volume preservation of its chosen linear coordinates.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianFullChartAffineWeakJet

open GenuineWeakW22 InvariantWeakW22
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport

section SevenSlots

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

def mapSeven (T : A →L[ℝ] B) :
    (A × (Fin 2 → A) × (Fin 2 → Fin 2 → A)) →L[ℝ]
      (B × (Fin 2 → B) × (Fin 2 → Fin 2 → B)) :=
  T.prodMap ((ContinuousLinearMap.piMap (fun _ : Fin 2 ↦ T)).prodMap
    (ContinuousLinearMap.piMap (fun _ : Fin 2 ↦ ContinuousLinearMap.piMap (fun _ : Fin 2 ↦ T))))

private theorem mapSeven_apply (T : A →L[ℝ] B) (v : A × (Fin 2 → A) × (Fin 2 → Fin 2 → A)) :
    mapSeven T v = (T v.1, (fun i ↦ T (v.2.1 i)), (fun i j ↦ T (v.2.2 i j))) := by
  simp only [mapSeven, ContinuousLinearMap.coe_prodMap', ContinuousLinearMap.coe_piMap']
  rfl

private theorem seven_energy_le (T : A →L[ℝ] B) (c : ℝ) (h : ∀ f, ‖T f‖ ≤ c * ‖f‖)
    (v : A × (Fin 2 → A) × (Fin 2 → Fin 2 → A)) :
    ‖T v.1‖ ^ 2 + (∑ i, ‖T (v.2.1 i)‖ ^ 2) + (∑ i, ∑ j, ‖T (v.2.2 i j)‖ ^ 2) ≤
      c ^ 2 * (‖v.1‖ ^ 2 + (∑ i, ‖v.2.1 i‖ ^ 2) + (∑ i, ∑ j, ‖v.2.2 i j‖ ^ 2)) := by
  have hs (f : A) : ‖T f‖ ^ 2 ≤ c ^ 2 * ‖f‖ ^ 2 := by
    calc
      _ ≤ (c * ‖f‖) ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg (T f)) (h f)
      _ = _ := by ring
  calc
    _ ≤ c ^ 2 * ‖v.1‖ ^ 2 + (∑ i, c ^ 2 * ‖v.2.1 i‖ ^ 2) +
        (∑ i, ∑ j, c ^ 2 * ‖v.2.2 i j‖ ^ 2) :=
      add_le_add (add_le_add (hs v.1) (Finset.sum_le_sum fun i _ ↦ hs (v.2.1 i)))
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hs (v.2.2 i j))
    _ = _ := by simp only [mul_add, Finset.mul_sum]

end SevenSlots

section GeometricJet

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] (ν : Measure D) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] D) (a : D)

abbrev Raw :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    I μ b rho δ hE (C.fullAtlas I)

abbrev X := UniformSpace.Completion (Raw I μ b C rho δ hE)

/-- One bounded affine reading of the same completed geometric scalar and
all its weak derivative slots, with the actual target Haar measure. -/
def transportedJet :
    X I μ b C rho δ hE →L[ℝ]
      (Lp ℝ 2 ν × (Fin 2 → Lp ℝ 2 ν) × (Fin 2 → Fin 2 → Lp ℝ 2 ν)) :=
  (mapSeven (transportL2 μ ν L a)).comp
    (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ)

private theorem transportedJet_apply
    (x : X I μ b C rho δ hE) :
    let v := RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x
    transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x =
      (transportL2 μ ν L a v.1, (fun i ↦ transportL2 μ ν L a (v.2.1 i)),
        (fun i j ↦ transportL2 μ ν L a (v.2.2 i j))) := by
  simp only [transportedJet, ContinuousLinearMap.comp_apply, mapSeven_apply]

/-- All four ordered weak identities hold on the exact affine image of
the model interior. No tests across the physical boundary are introduced. -/
theorem transportedJet_weak (hs : tsupport ψ ∩ interior (range I) ⊆ interior K)
    (x : X I μ b C rho δ hE)
    (i j : Fin 2) :
    let v := transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x
    HasWeakSecondLineDerivAtOnLocallyL2 ν v.1 (v.2.1 i) (v.2.2 i j)
      (L (b i)) (L (b j)) (affine L a '' interior (range I)) := by
  dsimp only
  rw [transportedJet_apply]
  exact transportL2_weakSecond μ ν L a _ _ _
    (RiemannianFullChartCoherentWeakJet.coherentJet_weak I μ b C rho δ hE hrho hpos n hK hKT ψ hψ hs x i j)

/-- With cutoff support strictly inside the chart buffer, affine transport
of the intrinsic jet satisfies both weak derivative identities on the whole
target vector space.  This is the global Euclidean weak jet needed by the
frozen Fourier elliptic estimate. -/
theorem transportedJet_weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : X I μ b C rho δ hE) (i j : Fin 2) :
    let v := transportedJet I μ b C rho δ hE hrho hpos
      n hK hKT ψ hψ ν L a x
    HasWeakSecondLineDerivAtOnLocallyL2 ν v.1 (v.2.1 i) (v.2.2 i j)
      (L (b i)) (L (b j)) univ := by
  dsimp only
  rw [transportedJet_apply]
  change HasWeakSecondLineDerivAtOnLocallyL2 ν
    (transportL2 μ ν L a
      (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).1)
    (transportL2 μ ν L a
      ((RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).2.1 i))
    (transportL2 μ ν L a
      ((RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).2.2 i j))
    (L (b i)) (L (b j)) univ
  have hp := RiemannianFullChartCoherentWeakJet.coherentJet_pair
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ i j x
  have hp0 :
      (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).1 =
      (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x).1 := by
    simpa only using congrArg
      (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.1) hp
  have hp1 :
      (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).2.1 i =
      (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x).2.1 := by
    simpa only using congrArg
      (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.1) hp
  have hp2 :
      (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE
        hrho hpos n hK hKT ψ hψ x).2.2 i j =
      (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ x).2.2 := by
    simpa only using congrArg
      (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.2) hp
  have H := transportL2_weakSecond μ ν L a _ _ _
    (RiemannianFullChartInteriorWeak.extended_weak_univ
      I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ hs x)
  rw [Set.image_univ_of_surjective (affine L a).surjective] at H
  rw [hp0, hp1, hp2]
  exact H

/-- Every transported intrinsic slot vanishes almost everywhere off the
affine image of the common compact chart buffer. -/
theorem transportedJet_zero_ae_outside
    (x : X I μ b C rho delta hE) :
    let v := transportedJet I μ b C rho delta hE hrho hpos
      n hK hKT ψ hψ ν L a x
    ∀ᵐ y ∂ν, y ∉ affine L a '' K →
      v.1 y = 0 ∧ (∀ i, v.2.1 i y = 0) ∧ ∀ i j, v.2.2 i j y = 0 := by
  let u := RiemannianFullChartCoherentWeakJet.coherentJet
    I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x
  let A := affine L a
  have hpair (i j : Fin 2) :=
    RiemannianFullChartCoherentWeakJet.coherentJet_pair
      I μ b C rho delta hE hrho hpos n hK hKT ψ hψ i j x
  have hext (i j : Fin 2) :
      let q := RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
        I μ b C rho delta hE hrho hpos n i j hK hKT ψ hψ x
      ∀ᵐ z ∂μ, z ∉ K → q.1 z = 0 ∧ q.2.1 z = 0 ∧ q.2.2 z = 0 := by
    let w := RiemannianFullChartWeakLocalization.completedLocalizedReadingsToHaarL2
      I μ b C rho delta hE hrho hpos n i j hK hKT ψ hψ x
    filter_upwards [RestrictedL2ZeroExtension.zeroExtension_coe_ae
        μ hK.measurableSet w.1 Filter.EventuallyEq.rfl,
      RestrictedL2ZeroExtension.zeroExtension_coe_ae
        μ hK.measurableSet w.2.1 Filter.EventuallyEq.rfl,
      RestrictedL2ZeroExtension.zeroExtension_coe_ae
        μ hK.measurableSet w.2.2 Filter.EventuallyEq.rfl] with z hz0 hz1 hz2 hzK
    exact ⟨hz0.trans (indicator_of_notMem hzK _),
      hz1.trans (indicator_of_notMem hzK _),
      hz2.trans (indicator_of_notMem hzK _)⟩
  have hz : ∀ᵐ z ∂μ, z ∉ K →
      u.1 z = 0 ∧ (∀ i, u.2.1 i z = 0) ∧ ∀ i j, u.2.2 i j z = 0 := by
    have h0 := hpair 0 0
    have hz0 := hext 0 0
    have hz1 := ae_all_iff.mpr fun i ↦ hext i i
    have hz2 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hext i j
    filter_upwards [hz0, hz1, hz2] with z hz0z hz1z hz2z hzK
    have hp0 :
        (RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x).1 =
        (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
          I μ b C rho delta hE hrho hpos n 0 0 hK hKT ψ hψ x).1 := by
      simpa only using congrArg
        (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.1) h0
    have hp1 (i : Fin 2) :
        (RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x).2.1 i =
        (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
          I μ b C rho delta hE hrho hpos n i i hK hKT ψ hψ x).2.1 := by
      simpa only using congrArg
        (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.1) (hpair i i)
    have hp2 (i j : Fin 2) :
        (RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x).2.2 i j =
        (RiemannianFullChartWeakDomainExtension.extendedReadingsToHaarL2
          I μ b C rho delta hE hrho hpos n i j hK hKT ψ hψ x).2.2 := by
      simpa only using congrArg
        (fun q : Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ ↦ q.2.2) (hpair i j)
    exact ⟨by rw [hp0]; exact (hz0z hzK).1,
      fun i ↦ by
        change (((RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x).2.1 i :
            Lp ℝ 2 μ) : E → ℝ) z = 0
        rw [hp1 i]
        exact (hz1z i hzK).2.1,
      fun i j ↦ by
        change (((RiemannianFullChartCoherentWeakJet.coherentJet
          I μ b C rho delta hE hrho hpos n hK hKT ψ hψ x).2.2 i j :
            Lp ℝ 2 μ) : E → ℝ) z = 0
        rw [hp2 i j]
        exact (hz2z i j hzK).2.2⟩
  have hread (q : Lp ℝ 2 μ) (hq : ∀ᵐ z ∂μ, z ∉ K → q z = 0) :
      (transportL2 μ ν L a q : D → ℝ) =ᵐ[ν]
        (K.indicator (q : E → ℝ)) ∘ A.symm := by
    apply transportL2_coe_ae
    filter_upwards [hq] with z hzq
    by_cases hzK : z ∈ K
    · simp [hzK]
    · simp [hzK, hzq hzK]
  have hv := hread u.1 (hz.mono fun z h hzK ↦ (h hzK).1)
  have hg := ae_all_iff.mpr fun i ↦
    hread (u.2.1 i) (hz.mono fun z h hzK ↦ (h hzK).2.1 i)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    hread (u.2.2 i j) (hz.mono fun z h hzK ↦ (h hzK).2.2 i j)
  dsimp only
  rw [transportedJet_apply]
  filter_upwards [hv, hg, hh] with y hyv hyg hyh hyK
  have hy' : A.symm y ∉ K := fun h ↦
    hyK ⟨A.symm y, h, A.apply_symm_apply y⟩
  exact ⟨hyv.trans (indicator_of_notMem hy' _),
    fun i ↦ (hyg i).trans (indicator_of_notMem hy' _),
    fun i j ↦ (hyh i j).trans (indicator_of_notMem hy' _)⟩

/-- The transported value is the original global scalar, localized in
its chart and composed with the actual inverse affine map. -/
theorem transportedJet_value_ae
    (x : X I μ b C rho δ hE) :
    ((transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x).1 : D → ℝ)
      =ᵐ[ν] (K.indicator (fun z ↦ ψ z *
        (show Lp ℝ 2 (MS.mu0 I μ b rho δ) from
          RiemannianCompatibleWeakToW12.valueToW02 I μ b C rho δ hE hrho hpos x)
            ((extChartAt I (C.centres n)).symm z))) ∘ (affine L a).symm := by
  rw [transportedJet_apply]
  exact transportL2_coe_ae μ ν L a _
    (RiemannianFullChartCoherentWeakJet.coherentJet_value_ae I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x)

/-- The transported first slot is affine Haar transport of the corresponding coherent first
slot. -/
theorem transportedJet_first
    (x : X I μ b C rho δ hE)
    (i : Fin 2) :
    (transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x).2.1 i =
      transportL2 μ ν L a
        ((RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE hrho hpos
          n hK hKT ψ hψ x).2.1 i) := by
  rw [transportedJet_apply]

/-- Every transported second slot is exactly the corresponding coherent weak Hessian slot
composed with the inverse affine coordinates.  The Haar comparison enters the norm estimate,
not this pointwise representative identity. -/
theorem transportedJet_second_coe_ae
    (x : X I μ b C rho δ hE)
    (i j : Fin 2) :
    (((transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x).2.2 i j :
        Lp ℝ 2 ν) : D → ℝ) =ᵐ[ν]
      (RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE hrho hpos
        n hK hKT ψ hψ x).2.2 i j ∘ (affine L a).symm := by
  rw [transportedJet_apply]
  exact transportL2_coe_ae μ ν L a _ Filter.EventuallyEq.rfl

/-- For an actual compatible representative, affine transport preserves the
complete localized Leibniz formula for all seven coherent slots. -/
theorem transportedJet_coe_ae_ofCompatible
    (u : Raw I μ b C rho δ hE) :
    let v := transportedJet I μ b C rho δ hE hrho hpos
      n hK hKT ψ hψ ν L a (u : X I μ b C rho δ hE)
    let f := fun z ↦ (InvariantWeakW22T.raw I μ b u.1).fn
      ((extChartAt I (C.centres n)).symm z)
    let g := gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let s := rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n
    let A := affine L a
    ∀ᵐ y ∂ν,
      v.1 y = (K.indicator (fun z ↦ ψ z * f z)) (A.symm y) ∧
      (∀ i, v.2.1 i y = (K.indicator
        (fun z ↦ ψ z * g i z + f z * fderiv ℝ ψ z (b i))) (A.symm y)) ∧
      ∀ i j, v.2.2 i j y = (K.indicator
        (fun z ↦ ψ z * s i j z + g i z * fderiv ℝ ψ z (b j) +
          g j z * fderiv ℝ ψ z (b i) +
          f z * fderiv ℝ (fun q ↦ fderiv ℝ ψ q (b i)) z (b j))) (A.symm y) := by
  let q := RiemannianFullChartCoherentWeakJet.coherentJet
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ
      (u : X I μ b C rho δ hE)
  have hq := RiemannianFullChartCoherentWeakJet.coherentJet_coe_ae
    I μ b C rho δ hE hrho hpos n hK hKT ψ hψ u
  have h0 : ((transportL2 μ ν L a q.1 : Lp ℝ 2 ν) : D → ℝ) =ᵐ[ν]
      (K.indicator (fun z ↦ ψ z *
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm z))) ∘ (affine L a).symm :=
    transportL2_coe_ae μ ν L a q.1 (hq.mono fun z hz ↦ hz.1)
  have h1 : ∀ᵐ y ∂ν, ∀ i,
      (transportL2 μ ν L a (q.2.1 i) : D → ℝ) y =
        (K.indicator (fun z ↦ ψ z *
          gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z +
          (InvariantWeakW22T.raw I μ b u.1).fn
            ((extChartAt I (C.centres n)).symm z) * fderiv ℝ ψ z (b i)))
          ((affine L a).symm y) := by
    rw [ae_all_iff]
    intro i
    exact transportL2_coe_ae μ ν L a (q.2.1 i)
      (hq.mono fun z hz ↦ hz.2.1 i)
  have h2 : ∀ᵐ y ∂ν, ∀ i j,
      (transportL2 μ ν L a (q.2.2 i j) : D → ℝ) y =
        (K.indicator (fun z ↦ ψ z *
          rawSecondChartReading I (InvariantWeakW22T.raw I μ b u.1) n i j z +
          gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n i z *
            fderiv ℝ ψ z (b j) +
          gradientCoeffChartReading I (InvariantWeakW22T.raw I μ b u.1) n j z *
            fderiv ℝ ψ z (b i) +
          (InvariantWeakW22T.raw I μ b u.1).fn
            ((extChartAt I (C.centres n)).symm z) *
              fderiv ℝ (fun q ↦ fderiv ℝ ψ q (b i)) z (b j)))
          ((affine L a).symm y) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact transportL2_coe_ae μ ν L a (q.2.2 i j)
      (hq.mono fun z hz ↦ hz.2.2 i j)
  dsimp only
  rw [transportedJet_apply]
  filter_upwards [h0, h1, h2] with y hy0 hy1 hy2
  exact ⟨hy0, hy1, hy2⟩

/-- The complete seven-slot energy is bounded in the original global
graph norm with the true Haar scaling and constructed chart constants. -/
theorem transportedJet_energy_le
    (x : X I μ b C rho δ hE) :
    let v := transportedJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ ν L a x
    let c := ((haarFactor μ ν L)⁻¹).toReal ^ (1 / (2 : ℝ))
    ‖v.1‖ ^ 2 + (∑ i, ‖v.2.1 i‖ ^ 2) + (∑ i, ∑ j, ‖v.2.2 i j‖ ^ 2) ≤
      c ^ 2 * (3 * ∑ i, ∑ j, ‖RiemannianFullChartWeakLocalization.localizedReadingsToHaarL2
        I μ b C rho δ hE hrho hpos n i j hK hKT ψ hψ‖ ^ 2) * ‖x‖ ^ 2 := by
  let u := RiemannianFullChartCoherentWeakJet.coherentJet I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x
  let c := ((haarFactor μ ν L)⁻¹).toReal ^ (1 / (2 : ℝ))
  have hfirst := seven_energy_le (transportL2 μ ν L a) c (norm_transportL2_apply_le μ ν L a) u
  have hsecond := mul_le_mul_of_nonneg_left
    (RiemannianFullChartCoherentWeakJet.coherentJet_energy_le I μ b C rho δ hE hrho hpos n hK hKT ψ hψ x)
    (sq_nonneg c)
  dsimp only
  rw [transportedJet_apply]
  exact (hfirst.trans hsecond).trans_eq (mul_assoc _ _ _).symm

end GeometricJet

section HalfSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)

/-- A basis aligned with the half-space axes in the chosen ambient
model. The associated linear change is allowed to change Haar volume. -/
abbrev halfSpaceBasis : Module.Basis (Fin 2) ℝ E :=
  FullChartAffineWeakJet.halfSpaceBasis e

theorem halfSpaceBasis_image (i : Fin 2) :
    e.symm (halfSpaceBasis e i) = EuclideanSpace.single i 1 := by
  exact FullChartAffineWeakJet.halfSpaceBasis_image e i

/-- The actual affine map sends the selected source point to the origin. -/
theorem centered_affine_at : affine e.symm (-e.symm z) z = 0 := by
  rw [affine_apply, add_neg_cancel]

/-- For a boundary point, centering preserves the open physical
half-plane. The source model may use any linearly equivalent vector space. -/
theorem centered_image_model_interior (hz : (e.symm z) 0 = 0) :
    affine e.symm (-e.symm z) '' interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) =
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} := by
  have heint : interior (e '' range (𝓡∂ 2)) = e '' interior (range (𝓡∂ 2)) :=
    (e.toHomeomorph.image_interior _).symm
  rw [(affine e.symm (-e.symm z)).image_eq_preimage_symm,
    ModelWithCorners.transContinuousLinearEquiv_range, heint,
    interior_range_modelWithCornersEuclideanHalfSpace]
  ext y
  rw [mem_preimage, e.image_eq_preimage_symm, mem_preimage]
  simp only [mem_ofPred_eq, affine_symm_apply, ContinuousLinearEquiv.symm_symm,
    e.symm_apply_apply, sub_neg_eq_add]
  change (0 < y 0 + (e.symm z) 0) ↔ 0 < y 0
  rw [hz, add_zero]

/-- A point on the actual model boundary has zero normal coordinate in
the standard half-space frame. -/
theorem coordinate_zero_of_model_boundary
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    (e.symm z) 0 = 0 := by
  have hefr : frontier (e '' range (𝓡∂ 2)) = e '' frontier (range (𝓡∂ 2)) :=
    (e.toHomeomorph.image_frontier _).symm
  rw [ModelWithCorners.transContinuousLinearEquiv_range, hefr,
    frontier_range_modelWithCornersEuclideanHalfSpace] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simpa only [e.symm_apply_apply] using hy.symm

/-- Coordinates in the existing flat trace library. Its first coordinate
is the same inward normal model coordinate; no permutation is needed. -/
def coordinateFrame : E ≃L[ℝ] HalfSpaceW22Extension.CoordinatePlane :=
  e.symm.trans HalfSpaceW22Extension.modelCoordinateEquiv

theorem coordinateFrame_basis (i : Fin 2) :
    coordinateFrame e (halfSpaceBasis e i) = HalfSpaceW22SeamClosure.coordinateAxis i := by
  change HalfSpaceW22Extension.modelCoordinateEquiv (e.symm (halfSpaceBasis e i)) = _
  rw [halfSpaceBasis_image]
  ext j
  simp [HalfSpaceW22Extension.modelCoordinateEquiv_apply,
    HalfSpaceW22SeamClosure.coordinateAxis_apply, eq_comm]

/-- Centering in the product-coordinate plane gives exactly the open
upper half-plane used by the existing smooth trace and Green estimates. -/
theorem coordinateFrame_image_model_interior (hz : (e.symm z) 0 = 0) :
    affine (coordinateFrame e) (-coordinateFrame e z) ''
      interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) =
        HalfSpaceW22Extension.openUpperHalfPlane := by
  have heq : affine (coordinateFrame e) (-coordinateFrame e z) =
      (affine e.symm (-e.symm z)).trans HalfSpaceW22Extension.modelCoordinateEquiv.toHomeomorph := by
    ext x
    simp only [affine_apply, coordinateFrame, ContinuousLinearEquiv.trans_apply,
      Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph, map_add, map_neg]
  rw [heq]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : affine e.symm (-e.symm z) x ∈
        affine e.symm (-e.symm z) '' interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) :=
      ⟨x, hx, rfl⟩
    rw [centered_image_model_interior e z hz] at hx'
    exact hx'
  · intro hy
    have hv : HalfSpaceW22Extension.modelCoordinateEquiv.symm y ∈
        affine e.symm (-e.symm z) '' interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) := by
      rw [centered_image_model_interior e z hz]
      exact hy
    obtain ⟨x, hx, hxv⟩ := hv
    refine ⟨x, hx, ?_⟩
    change HalfSpaceW22Extension.modelCoordinateEquiv (affine e.symm (-e.symm z) x) = y
    rw [hxv]
    exact HalfSpaceW22Extension.modelCoordinateEquiv.apply_symm_apply y

end HalfSpaceModel

section CenteredGeometricJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)

abbrev RawHS :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ hE
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev XHS := UniformSpace.Completion (RawHS e μ C rho δ hE)

/-- A bounded reading of the actual compatible geometric weak carrier
in centered Euclidean half-space coordinates. The basis is chosen along the
model axes, while the geometric metric and all global fields stay unchanged. -/
def centeredJet :
    XHS e μ C rho δ hE →L[ℝ]
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))) :=
  transportedJet ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C rho δ hE
    hrho hpos n hK hKT ψ hψ volume e.symm (-e.symm z)

/-- Every completed compatible element gives one genuine L² function,
with all standard first and second weak coordinate derivatives on the open
physical half-plane. Only the model-boundary condition is used to center it. -/
theorem centeredJet_weak
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (x : XHS e μ C rho δ hE)
    (i j : Fin 2) :
    let v := centeredJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    HasWeakSecondLineDerivAtOnLocallyL2 volume v.1 (v.2.1 i) (v.2.2 i j)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} := by
  have H := transportedJet_weak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
    C rho δ hE hrho hpos n hK hKT ψ hψ volume e.symm (-e.symm z) hs x i j
  simpa only [centeredJet, halfSpaceBasis_image,
    centered_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)] using H

/-- The same geometric carrier read directly in the `CoordinatePlane`
and Haar measure used by the existing half-space trace library. -/
def coordinateJet :
    XHS e μ C rho δ hE →L[ℝ]
      (Lp ℝ 2 (volume : Measure HalfSpaceW22Extension.CoordinatePlane) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure HalfSpaceW22Extension.CoordinatePlane)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure HalfSpaceW22Extension.CoordinatePlane))) :=
  transportedJet ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) C rho δ hE
    hrho hpos n hK hKT ψ hψ volume (coordinateFrame e) (-coordinateFrame e z)

/-- Convergence in the compatible weak carrier passes to all seven entries
of any fixed completed coordinate reading. -/
theorem coordinateJet_tendsto_of_tendsto
    (u : ℕ → RawHS e μ C rho δ hE)
    (u₀ : RawHS e μ C rho δ hE)
    (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k ↦ coordinateJet e μ C rho δ hE hrho hpos
      n hK hKT ψ hψ z
        (u k : XHS e μ C rho δ hE))
      atTop
      (𝓝 (coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z
        (u₀ : XHS e μ C rho δ hE))) := by
  have hcompletion : Tendsto (fun k ↦
      (u k : UniformSpace.Completion
        (RawHS e μ C rho δ hE)))
      atTop
      (𝓝 (u₀ : UniformSpace.Completion
        (RawHS e μ C rho δ hE))) :=
    (UniformSpace.Completion.continuous_coe
      (RawHS e μ C rho δ hE)).continuousAt.tendsto.comp hu
  exact (coordinateJet e μ C rho δ hE hrho hpos
    n hK hKT ψ hψ z).continuous.continuousAt.tendsto.comp hcompletion

/-- Genuine weak coordinate derivatives on the precise flat domain of
the existing trace estimates, for every element of the geometric completion. -/
theorem coordinateJet_weak
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (x : XHS e μ C rho δ hE)
    (i j : Fin 2) :
    let v := coordinateJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
    HasWeakSecondLineDerivAtOnLocallyL2 volume v.1 (v.2.1 i) (v.2.2 i j)
      (HalfSpaceW22SeamClosure.coordinateAxis i) (HalfSpaceW22SeamClosure.coordinateAxis j)
      HalfSpaceW22Extension.openUpperHalfPlane := by
  have H := transportedJet_weak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
    C rho δ hE hrho hpos n hK hKT ψ hψ volume (coordinateFrame e) (-coordinateFrame e z) hs x i j
  simpa only [coordinateJet, coordinateFrame_basis,
    coordinateFrame_image_model_interior e z (coordinate_zero_of_model_boundary e z hz)] using H

/-- At an actual boundary point of a full chart, the geometric cutoff
constructor supplies centered half-plane weak data for the entire compatible
completion. No weak approximation, local bound, or trace is an input. -/
theorem exists_centered_boundary_jet
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    ∃ (K : Set E) (ψ : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
      (hψ : ContDiff ℝ ∞ ψ),
      HasCompactSupport ψ ∧ ψ =ᶠ[𝓝 z] 1 ∧
      tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K ∧
      ∀ (x : XHS e μ C rho δ hE)
        (i j : Fin 2),
        let v := centeredJet e μ C rho δ hE hrho hpos n hK hKT ψ hψ z x
        HasWeakSecondLineDerivAtOnLocallyL2 volume v.1 (v.2.1 i) (v.2.2 i j)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} := by
  obtain ⟨K, ψ, hK, hKT, hψ, hcs, hone, _, hs⟩ :=
    FullChartBoundaryCutoff.exists_boundary_cutoff ((𝓡∂ 2).transContinuousLinearEquiv e)
      (C.centres n) hzT
  exact ⟨K, ψ, hK, hKT, hψ, hcs, hone, hs,
    fun x i j ↦ centeredJet_weak e μ C rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x i j⟩

end CenteredGeometricJet

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_weak

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_weak_univ

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_zero_ae_outside

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_value_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_value_ae

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_first

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_second_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_second_coe_ae

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_coe_ae_ofCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_coe_ae_ofCompatible

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.transportedJet_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportedJet_energy_le

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.halfSpaceBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceBasis

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.halfSpaceBasis_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSpaceBasis_image

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.centered_affine_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_affine_at

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.centered_image_model_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_image_model_interior

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinate_zero_of_model_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinate_zero_of_model_boundary

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFrame

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateFrame_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFrame_basis

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateFrame_image_model_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateFrame_image_model_interior

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.centeredJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centeredJet

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.centeredJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centeredJet_weak

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateJet_tendsto_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_tendsto_of_tendsto

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.coordinateJet_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coordinateJet_weak

/-- info: 'SteklovLean.RiemannianFullChartAffineWeakJet.exists_centered_boundary_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_centered_boundary_jet

end SteklovLean.RiemannianFullChartAffineWeakJet
