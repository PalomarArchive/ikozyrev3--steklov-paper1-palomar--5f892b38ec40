module

public import SteklovLean.WeakC1FluxRecovery

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace SteklovLean.WeakC1NormalInversion
open HalfSpaceW22Extension HalfSpaceW22SeamClosure WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Direction-parametric coefficient inversion for one flux component. -/
theorem recoverWithDirection {U : Set E} (hU : IsOpen U) (v : E)
    (a b f₀ f₁ G H : E → ℝ)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U)
    (hn : ∀ x ∈ U, a x ≠ 0)
    (hflux : HasWeakLineDerivAtOnLocallyL2 μ
      (fun x ↦ a x * f₀ x + b x * f₁ x) G v U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 μ f₁ H v U) :
    HasWeakLineDerivAtOnLocallyL2 μ f₀
      (fun x ↦ (a x)⁻¹ * (G x - (b x * H x + f₁ x * fderiv ℝ b x v)) +
        (a x * f₀ x) * fderiv ℝ (fun y ↦ (a y)⁻¹) x v) v U := by
  have hprod := WeakC1Multiplier.mul_contDiffOn hmixed hU hb
  have hsub := hflux.add (hprod.const_smul (-1))
  have hi : ContDiffOn ℝ 1 (fun x ↦ (a x)⁻¹) U := ha.inv hn
  have hresult := WeakC1Multiplier.mul_contDiffOn hsub hU hi
  have heF : ∀ x ∈ U,
      (a x)⁻¹ * ((a x * f₀ x + b x * f₁ x) + (-1) * (b x * f₁ x)) = f₀ x := by
    intro x hx
    field_simp [hn x hx]
    <;> ring
  have heG (x : E) :
      (a x)⁻¹ * (G x + (-1) * (b x * H x + f₁ x * fderiv ℝ b x v)) +
          ((a x * f₀ x + b x * f₁ x) + (-1) * (b x * f₁ x)) *
            fderiv ℝ (fun y ↦ (a y)⁻¹) x v =
        (a x)⁻¹ * (G x - (b x * H x + f₁ x * fderiv ℝ b x v)) +
          (a x * f₀ x) * fderiv ℝ (fun y ↦ (a y)⁻¹) x v := by ring
  refine ⟨hresult.1.congr_on heF (fun x _ ↦ heG x), ?_⟩
  intro K hK hKU
  obtain ⟨hF, hG⟩ := hresult.2 K hK hKU
  exact ⟨hF.ae_eq (ae_restrict_of_forall_mem hK.measurableSet
      (fun x hx ↦ heF x (hKU hx))), hG.ae_eq (Filter.Eventually.of_forall heG)⟩

/-- Direction-parametric pure normal inversion from a retained C¹ divergence
equation. -/
theorem fromDivergenceWithDirections {U : Set E} (hU : IsOpen U) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ) (J H : Fin 2 → E → ℝ)
    (R M : E → ℝ) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hn : ∀ x ∈ U, a 0 0 x ≠ 0)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 μ (J j) (H j) (w 1) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 μ (J 1) M (w 0) U)
    (hR : ∀ K : Set E, IsCompact K → K ⊆ U → MemLp R 2 (μ.restrict K))
    (he : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2,
        (∑ j : Fin 2, a i j x * J j x) * fderiv ℝ φ x (w i) ∂μ) =
          ∫ x, R x * φ x ∂μ) :
    let G := fun x ↦ -R x - ∑ j : Fin 2,
      (a 1 j x * H j x + J j x * fderiv ℝ (a 1 j) x (w 1))
    HasWeakLineDerivAtOnLocallyL2 μ (J 0)
      (fun x ↦ (a 0 0 x)⁻¹ *
          (G x - (a 0 1 x * M x + J 1 x * fderiv ℝ (a 0 1) x (w 0))) +
        (a 0 0 x * J 0 x) *
          fderiv ℝ (fun y ↦ (a 0 0 y)⁻¹) x (w 0)) (w 0) U := by
  intro G
  have hflux := WeakC1FluxRecovery.normalWithDirections hU w a J H R ha hJ hR he
  simp only [Fin.sum_univ_two] at hflux
  apply recoverWithDirection hU (w 0) (a 0 0) (a 0 1) (J 0) (J 1) G M
    (ha 0 0) (ha 0 1) hn
  · simpa only [G, Fin.sum_univ_two] using hflux
  · exact hmixed

/-- Recover the normal first-reading derivative by subtracting the mixed flux
term and multiplying by the actual C1 reciprocal coefficient. -/
theorem recover {U : Set CoordinatePlane} (hU : IsOpen U)
    (a b f₀ f₁ G H : CoordinatePlane → ℝ)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiffOn ℝ 1 b U)
    (hn : ∀ x ∈ U, a x ≠ 0)
    (hflux : HasWeakLineDerivAtOnLocallyL2 volume (fun x ↦ a x*f₀ x+b x*f₁ x) G
      (coordinateAxis 0) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 volume f₁ H (coordinateAxis 0) U) :
    HasWeakLineDerivAtOnLocallyL2 volume f₀
      (fun x ↦ (a x)⁻¹*(G x-(b x*H x+f₁ x*fderiv ℝ b x (coordinateAxis 0))) +
        (a x*f₀ x)*fderiv ℝ (fun y ↦ (a y)⁻¹) x (coordinateAxis 0)) (coordinateAxis 0) U := by
  have hprod := WeakC1Multiplier.mul_contDiffOn hmixed hU hb
  have hsub := hflux.add (hprod.const_smul (-1))
  have hi : ContDiffOn ℝ 1 (fun x ↦ (a x)⁻¹) U := ha.inv hn
  have hresult := WeakC1Multiplier.mul_contDiffOn hsub hU hi
  have heF : ∀ x ∈ U, (a x)⁻¹*((a x*f₀ x+b x*f₁ x)+(-1)*(b x*f₁ x)) = f₀ x := by
    intro x hx
    field_simp [hn x hx]
    <;> ring
  have heG (x : CoordinatePlane) :
      (a x)⁻¹*(G x+(-1)*(b x*H x+f₁ x*fderiv ℝ b x (coordinateAxis 0))) +
        ((a x*f₀ x+b x*f₁ x)+(-1)*(b x*f₁ x))*
          fderiv ℝ (fun y ↦ (a y)⁻¹) x (coordinateAxis 0) =
      (a x)⁻¹*(G x-(b x*H x+f₁ x*fderiv ℝ b x (coordinateAxis 0))) +
        (a x*f₀ x)*fderiv ℝ (fun y ↦ (a y)⁻¹) x (coordinateAxis 0) := by ring
  refine ⟨hresult.1.congr_on heF (fun x _ ↦ heG x), ?_⟩
  intro K hK hKU
  obtain ⟨hF, hG⟩ := hresult.2 K hK hKU
  exact ⟨hF.ae_eq (ae_restrict_of_forall_mem hK.measurableSet (fun x hx ↦ heF x (hKU hx))),
    hG.ae_eq (Filter.Eventually.of_forall heG)⟩

/-- Recover the pure normal gradient component directly from the C1 divergence
system, known tangent derivatives and the mixed normal derivative. -/
theorem from_divergence {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (J H : Fin 2 → CoordinatePlane → ℝ)
    (R M : CoordinatePlane → ℝ) (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) U)
    (hn : ∀ x ∈ U, a 0 0 x ≠ 0)
    (hJ : ∀ j, HasWeakLineDerivAtOnLocallyL2 volume (J j) (H j) (coordinateAxis 1) U)
    (hmixed : HasWeakLineDerivAtOnLocallyL2 volume (J 1) M (coordinateAxis 0) U)
    (hR : ∀ K : Set CoordinatePlane, IsCompact K → K ⊆ U → MemLp R 2 (volume.restrict K))
    (he : ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, ∑ i : Fin 2, (∑ j : Fin 2, a i j x*J j x)*fderiv ℝ φ x (coordinateAxis i)) =
        ∫ x, R x*φ x) :
    let G := fun x ↦ -R x-∑ j : Fin 2, (a 1 j x*H j x+J j x*fderiv ℝ (a 1 j) x (coordinateAxis 1))
    HasWeakLineDerivAtOnLocallyL2 volume (J 0)
      (fun x ↦ (a 0 0 x)⁻¹*(G x-(a 0 1 x*M x+J 1 x*fderiv ℝ (a 0 1) x (coordinateAxis 0))) +
        (a 0 0 x*J 0 x)*fderiv ℝ (fun y ↦ (a 0 0 y)⁻¹) x (coordinateAxis 0)) (coordinateAxis 0) U := by
  intro G
  have hflux := WeakC1FluxRecovery.normal hU a J H R ha hJ hR he
  simp only [Fin.sum_univ_two] at hflux
  apply recover hU (a 0 0) (a 0 1) (J 0) (J 1) G M (ha 0 0) (ha 0 1) hn
  · simpa only [G, Fin.sum_univ_two] using hflux
  · exact hmixed

end SteklovLean.WeakC1NormalInversion

/-- info: 'SteklovLean.WeakC1NormalInversion.recoverWithDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1NormalInversion.recoverWithDirection

/-- info: 'SteklovLean.WeakC1NormalInversion.fromDivergenceWithDirections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1NormalInversion.fromDivergenceWithDirections

/-- info: 'SteklovLean.WeakC1NormalInversion.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1NormalInversion.recover

/-- info: 'SteklovLean.WeakC1NormalInversion.from_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakC1NormalInversion.from_divergence
