module

public import SteklovLean.CompactSobolevC1Representative
public import SteklovLean.Elliptic
public import SteklovLean.WeakThirdOrderCutoff
public import SteklovLean.AffineRestrictedIntegration
public import SteklovLean.LinearWeakHarmonicTransport
public import SteklovLean.C1WeakHarmonicSmooth

@[expose] public section

/-!
# A compact weak third jet gives Sobolev order three

This is the representative bridge needed after the variable-coefficient
interior bootstrap.  The proof does not use harmonicity: the diagonal second
derivatives give the distributional Laplacian, while the third derivatives
show that this Laplacian is in `H¹`.
-/

noncomputable section

open MeasureTheory Set Filter TemperedDistribution
open scoped BigOperators ContDiff Laplacian LineDeriv

namespace SteklovLean.WeakJetSobolevH3

open CompactWeakSchwartz WeakDeriv

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memSobolev_zero {f : E → ℝ}
    (hf : MemLp f 2 (volume : Measure E)) :
    MemSobolev 0 2 (complexDistribution hf) :=
  memSobolev_zero_iff.mpr ⟨_, rfl⟩

/-- An `L²` scalar whose two orthonormal directional derivatives are also
`L²` belongs to `H¹`.  The weak derivatives are supplied as exact tempered
distribution identities, so no representative regularity is assumed. -/
theorem memSobolev_one_of_lineDerivatives
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, ∂_{b i} (complexDistribution hf) =
      complexDistribution (hg i)) :
    MemSobolev 1 2 (complexDistribution hf) := by
  have hfneg : MemSobolev (-1) 2 (complexDistribution hf) :=
    (memSobolev_zero hf).mono (by norm_num)
  have hΔneg : MemSobolev (-1) 2 (Δ (complexDistribution hf)) := by
    rw [TemperedDistribution.laplacian_eq_sum b, Fin.sum_univ_two, hd, hd]
    have h0 : MemSobolev (-1) 2
        (∂_{b 0} (complexDistribution (hg 0))) := by
      simpa only [show (0 : ℝ) - 1 = -1 by norm_num] using
        (memSobolev_zero (hg 0)).lineDerivOp (m := b 0)
    have h1 : MemSobolev (-1) 2
        (∂_{b 1} (complexDistribution (hg 1))) := by
      simpa only [show (0 : ℝ) - 1 = -1 by norm_num] using
        (memSobolev_zero (hg 1)).lineDerivOp (m := b 1)
    exact h0.add h1
  simpa only [show (2 : ℝ) + (-1) = 1 by norm_num] using
    Elliptic.memSobolev_of_laplacian hfneg hΔneg

/-- If the diagonal second derivatives of an `L²` scalar are `L²`, and each
of those diagonal readings has both `L²` first derivatives, then the scalar
belongs to `H³`. -/
theorem memSobolev_three_of_second_third
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {h : Fin 2 → E → ℝ}
    {j : Fin 2 → Fin 2 → E → ℝ}
    (hf : MemLp f 2 (volume : Measure E))
    (hh : ∀ i, MemLp (h i) 2 volume)
    (hj : ∀ i k, MemLp (j i k) 2 volume)
    (hΔ : Δ (complexDistribution hf) =
      ∑ i, complexDistribution (hh i))
    (hd : ∀ i k, ∂_{b k} (complexDistribution (hh i)) =
      complexDistribution (hj i k)) :
    MemSobolev 3 2 (complexDistribution hf) := by
  have hΔzero : MemSobolev 0 2 (Δ (complexDistribution hf)) := by
    rw [hΔ, Fin.sum_univ_two]
    exact (memSobolev_zero (hh 0)).add (memSobolev_zero (hh 1))
  have hf2 : MemSobolev 2 2 (complexDistribution hf) := by
    simpa using Elliptic.memSobolev_of_laplacian (memSobolev_zero hf) hΔzero
  have hh1 (i : Fin 2) : MemSobolev 1 2 (complexDistribution (hh i)) :=
    memSobolev_one_of_lineDerivatives b (hh i) (hj i) (hd i)
  have hΔone : MemSobolev 1 2 (Δ (complexDistribution hf)) := by
    rw [hΔ, Fin.sum_univ_two]
    exact (hh1 0).add (hh1 1)
  have hf1 : MemSobolev 1 2 (complexDistribution hf) :=
    hf2.mono (by norm_num)
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
    Elliptic.memSobolev_of_laplacian hf1 hΔone

/-- A genuine compactly supported weak jet through order three gives `H³`
for its scalar slot.  Only diagonal second derivatives enter the Laplacian,
but all ordered third readings may be supplied in the natural tensor form. -/
theorem memSobolev_three_of_compact_weak_jet
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {f : E → ℝ} {g : Fin 2 → E → ℝ}
    {h : Fin 2 → Fin 2 → E → ℝ}
    {j : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {K : Set E}
    (hf : MemLp f 2 (volume : Measure E))
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hj : ∀ i k q, MemLp (j i k q) 2 volume)
    (hK : IsCompact K)
    (hz : ∀ᵐ x, x ∉ K →
      f x = 0 ∧ (∀ i, g i x = 0) ∧
        (∀ i k, h i k x = 0) ∧ ∀ i k q, j i k q x = 0)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (b i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (b k))
    (hthird : ∀ i k q,
      HasWeakLineDerivAt volume (h i k) (j i k q) (b q)) :
    MemSobolev 3 2 (complexDistribution hf) := by
  have hfirstDist (i : Fin 2) :
      ∂_{b i} (complexDistribution hf) = complexDistribution (hg i) :=
    lineDeriv_complexDistribution hf (hg i) hK
      (hz.mono fun x hx hxK ↦ ⟨(hx hxK).1, (hx hxK).2.1 i⟩)
      (hfirst i)
  have hsecondDist (i k : Fin 2) :
      ∂_{b k} (complexDistribution (hg i)) =
        complexDistribution (hh i k) :=
    lineDeriv_complexDistribution (hg i) (hh i k) hK
      (hz.mono fun x hx hxK ↦
        ⟨(hx hxK).2.1 i, (hx hxK).2.2.1 i k⟩)
      (hsecond i k)
  have hthirdDist (i k q : Fin 2) :
      ∂_{b q} (complexDistribution (hh i k)) =
        complexDistribution (hj i k q) :=
    lineDeriv_complexDistribution (hh i k) (hj i k q) hK
      (hz.mono fun x hx hxK ↦
        ⟨(hx hxK).2.2.1 i k, (hx hxK).2.2.2 i k q⟩)
      (hthird i k q)
  apply memSobolev_three_of_second_third b hf (fun i ↦ hh i i)
    (fun i q ↦ hj i i q)
  · rw [TemperedDistribution.laplacian_eq_sum b]
    apply Finset.sum_congr rfl
    intro i _
    rw [hfirstDist i, hsecondDist i i]
  · exact fun i q ↦ hthirdDist i i q

/-- A local weak third jet produces a genuine `C¹` representative on every
smaller cutoff plateau.  This is the direct bridge from the intrinsic
variable-coefficient `H³` bootstrap to classical local regularity. -/
theorem exists_contDiff_one_ae_of_local_weak_jet
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {V : Set E} (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V)
    {f : E → ℝ} (g : Fin 2 → E → ℝ)
    (h : Fin 2 → Fin 2 → E → ℝ)
    (j : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (b i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (b k))
    (hthird : ∀ i k q,
      HasWeakLineDerivAtOnLocallyL2 volume (h i k) (j i k q) (b q) V) :
    ∃ r : E → ℝ, ContDiff ℝ 1 r ∧
      WeakThirdOrderCutoff.value ψ f =ᵐ[volume] r := by
  obtain ⟨hF, hG, hH, hJ⟩ :=
    WeakThirdOrderCutoff.exists_global_jet ψ hψ hψc hψV g h j b
      hf hg hh hfirst hsecond hthird
  let F := WeakThirdOrderCutoff.value ψ f
  let G := WeakThirdOrderCutoff.first ψ f g b
  let H := WeakThirdOrderCutoff.second ψ f g h b
  let J := WeakThirdOrderCutoff.third ψ f g h j b
  have hz : ∀ᵐ x, x ∉ tsupport ψ →
      F x = 0 ∧ (∀ i, G i x = 0) ∧
        (∀ i k, H i k x = 0) ∧ ∀ i k q, J i k q x = 0 :=
    Eventually.of_forall fun x hx ↦
      WeakThirdOrderCutoff.jet_eq_zero_of_notMem_tsupport g h j b hx
  have h3 : MemSobolev 3 2 (complexDistribution hF) :=
    memSobolev_three_of_compact_weak_jet b hF
      (fun i ↦ (hG i).1) (fun i k ↦ (hH i k).1)
      (fun i k q ↦ (hJ i k q).1) hψc hz
      (fun i ↦ (hG i).2) (fun i k ↦ (hH i k).2)
      (fun i k q ↦ (hJ i k q).2)
  exact CompactSobolevC1Representative.exists_contDiff_ae
    (by simpa using Module.finrank_eq_card_basis b.toBasis) hF h3

/-- A local weak harmonic scalar with a weak jet through order three has a
smooth representative on every open plateau of the cutoff.  Only the finite
`H³ → C¹` gain is used before weak-derivative uniqueness and harmonic
regularity upgrade the same representative to all orders. -/
theorem exists_contDiff_infty_ae_of_local_weak_harmonic_jet
    (b : OrthonormalBasis (Fin 2) ℝ E)
    {V O : Set E} (hO : IsOpen O)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V)
    (hψone : ∀ x ∈ O, ψ x = 1)
    {f : E → ℝ} (g : Fin 2 → E → ℝ)
    (h : Fin 2 → Fin 2 → E → ℝ)
    (j : Fin 2 → Fin 2 → Fin 2 → E → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (b i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (b k))
    (hthird : ∀ i k q,
      HasWeakLineDerivAtOnLocallyL2 volume (h i k) (j i k q) (b q) V)
    (hharm : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (b i)) = 0) :
    ∃ r : E → ℝ, ContDiffOn ℝ ∞ r O ∧ f =ᵐ[volume.restrict O] r := by
  obtain ⟨r, hr, her⟩ := exists_contDiff_one_ae_of_local_weak_jet
    b ψ hψ hψc hψV g h j hf hg hh hfirst hsecond hthird
  have hfr : f =ᵐ[volume.restrict O] r := by
    filter_upwards [her.filter_mono ae_restrict_le,
      ae_restrict_mem hO.measurableSet] with x hx hxO
    change ψ x * f x = r x at hx
    rwa [hψone x hxO, one_mul] at hx
  have Hlocal (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume f (g i) (b i) O := by
    refine ⟨(hfirst i).toOn, ?_⟩
    intro K _ _
    exact ⟨hf.restrict K, (hg i).restrict K⟩
  have hsmooth := C1WeakHarmonicSmooth.contDiffOn_of_ae_eq b hO
    hr.contDiffOn Hlocal hharm hfr
  exact ⟨r, hsmooth, hfr⟩

/-- Linear transport version of the local `C¹` bridge.  It is tailored to
coordinate models such as `ℝ × ℝ`, which carry Haar measure and a convenient
basis but no canonical inner product: the weak jet is first transported to
a genuine Euclidean plane with an orthonormal basis. -/
theorem exists_contDiff_one_ae_of_local_weak_jet_linear
    {S F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [MeasureSpace S] [BorelSpace S]
    [(volume : Measure S).IsAddHaarMeasure]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : S ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    (v : Fin 2 → S) (hv : ∀ i, L (v i) = b i)
    {V : Set S} (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ L '' V)
    {f : S → ℝ} (g : Fin 2 → S → ℝ)
    (h : Fin 2 → Fin 2 → S → ℝ)
    (j : Fin 2 → Fin 2 → Fin 2 → S → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (v i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (v k))
    (hthird : ∀ i k q,
      HasWeakLineDerivAtOnLocallyL2 volume (h i k) (j i k q) (v q) V) :
    ∃ r : F → ℝ, ContDiff ℝ 1 r ∧
      WeakThirdOrderCutoff.value ψ (f ∘ L.symm) =ᵐ[volume] r := by
  let tf : F → ℝ := f ∘ L.symm
  let tg : Fin 2 → F → ℝ := fun i ↦ g i ∘ L.symm
  let th : Fin 2 → Fin 2 → F → ℝ := fun i k ↦ h i k ∘ L.symm
  let tj : Fin 2 → Fin 2 → Fin 2 → F → ℝ :=
    fun i k q ↦ j i k q ∘ L.symm
  have transportMemLp {q : S → ℝ} (hq : MemLp q 2 volume) :
      MemLp (q ∘ L.symm) 2 (volume : Measure F) := by
    have hs : MemLp q 2 ((volume : Measure S).restrict Set.univ) := by
      simpa only [Measure.restrict_univ] using hq
    have ht := (AffineRestrictedIntegration.memLp
      (volume : Measure S) (volume : Measure F) L 0 Set.univ q 2).mp hs
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at ht
    rw [Set.image_univ, L.toHomeomorph.surjective.range_eq,
      Measure.restrict_univ] at ht
    exact ht
  have htf : MemLp tf 2 volume := transportMemLp hf
  have htg : ∀ i, MemLp (tg i) 2 volume := fun i ↦ transportMemLp (hg i)
  have hth : ∀ i k, MemLp (th i k) 2 volume :=
    fun i k ↦ transportMemLp (hh i k)
  have htfirst (i : Fin 2) :
      HasWeakLineDerivAt volume tf (tg i) (b i) := by
    have H := AffineHaarWeakTransport.weakLine_affine
      (volume : Measure S) (volume : Measure F) L 0
        ((hfirst i).toOn (U := Set.univ))
    rw [hv i] at H
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at H
    have himage : L.toHomeomorph '' (Set.univ : Set S) = Set.univ := by
      rw [Set.image_univ, L.toHomeomorph.surjective.range_eq]
    rw [himage] at H
    have hsymm : (L.toHomeomorph.symm : F → S) = L.symm := rfl
    rw [hsymm] at H
    intro φ hφ hφc
    simpa only [tf, tg] using H φ hφ hφc (subset_univ _)
  have htsecond (i k : Fin 2) :
      HasWeakLineDerivAt volume (tg i) (th i k) (b k) := by
    have H := AffineHaarWeakTransport.weakLine_affine
      (volume : Measure S) (volume : Measure F) L 0
        ((hsecond i k).toOn (U := Set.univ))
    rw [hv k] at H
    have hA : AffineHaarWeakTransport.affine L 0 = L.toHomeomorph := by
      ext x
      simp only [AffineHaarWeakTransport.affine_apply, add_zero,
        ContinuousLinearEquiv.coe_toHomeomorph]
    rw [hA] at H
    have himage : L.toHomeomorph '' (Set.univ : Set S) = Set.univ := by
      rw [Set.image_univ, L.toHomeomorph.surjective.range_eq]
    rw [himage] at H
    have hsymm : (L.toHomeomorph.symm : F → S) = L.symm := rfl
    rw [hsymm] at H
    intro φ hφ hφc
    simpa only [tg, th] using H φ hφ hφc (subset_univ _)
  have htthird (i k q : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume (th i k) (tj i k q) (b q)
        (L '' V) := by
    have H := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure S) (volume : Measure F) L (hthird i k q)
    rw [hv q] at H
    simpa only [th, tj] using H
  exact exists_contDiff_one_ae_of_local_weak_jet b ψ hψ hψc hψV
    tg th tj htf htg hth htfirst htsecond htthird

/-- Linear transport version of the finite-jet harmonic regularity endpoint.
It is enough to construct a weak jet through order three on the source
coordinate space: after transport, the resulting `C¹` representative is the
same representative upgraded to `C∞` by the genuine weak harmonic identity. -/
theorem exists_contDiff_infty_ae_of_local_weak_harmonic_jet_linear
    {S F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [MeasureSpace S] [BorelSpace S]
    [(volume : Measure S).IsAddHaarMeasure]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : S ≃L[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ F)
    (v : Fin 2 → S) (hv : ∀ i, L (v i) = b i)
    {V O : Set S} (hO : IsOpen O)
    (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ L '' V)
    (hψone : ∀ y ∈ L '' O, ψ y = 1)
    {f : S → ℝ} (g : Fin 2 → S → ℝ)
    (h : Fin 2 → Fin 2 → S → ℝ)
    (j : Fin 2 → Fin 2 → Fin 2 → S → ℝ)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hh : ∀ i k, MemLp (h i k) 2 volume)
    (hfirst : ∀ i, HasWeakLineDerivAt volume f (g i) (v i))
    (hsecond : ∀ i k,
      HasWeakLineDerivAt volume (g i) (h i k) (v k))
    (hthird : ∀ i k q,
      HasWeakLineDerivAtOnLocallyL2 volume (h i k) (j i k q) (v q) V)
    (hharm : ∀ φ : S → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ O →
      Integrable (fun x ↦ ∑ i, g i x * fderiv ℝ φ x (v i)) volume ∧
      (∫ x, ∑ i, g i x * fderiv ℝ φ x (v i)) = 0) :
    ∃ r : F → ℝ, ContDiffOn ℝ ∞ r (L '' O) ∧
      (f ∘ L.symm) =ᵐ[volume.restrict (L '' O)] r := by
  let tf : F → ℝ := f ∘ L.symm
  let tg : Fin 2 → F → ℝ := fun i ↦ g i ∘ L.symm
  obtain ⟨r, hr, her⟩ := exists_contDiff_one_ae_of_local_weak_jet_linear
    L b v hv ψ hψ hψc hψV g h j hf hg hh hfirst hsecond hthird
  have hLO : IsOpen (L '' O) := L.toHomeomorph.isOpenMap O hO
  have hfr : tf =ᵐ[volume.restrict (L '' O)] r := by
    filter_upwards [her.filter_mono ae_restrict_le,
      ae_restrict_mem hLO.measurableSet] with y hy hyO
    change ψ y * tf y = r y at hy
    rwa [hψone y hyO, one_mul] at hy
  have Hlocal (i : Fin 2) :
      HasWeakLineDerivAtOnLocallyL2 volume tf (tg i) (b i) (L '' O) := by
    have Hsource : HasWeakLineDerivAtOnLocallyL2 volume f (g i) (v i) O := by
      refine ⟨(hfirst i).toOn, ?_⟩
      intro K _ _
      exact ⟨(hf.restrict K), (hg i).restrict K⟩
    have H := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure S) (volume : Measure F) L Hsource
    simpa only [tf, tg, hv i] using H
  have Hharm := LinearWeakHarmonicTransport.gradient_identity
    (volume : Measure S) (volume : Measure F) L hharm
  have Hharm' : ∀ φ : F → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ → tsupport φ ⊆ L '' O →
      (∫ y, ∑ i, tg i y * fderiv ℝ φ y (b i)) = 0 := by
    intro φ hφ hφc hφO
    simpa only [tg, Function.comp_apply, hv] using (Hharm φ hφ hφc hφO).2
  have hsmooth := C1WeakHarmonicSmooth.contDiffOn_of_ae_eq b hLO
    hr.contDiffOn Hlocal Hharm' hfr
  exact ⟨r, hsmooth, hfr⟩

end SteklovLean.WeakJetSobolevH3

section AxiomCheck

/-- info: 'SteklovLean.WeakJetSobolevH3.memSobolev_one_of_lineDerivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.memSobolev_one_of_lineDerivatives

/-- info: 'SteklovLean.WeakJetSobolevH3.memSobolev_three_of_second_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.memSobolev_three_of_second_third

/-- info: 'SteklovLean.WeakJetSobolevH3.memSobolev_three_of_compact_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.memSobolev_three_of_compact_weak_jet

/-- info: 'SteklovLean.WeakJetSobolevH3.exists_contDiff_one_ae_of_local_weak_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.exists_contDiff_one_ae_of_local_weak_jet

/-- info: 'SteklovLean.WeakJetSobolevH3.exists_contDiff_infty_ae_of_local_weak_harmonic_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.exists_contDiff_infty_ae_of_local_weak_harmonic_jet

/-- info: 'SteklovLean.WeakJetSobolevH3.exists_contDiff_one_ae_of_local_weak_jet_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.exists_contDiff_one_ae_of_local_weak_jet_linear

/-- info: 'SteklovLean.WeakJetSobolevH3.exists_contDiff_infty_ae_of_local_weak_harmonic_jet_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakJetSobolevH3.exists_contDiff_infty_ae_of_local_weak_harmonic_jet_linear

end AxiomCheck
