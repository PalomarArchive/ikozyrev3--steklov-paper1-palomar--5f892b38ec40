module

public import SteklovLean.FullChartAffineWeakJet
public import SteklovLean.FullChartAffineCoreJet
public import SteklovLean.WeakJetLaplacianH2
public import SteklovLean.CompatibleQuadraticHilbert
public import SteklovLean.ImmersionFluxFreezing
public import SteklovLean.MinimalConjugateMetric

@[expose] public section

/-!
# Fourier Rellich for an interior geometric chart

An arbitrary two-dimensional Haar chart is sent to the standard Euclidean plane.  The common
localized geometric weak jet then satisfies the global weak identities and common-support
hypothesis of the explicit Fourier `H² → H¹` compactness theorem.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartInteriorH2Rellich

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (C : CountableChartCover (M := M) I)
  (F : C2Immersion (M := M) I) (rho : M → ℝ) (δ : ℝ)
  (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  (n : ℕ) {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt I (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)

/-- The standard Euclidean plane used by the Fourier model. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The linear coordinates that send the chart basis to the standard orthonormal basis. -/
def orthonormalizingEquiv : E ≃L[ℝ] Plane :=
  (b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl _)).toContinuousLinearEquiv

/-- The geometric principal coefficient on the standard plane, extended by its frozen value
off the compact patch.  The extension is harmless for localized Hessians and makes the
coefficient globally measurable, as required by the L2 multiplier construction. -/
def standardFluxCoeff (z : E) (i j : Fin 2) : Plane → ℝ :=
  by
    classical
    exact (orthonormalizingEquiv b '' K).piecewise
      (fun y ↦ ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm ((orthonormalizingEquiv b).symm y)))
      (fun _ ↦ ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm z))

/-- The actual geometric flux matrix frozen at an interior chart point. -/
def frozenFluxMatrix (z : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
    ((extChartAt I (C.centres n)).symm z)

/-- The frozen geometric matrix is symmetric at every valid patch point. -/
theorem frozenFluxMatrix_symm
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K) :
    frozenFluxMatrix I b C F n z 1 0 = frozenFluxMatrix I b C F n z 0 1 := by
  have hzU := hKU hz
  have hp : (extChartAt I (C.centres n)).symm z ∈
      (chartAt H (C.centres n)).source := by
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres n)).map_target hzU.1
  exact ImmersionChartFluxCalculus.fluxCoeff_symm F b (C.centres n) _ hp 1 0

/-- The compactly extended standard-plane coefficient matrix remains symmetric everywhere. -/
theorem standardFluxCoeff_symm
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K)
    (y : Plane) :
    standardFluxCoeff I b C F n (K := K) z 1 0 y =
      standardFluxCoeff I b C F n (K := K) z 0 1 y := by
  classical
  by_cases hy : y ∈ orthonormalizingEquiv b '' K
  · rcases hy with ⟨w, hw, rfl⟩
    have hwU := hKU hw
    have hp : (extChartAt I (C.centres n)).symm w ∈
        (chartAt H (C.centres n)).source := by
      simpa only [extChartAt_source] using
        (extChartAt I (C.centres n)).map_target hwU.1
    simp only [standardFluxCoeff, Set.piecewise_eq_of_mem _ _ _
      (show orthonormalizingEquiv b w ∈ orthonormalizingEquiv b '' K from ⟨w, hw, rfl⟩),
      ContinuousLinearEquiv.symm_apply_apply]
    exact ImmersionChartFluxCalculus.fluxCoeff_symm F b (C.centres n) _ hp 1 0
  · simp only [standardFluxCoeff, Set.piecewise_eq_of_notMem _ _ _ hy]
    exact frozenFluxMatrix_symm I b C F n hKU z hz

/-- Symmetry makes the matrix contraction independent of the ordered-second-slot convention. -/
theorem sum_standardFluxCoeff_mul_transpose
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K)
    (y : Plane) (s : Fin 2 → Fin 2 → ℝ) :
    (∑ i, ∑ j, standardFluxCoeff I b C F n (K := K) z i j y * s j i) =
      ∑ i, ∑ j, standardFluxCoeff I b C F n (K := K) z i j y * s i j := by
  have hs := standardFluxCoeff_symm I b C F n hKU z hz y
  simp only [Fin.sum_univ_two]
  rw [hs]
  ring

/-- The frozen geometric matrix has determinant exactly one, retaining the normalization of
the area-weighted inverse induced metric. -/
theorem frozenFluxMatrix_det
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K) :
    (frozenFluxMatrix I b C F n z).det = 1 := by
  have hzU := hKU hz
  have hp : (extChartAt I (C.centres n)).symm z ∈
      (chartAt H (C.centres n)).source := by
    simpa only [extChartAt_source] using
      (extChartAt I (C.centres n)).map_target hzU.1
  exact MinimalConjugateMetric.det_fluxMatrix F b (C.centres n) _ hp

/-- The compactly extended standard-plane coefficient is globally strongly measurable. -/
theorem standardFluxCoeff_aestronglyMeasurable
    (hKc : IsCompact K) (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (i j : Fin 2) :
    AEStronglyMeasurable
      (standardFluxCoeff I b C F n (K := K) z i j) (volume : Measure Plane) := by
  let T := orthonormalizingEquiv b
  have hT : ContinuousOn (fun y : Plane ↦ T.symm y) (T '' K) :=
    T.symm.continuous.continuousOn
  have hmaps : MapsTo (fun y : Plane ↦ T.symm y) (T '' K) K := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  have hactual : ContinuousOn
      (fun y : Plane ↦ ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
        ((extChartAt I (C.centres n)).symm (T.symm y))) (T '' K) :=
    ((ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F b (C.centres n) i j).continuousOn.mono
      hKU).comp hT hmaps
  classical
  exact (hactual.measurable_piecewise continuousOn_const
    (hKc.image T.continuous).measurableSet).aestronglyMeasurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem orthonormalizingEquiv_basis (i : Fin 2) :
    orthonormalizingEquiv b (b i) = (EuclideanSpace.basisFun (Fin 2) ℝ) i := by
  change b.equiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Equiv.refl _) (b i) = _
  simp only [Module.Basis.equiv_apply, Equiv.refl_apply, OrthonormalBasis.coe_toBasis]

/-- The localized geometric seven-slot jet in standard Euclidean coordinates. -/
def standardJet :
    UniformSpace.Completion (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) →L[ℝ]
      (Lp ℝ 2 (volume : Measure Plane) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure Plane)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane))) :=
  FullChartAffineWeakJet.transportedJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
    volume (orthonormalizingEquiv b) 0

/-- The same jet on the exact quadratic Hilbert carrier used by the paper's restriction
operator. -/
def quadraticStandardJet :
    CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I) →L[ℝ]
      (Lp ℝ 2 (volume : Measure Plane) ×
        (Fin 2 → Lp ℝ 2 (volume : Measure Plane)) ×
        (Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane))) :=
  (standardJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ).comp
    (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I)).toContinuousLinearMap

def value := (ContinuousLinearMap.fst ℝ _ _).comp
  (quadraticStandardJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)

def first (i : Fin 2) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (quadraticStandardJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)))

def second (i j : Fin 2) :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 2 ↦ Lp ℝ 2 (volume : Measure Plane)) j).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 2 ↦ Fin 2 → Lp ℝ 2 (volume : Measure Plane)) i).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
            (quadraticStandardJet I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ))))

/-- For a genuine compatible input, each standard-plane second slot is the corresponding
coherent localized Hessian coefficient evaluated in the inverse linear coordinates. -/
theorem standard_second_coe_ae_ofRaw
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i j : Fin 2) :
    ((second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
        (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) :
          Lp ℝ 2 (volume : Measure Plane)) : Plane → ℝ) =ᵐ[volume]
      (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
        n hK hKT ψ hψ
          (u : UniformSpace.Completion
            (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 i j ∘
        (orthonormalizingEquiv b).symm := by
  have H := FullChartAffineWeakJet.transportedJet_second_coe_ae
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ volume
      (orthonormalizingEquiv b) 0
      (u : UniformSpace.Completion
        (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE)) i j
  have H' :
      ((second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) :
            Lp ℝ 2 (volume : Measure Plane)) : Plane → ℝ) =ᵐ[volume]
        (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ
            (u : UniformSpace.Completion
              (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 i j ∘
          (affine (orthonormalizingEquiv b) 0).symm := by
    simpa [second, quadraticStandardJet, standardJet,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      CompatibleQuadraticHilbert.equiv_ofRaw] using H
  filter_upwards [H'] with y hy
  simpa [Function.comp_apply, AffineHaarWeakTransport.affine_symm_apply] using hy

/-- Contracting all transported second slots with the pulled-back geometric coefficient gives
the original localized principal contraction in inverse linear coordinates.  Symmetry of the
flux matrix reconciles the two ordered-index conventions. -/
theorem standard_principal_coe_ae_ofRaw
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n)) (z : E) (hz : z ∈ K)
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) :
    ∀ᵐ y ∂(volume : Measure Plane),
      (∑ i, ∑ j,
        standardFluxCoeff I b C F n (K := K) z i j y *
          second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y) =
      K.indicator (fun w ↦ ∑ i, ∑ j,
        ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
            ((extChartAt I (C.centres n)).symm w) *
          (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
            n hK hKT ψ hψ
              (u : UniformSpace.Completion
                (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 j i w)
        ((orthonormalizingEquiv b).symm y) := by
  classical
  have hs : ∀ᵐ y ∂(volume : Measure Plane), ∀ i j : Fin 2,
      second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y =
        (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
          n hK hKT ψ hψ
            (u : UniformSpace.Completion
              (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 i j
          ((orthonormalizingEquiv b).symm y) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact standard_second_coe_ae_ofRaw I μ b C F rho δ hE hrho hpos
      n hK hKT ψ hψ u i j
  have hzero : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ affine (orthonormalizingEquiv b) 0 '' K →
        ∀ i j, second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y = 0 := by
    have H := FullChartAffineWeakJet.transportedJet_zero_ae_outside
      I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ volume
        (orthonormalizingEquiv b) 0
        (u : UniformSpace.Completion
          (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))
    filter_upwards [H] with y hy
    intro hyK i j
    have h := (hy hyK).2.2 i j
    simpa [second, quadraticStandardJet, standardJet,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      CompatibleQuadraticHilbert.equiv_ofRaw] using h
  filter_upwards [hs, hzero] with y hsy hzy
  let w := (orthonormalizingEquiv b).symm y
  by_cases hw : w ∈ K
  · have hyK : y ∈ orthonormalizingEquiv b '' K := by
      exact ⟨w, hw, (orthonormalizingEquiv b).apply_symm_apply y⟩
    rw [indicator_of_mem hw]
    calc
      (∑ i, ∑ j, standardFluxCoeff I b C F n (K := K) z i j y *
          second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j
            (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y) =
          ∑ i, ∑ j, standardFluxCoeff I b C F n (K := K) z i j y *
            (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
              n hK hKT ψ hψ
                (u : UniformSpace.Completion
                  (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 i j w := by
            simp_rw [hsy]
            rfl
      _ = ∑ i, ∑ j, standardFluxCoeff I b C F n (K := K) z i j y *
            (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
              n hK hKT ψ hψ
                (u : UniformSpace.Completion
                  (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 j i w :=
          (sum_standardFluxCoeff_mul_transpose I b C F n hKU z hz y
            (fun i j ↦ (FullChartCoherentWeakJet.coherentJet
              I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
                (u : UniformSpace.Completion
                  (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 i j w)).symm
      _ = ∑ i, ∑ j,
            ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
                ((extChartAt I (C.centres n)).symm w) *
              (FullChartCoherentWeakJet.coherentJet I μ b C F rho δ hE hrho hpos
                n hK hKT ψ hψ
                  (u : UniformSpace.Completion
                    (CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE))).2.2 j i w := by
          simp only [standardFluxCoeff, Set.piecewise_eq_of_mem _ _ _ hyK]
          simp [w]
  · have hyK : y ∉ orthonormalizingEquiv b '' K := by
      rintro ⟨q, hq, rfl⟩
      exact hw (by simpa [w])
    have hyA : y ∉ affine (orthonormalizingEquiv b) 0 '' K := by
      simpa [AffineHaarWeakTransport.affine_apply] using hyK
    have hzsecond := hzy hyA
    rw [indicator_of_notMem hw]
    simp_rw [hzsecond]
    simp

/-- The canonical first reading used by the compatible jet is definitionally the intrinsic
covector evaluated on the chart frame. -/
theorem canonical_first_eq_gradientFieldChartReading
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i : Fin 2) (z : E) :
    CompatibleInteriorCanonicalReadings.first I μ b F rho δ hE C (C.centres n) u i z =
      InvariantFieldChartLimits.gradientFieldChartReading I b (C.centres n)
        (InvariantWeakW22T.raw I μ b u.1).gradient i z := rfl

/-- On the germ-one part of the cutoff, the standard-plane compact readings are literally the
original scalar and canonical first chart coefficient of an actual compatible representative. -/
theorem value_first_ofRaw_on_one
    (u : CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE) (i : Fin 2) :
    ∀ᵐ y ∂(volume : Measure Plane),
      (affine (orthonormalizingEquiv b) 0).symm y ∈
        ClosableManifold.chartU I (C.centres n) →
      (affine (orthonormalizingEquiv b) 0).symm y ∈ K →
      ψ =ᶠ[𝓝 ((affine (orthonormalizingEquiv b) 0).symm y)] 1 →
      value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y =
        (InvariantWeakW22T.raw I μ b u.1).fn
          ((extChartAt I (C.centres n)).symm
            ((affine (orthonormalizingEquiv b) 0).symm y)) ∧
      first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i
          (CompatibleQuadraticHilbert.ofRaw I μ b F rho δ hE (C.fullAtlas I) u) y =
        CompatibleInteriorCanonicalReadings.first
          I μ b F rho δ hE C (C.centres n) u i
            ((affine (orthonormalizingEquiv b) 0).symm y) := by
  have H := FullChartAffineCoreJet.transportedJet_coe_on_one
    I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ volume
      (orthonormalizingEquiv b) 0 u i i
  filter_upwards [H] with y hy
  intro hyU hyK hone
  have h := hy hyU hyK hone
  simpa [value, first, quadraticStandardJet, standardJet,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    CompatibleQuadraticHilbert.equiv_ofRaw] using And.intro h.1 h.2.1

/-- The standard-coordinate geometric jet has global weak second derivatives. -/
theorem weak_univ (hs : tsupport ψ ⊆ interior K)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I))
    (i j : Fin 2) :
    HasWeakSecondLineDerivAtOnLocallyL2 volume
      (value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x)
      (first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i x)
      (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j) univ := by
  have H := FullChartAffineWeakJet.transportedJet_weak_univ I μ b C F rho δ hE hrho hpos
    n hK hKT ψ hψ volume (orthonormalizingEquiv b) 0 hs
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I) x) i j
  simpa [value, first, second, WeakJetLaplacianH2.valueOfJointJet,
    WeakJetLaplacianH2.firstOfJointJet, WeakJetLaplacianH2.secondOfJointJet,
    quadraticStandardJet, standardJet, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    orthonormalizingEquiv_basis] using H

/-- All standard-coordinate slots retain one compact support. -/
theorem zero_ae_outside
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    ∀ᵐ y ∂(volume : Measure Plane), y ∉ affine (orthonormalizingEquiv b) 0 '' K →
      value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x y = 0 ∧
      (∀ i, first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i x y = 0) ∧
      ∀ i j, second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x y = 0 := by
  have H := FullChartAffineWeakJet.transportedJet_zero_ae_outside I μ b C F rho δ hE
    hrho hpos n hK hKT ψ hψ volume (orthonormalizingEquiv b) 0
      (CompatibleQuadraticHilbert.equiv I μ b F rho δ hE (C.fullAtlas I) x)
  simpa [value, first, second, WeakJetLaplacianH2.valueOfJointJet,
    WeakJetLaplacianH2.firstOfJointJet, WeakJetLaplacianH2.secondOfJointJet,
    quadraticStandardJet, standardJet, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using H

/-- The actual geometric flux matrix, pulled to the same standard plane as the weak Hessian,
admits one support-aware freezing bound on a convex interior patch.  Thus no coefficient bound
is required away from the compact support of the localized jet. -/
theorem exists_standard_flux_oscillation_bound
    (hconv : Convex ℝ K) (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧ ∀ i j, ∀ᵐ y ∂(volume : Measure Plane),
      second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x y = 0 ∨
        ‖ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
              ((extChartAt I (C.centres n)).symm ((orthonormalizingEquiv b).symm y)) -
          ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
              ((extChartAt I (C.centres n)).symm z)‖ ≤ L * r := by
  have hzero : ∀ i j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ orthonormalizingEquiv b '' K →
        second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x y = 0 := by
    intro i j
    filter_upwards [zero_ae_outside I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ x]
      with y hy
    intro hyK
    exact (hy (by simpa [AffineHaarWeakTransport.affine_apply] using hyK)).2.2 i j
  exact ImmersionFluxFreezing.exists_supported_oscillation_bound_image
    F b (C.centres n) hK hconv hKU z hz r hKr (orthonormalizingEquiv b)
      volume (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ · · x) hzero

/-- The measurable compact extension of the geometric coefficient has the same small
oscillation bound everywhere on the standard plane: on the patch this is geometric
Lipschitz control, and off the patch it is definitionally the frozen constant. -/
theorem exists_standardFluxCoeff_bound
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧ ∀ i j y,
      ‖standardFluxCoeff I b C F n (K := K) z i j y -
        ImmersionFluxDerivatives.fluxCoeff F b (C.centres n) i j
          ((extChartAt I (C.centres n)).symm z)‖ ≤ L * r := by
  classical
  obtain ⟨L, hL, hLip⟩ := ImmersionFluxFreezing.exists_uniform_lipschitz_on_convex_compact
    F b (C.centres n) hKc hconv hKU
  have hr : 0 ≤ r := by
    have := hKr z hz
    simpa using this
  refine ⟨L, hL, mul_nonneg hL.le hr, ?_⟩
  intro i j y
  by_cases hy : y ∈ orthonormalizingEquiv b '' K
  · have hy' := hy
    rcases hy with ⟨w, hw, hyw⟩
    rw [standardFluxCoeff, Set.piecewise_eq_of_mem _ _ _ hy']
    subst y
    simpa using (hLip i j z hz w hw).trans
      (mul_le_mul_of_nonneg_left (hKr w hw) hL.le)
  · simp [standardFluxCoeff, hy, mul_nonneg hL.le hr]

/-- The actual standard-plane geometric principal part is an L2 function and differs from
its frozen matrix contraction by at most the coefficient oscillation times the full Hessian
sum.  This theorem joins the geometric chart, its transported weak Hessian, and the abstract
L2 freezing estimate in one compiled statement. -/
theorem exists_variablePrincipalPart_freezing
    (hKc : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I (C.centres n))
    (z : E) (hz : z ∈ K) (r : ℝ) (hKr : ∀ y ∈ K, ‖y - z‖ ≤ r)
    (x : CompatibleQuadraticHilbert.Space I μ b F rho δ hE (C.fullAtlas I)) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧
      ∃ principal : Lp ℝ 2 (volume : Measure Plane),
        ((principal : Plane → ℝ) =ᵐ[volume]
          fun y ↦ ∑ ij : Fin 2 × Fin 2,
            standardFluxCoeff I b C F n (K := K) z ij.1 ij.2 y *
              second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
                ij.1 ij.2 x y) ∧
        ‖principal - L2CoefficientFreezing.frozenRealReading
            (frozenFluxMatrix I b C F n z)
            (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ · · x)‖ ≤
          (L * r) * ∑ ij : Fin 2 × Fin 2,
            ‖second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ
              ij.1 ij.2 x‖ := by
  obtain ⟨L, hL, hε, hbound⟩ := exists_standardFluxCoeff_bound
    I b C F n hKc hconv hKU z hz r hKr
  let a : Fin 2 → Fin 2 → Plane → ℝ :=
    fun i j ↦ standardFluxCoeff I b C F n (K := K) z i j
  let A : Matrix (Fin 2) (Fin 2) ℝ := frozenFluxMatrix I b C F n z
  let s : Fin 2 → Fin 2 → Lp ℝ 2 (volume : Measure Plane) :=
    fun i j ↦ second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i j x
  have ha : ∀ i j, AEStronglyMeasurable (a i j) (volume : Measure Plane) := by
    intro i j
    exact standardFluxCoeff_aestronglyMeasurable I b C F n hKc hKU z i j
  have hb : ∀ i j, ∀ᵐ y ∂(volume : Measure Plane),
      s i j y = 0 ∨ ‖a i j y - A i j‖ ≤ L * r := by
    intro i j
    exact Filter.Eventually.of_forall fun y ↦ Or.inr (hbound i j y)
  let principal := L2CoefficientFreezing.variableReading a ha A (L * r) hε s hb
  refine ⟨L, hL, hε, principal, ?_, ?_⟩
  · exact L2CoefficientFreezing.variableReading_coe_ae a ha A (L * r) hε s hb
  · exact L2CoefficientFreezing.norm_variableReading_sub_frozenRealReading_le
      a ha A (L * r) hε s hb

/-- **Interior-chart Rellich.** The concrete Fourier `H¹` reading of the localized geometric
weak `W²,²` completion is compact. -/
theorem isCompactOperator_fourierH1 (hs : tsupport ψ ⊆ interior K) :
    IsCompactOperator
      ((GlobalH2FrequencyMeasure.inclusion Plane).restrictScalars ℝ |>.comp
        (WeakJetLaplacianH2.operator
          (value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
          (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ))) := by
  let A := affine (orthonormalizingEquiv b) 0
  have hAK : IsCompact (A '' K) := hK.image A.continuous
  obtain ⟨R, hR, hbound⟩ := hAK.isBounded.exists_pos_norm_le
  apply WeakJetLaplacianH2.isCompactOperator_inclusion_comp_operator
    (EuclideanSpace.basisFun (Fin 2) ℝ) hAK hR.le hbound
    (value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (zero_ae_outside I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
  intro x i
  have H := weak_univ I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hs x i i
  exact ⟨fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)⟩

/-- **Physical interior-chart Rellich.** The localized physical value and each of its two
standard-coordinate weak derivatives are compact `L²` readings on the exact quadratic Hilbert
carrier. -/
theorem isCompactOperator_physical_value_and_first (hs : tsupport ψ ⊆ interior K) :
    IsCompactOperator (value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ) ∧
      ∀ i, IsCompactOperator (first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ i) := by
  let A := affine (orthonormalizingEquiv b) 0
  have hAK : IsCompact (A '' K) := hK.image A.continuous
  obtain ⟨R, hR, hbound⟩ := hAK.isBounded.exists_pos_norm_le
  apply WeakJetLaplacianH2.isCompactOperator_physical_value_and_first
    (EuclideanSpace.basisFun (Fin 2) ℝ) hAK hR.le hbound
    (value I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (first I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (second I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
    (zero_ae_outside I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ)
  intro x i
  have H := weak_univ I μ b C F rho δ hE hrho hpos n hK hKT ψ hψ hs x i i
  exact ⟨fun φ hφ hφc ↦ H.1.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ H.1.2 φ hφ hφc (subset_univ _)⟩

end SteklovLean.FullChartInteriorH2Rellich

section AxiomCheck

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.isCompactOperator_physical_value_and_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.isCompactOperator_physical_value_and_first

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.value_first_ofRaw_on_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.value_first_ofRaw_on_one

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.canonical_first_eq_gradientFieldChartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.canonical_first_eq_gradientFieldChartReading

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.standardJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.standardJet

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix_symm

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.standardFluxCoeff_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.standardFluxCoeff_symm

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.sum_standardFluxCoeff_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.sum_standardFluxCoeff_mul_transpose

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.frozenFluxMatrix_det

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.standardFluxCoeff_aestronglyMeasurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.standardFluxCoeff_aestronglyMeasurable

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.quadraticStandardJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.quadraticStandardJet

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.standard_second_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.standard_second_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.standard_principal_coe_ae_ofRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.standard_principal_coe_ae_ofRaw

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.weak_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.weak_univ

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.zero_ae_outside

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.exists_standard_flux_oscillation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.exists_standard_flux_oscillation_bound

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.exists_standardFluxCoeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.exists_standardFluxCoeff_bound

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.exists_variablePrincipalPart_freezing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.exists_variablePrincipalPart_freezing

/-- info: 'SteklovLean.FullChartInteriorH2Rellich.isCompactOperator_fourierH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartInteriorH2Rellich.isCompactOperator_fourierH1

end AxiomCheck
