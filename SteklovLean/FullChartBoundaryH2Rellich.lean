module

public import SteklovLean.FullChartBoundaryGreen
public import SteklovLean.FullChartBoundaryTraceSupport
public import SteklovLean.HalfSpaceW22LpExtensionOperator
public import SteklovLean.WeakJetLaplacianH2
public import SteklovLean.CompatibleQuadraticHilbert

@[expose] public section

/-!
# Fourier Rellich for a geometric boundary chart

The genuine Green carrier constructed from the geometric completed field is reflected across the
flat boundary.  The reflected value and first slots are compact `L²` readings by the existing
whole-plane Fourier `H² → H¹` theorem.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryH2Rellich

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open BoundaryInteriorAtlas WeakDeriv AffineHaarWeakTransport FullChartAffineWeakJet
open FullChartBoundaryDensity FullChartBoundaryGreen FullChartBoundaryTraceSupport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceW22LpExtensionOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace
    ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p) (n : ℕ)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) (C.centres n)).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : E)
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

abbrev QSpace := CompatibleQuadraticHilbert.Space
  ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) F rho δ hE
    (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e))

abbrev PlaneJet := PlaneL2 × (Fin 2 → PlaneL2) × (Fin 2 → Fin 2 → PlaneL2)

/-- The localized boundary jet on the exact quadratic Hilbert source. -/
def quadraticCoordinateJet : QSpace e μ C F rho δ hE →L[ℝ] PlaneJet :=
  (coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z).comp
    (CompatibleQuadraticHilbert.equiv ((𝓡∂ 2).transContinuousLinearEquiv e) μ
      (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e))).toContinuousLinearMap

/-- Whole-plane reflected value reading. -/
def value : QSpace e μ C F rho δ hE →L[ℝ] PlaneL2 :=
  (reflectedLp 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (quadraticCoordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z))

/-- Whole-plane reflected first-coordinate reading. -/
def first (i : Fin 2) : QSpace e μ C F rho δ hE →L[ℝ] PlaneL2 :=
  (reflectedLp (normalMultiplicity₁ i)).comp
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (quadraticCoordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z))))

/-- Whole-plane reflected ordered second-coordinate reading. -/
def second (i j : Fin 2) : QSpace e μ C F rho δ hE →L[ℝ] PlaneL2 :=
  (reflectedLp (normalMultiplicity₂ i j)).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlaneL2) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → PlaneL2) i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (quadraticCoordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)))))

/-- The identity coordinate change from the flat half-space library's finite product to the
standard Euclidean Hilbert plane used by Fourier Rellich. -/
def planeEquiv : CoordinatePlane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

theorem planeEquiv_coordinateAxis (i : Fin 2) :
    planeEquiv (coordinateAxis i) = (EuclideanSpace.basisFun (Fin 2) ℝ) i := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext j
  simp [planeEquiv, coordinateAxis, eq_comm]

/-- Reflected value transported to the standard Euclidean plane. -/
def standardValue : QSpace e μ C F rho δ hE →L[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (transportL2 volume volume planeEquiv 0).comp
    (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)

/-- Reflected first slot transported to the standard Euclidean plane. -/
def standardFirst (i : Fin 2) : QSpace e μ C F rho δ hE →L[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (transportL2 volume volume planeEquiv 0).comp
    (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i)

/-- Reflected ordered second slot transported to the standard Euclidean plane. -/
def standardSecond (i j : Fin 2) : QSpace e μ C F rho δ hE →L[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (transportL2 volume volume planeEquiv 0).comp
    (second e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j)

/-- The reflected operator slots are the genuine whole-plane weak derivatives supplied by the
seam-cancelling Green construction. -/
theorem weak_univ
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (x : QSpace e μ C F rho δ hE) (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume
      (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
      (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x)
      (second e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x)
      (coordinateAxis i) (coordinateAxis j) := by
  let xc := CompatibleQuadraticHilbert.equiv
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) x
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z xc
  let W := coordinateExtension e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z xc hs hz
  have hv0 : (J.1 : CoordinatePlane → ℝ) =ᵐ[volume]
      coordinateValue e μ C F rho δ hE n (K := K) ψ z xc :=
    coordinateValue_ae e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z xc
  have hv : W.value =ᵐ[volume]
      (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x : CoordinatePlane → ℝ) := by
    exact (reflectedJetExtension_congr_ae 0 hv0).symm.trans
      (reflectedLp_coe_ae 0 J.1).symm
  have hg : W.first i =ᵐ[volume]
      (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x : CoordinatePlane → ℝ) :=
    (reflectedLp_coe_ae (normalMultiplicity₁ i) (J.2.1 i)).symm
  have hh : W.second i j =ᵐ[volume]
      (second e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x : CoordinatePlane → ℝ) :=
    (reflectedLp_coe_ae (normalMultiplicity₂ i j) (J.2.2 i j)).symm
  exact WeakDeriv.HasWeakSecondLineDerivAt.congr
    (And.intro (W.weak_first i) (W.weak_second i j)) hv hg hh

/-- The transported slots have the standard coordinate weak derivatives. -/
theorem standard_weak_univ
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (x : QSpace e μ C F rho δ hE) (i j : Fin 2) :
    HasWeakSecondLineDerivAt volume
      (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
      (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x)
      (standardSecond e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) i)
      ((EuclideanSpace.basisFun (Fin 2) ℝ) j) := by
  have H := weak_univ e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x i j
  have Hloc := H.toOnLocallyL2 (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) (U := univ)
  have HT := transportL2_weakSecond volume volume planeEquiv 0 _ _ _ Hloc
  have HU : HasWeakSecondLineDerivAtOn volume
      (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
      (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x)
      (standardSecond e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x)
      (planeEquiv (coordinateAxis i)) (planeEquiv (coordinateAxis j)) univ := by
    simpa [standardValue, standardFirst, standardSecond] using HT.1
  rw [planeEquiv_coordinateAxis, planeEquiv_coordinateAxis] at HU
  exact ⟨fun φ hφ hφc ↦ HU.1 φ hφ hφc (subset_univ _),
    fun φ hφ hφc ↦ HU.2 φ hφ hφc (subset_univ _)⟩

/-- All reflected slots share one compact support obtained from the chart buffer. -/
theorem zero_ae_outside (x : QSpace e μ C F rho δ hE) :
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    ∀ᵐ y ∂volume, y ∉ reflectedSupport (T '' K) →
      value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x y = 0 ∧
      (∀ i, first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x y = 0) ∧
      ∀ i j, second e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x y = 0 := by
  let xc := CompatibleQuadraticHilbert.equiv
    ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) F rho δ hE
      (C.fullAtlas ((𝓡∂ 2).transContinuousLinearEquiv e)) x
  let J := coordinateJet e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z xc
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  have hJ := coordinateJet_zero_off_buffer e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z xc
  have hv := reflectedLp_zero_ae_outside 0 J.1
    (hJ.mono fun y hy hnot ↦ (hy hnot).1)
  have hg := ae_all_iff.mpr fun i ↦ reflectedLp_zero_ae_outside
    (normalMultiplicity₁ i) (J.2.1 i) (hJ.mono fun y hy hnot ↦ (hy hnot).2.1 i)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ reflectedLp_zero_ae_outside
    (normalMultiplicity₂ i j) (J.2.2 i j) (hJ.mono fun y hy hnot ↦ (hy hnot).2.2 i j)
  filter_upwards [hv, hg, hh] with y hyv hyg hyh hnot
  exact ⟨hyv hnot, fun i ↦ hyg i hnot, fun i j ↦ hyh i j hnot⟩

private theorem planeAffineSymm_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (affine planeEquiv 0).symm
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume : Measure CoordinatePlane) := by
  have heq : (affine planeEquiv 0).symm = affine planeEquiv.symm 0 := by
    ext x j
    rw [affine_symm_apply, affine_apply]
    simp
  rw [heq]
  refine ⟨(affine planeEquiv.symm 0).continuous.measurable, ?_⟩
  rw [map_affine volume volume planeEquiv.symm 0]
  exact Measure.smul_absolutelyContinuous

/-- The standard-plane slots share the transported reflected compact support. -/
theorem standard_zero_ae_outside (x : QSpace e μ C F rho δ hE) :
    let T := affine (coordinateFrame e) (-coordinateFrame e z)
    let A := affine planeEquiv 0
    ∀ᵐ y ∂volume, y ∉ A '' reflectedSupport (T '' K) →
      standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x y = 0 ∧
      (∀ i, standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x y = 0) ∧
      ∀ i j, standardSecond e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x y = 0 := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let A := affine planeEquiv 0
  have h0 := zero_ae_outside e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x
  have hp := QuasiMeasurePreserving.ae planeAffineSymm_quasiMeasurePreserving h0
  have hv := transportL2_coe_ae volume volume planeEquiv 0
    (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x) (.rfl)
  have hg := ae_all_iff.mpr fun i ↦ transportL2_coe_ae volume volume planeEquiv 0
    (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x) (.rfl)
  have hh := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    transportL2_coe_ae volume volume planeEquiv 0
      (second e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i j x) (.rfl)
  filter_upwards [hp, hv, hg, hh] with y hy hyv hyg hyh hnot
  have hnot' : A.symm y ∉ reflectedSupport (T '' K) := by
    intro hm
    exact hnot ⟨A.symm y, hm, A.apply_symm_apply y⟩
  have hzall := hy hnot'
  exact ⟨hyv.trans hzall.1, fun i ↦ (hyg i).trans (hzall.2.1 i),
    fun i j ↦ (hyh i j).trans (hzall.2.2 i j)⟩

/-- **Boundary-chart Rellich.** The reflected physical value and both first weak-coordinate slots
are compact `L²` readings on the exact quadratic Hilbert carrier. -/
theorem isCompactOperator_physical_value_and_first
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    IsCompactOperator (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z) ∧
      ∀ i, IsCompactOperator
        (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i) := by
  let T := affine (coordinateFrame e) (-coordinateFrame e z)
  let A := affine planeEquiv 0
  have hS : IsCompact (A '' reflectedSupport (T '' K)) :=
    (reflectedSupport_compact (hK.image T.continuous)).image A.continuous
  obtain ⟨R, hR, hbound⟩ := hS.isBounded.exists_pos_norm_le
  apply WeakJetLaplacianH2.isCompactOperator_physical_value_and_first
    (K := A '' reflectedSupport (T '' K)) (EuclideanSpace.basisFun (Fin 2) ℝ)
    hS hR.le hbound
    (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
    (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
    (standardSecond e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
    (standard_zero_ae_outside e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)
  intro x i
  exact standard_weak_univ e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z hs hz x i i

/-- Compactness transported back to the coordinate plane gives the reflected readings in the
same coordinates used by the physical chart estimates. -/
theorem isCompactOperator_coordinate_value_and_first
    (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e))) :
    IsCompactOperator (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z) ∧
      ∀ i, IsCompactOperator (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i) := by
  let S := transportL2 volume volume planeEquiv.symm (-planeEquiv.symm 0)
  have hc := isCompactOperator_physical_value_and_first e μ C F rho δ hE hrho hpos
    n hK hKT ψ hψ z hs hz
  constructor
  · have hcomp := hc.1.clm_comp S
    have heq : S.comp (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z) =
        value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z := by
      apply ContinuousLinearMap.ext
      intro x
      exact transportL2_inverse volume volume planeEquiv 0
        (value e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z x)
    have hcomp' : IsCompactOperator (S.comp
        (standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z)) := by
      change IsCompactOperator (⇑S ∘
        ⇑(standardValue e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z))
      exact hcomp
    rwa [heq] at hcomp'
  · intro i
    have hcomp := (hc.2 i).clm_comp S
    have heq : S.comp (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i) =
        first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i := by
      apply ContinuousLinearMap.ext
      intro x
      exact transportL2_inverse volume volume planeEquiv 0
        (first e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i x)
    have hcomp' : IsCompactOperator (S.comp
        (standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i)) := by
      change IsCompactOperator (⇑S ∘
        ⇑(standardFirst e μ C F rho δ hE hrho hpos n hK hKT ψ hψ z i))
      exact hcomp
    rwa [heq] at hcomp'

end SteklovLean.FullChartBoundaryH2Rellich

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryH2Rellich.isCompactOperator_physical_value_and_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryH2Rellich.isCompactOperator_physical_value_and_first

end AxiomCheck
