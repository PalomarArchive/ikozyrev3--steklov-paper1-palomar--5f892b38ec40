module

public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# Odd second-order extension for a zero Dirichlet trace

The general boundary-chart construction uses a three-scale reflection because it must extend an
arbitrary `W²,²` jet.  In the zero-Dirichlet subspace relevant to the Peetre estimate, the useful
reflection is instead the odd one.  All diagonal second derivatives then have the same odd parity,
so taking the Euclidean Laplacian commutes exactly with extension.  This module records that
algebraic and `L²` part of the boundary argument; the weak seam closure is kept separate.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal BigOperators ContDiff

namespace SteklovLean.HalfSpaceDirichletOddExtension

open HalfSpaceW22Extension
open HalfSpaceW22SeamClosure

/-- Parity of an `order`-th jet of an odd scalar extension. -/
def oddCoefficient (order : ℕ) : ℝ := -(-1 : ℝ) ^ order

/-- Lower-half-plane branch of the odd jet extension. -/
def oddLowerJet (order : ℕ) (q : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  oddCoefficient order * q (normalRescale 1 x)

/-- Odd extension of a jet slot with the prescribed number of normal differentiations. -/
def oddJetExtension (order : ℕ) (q : CoordinatePlane → ℝ) (x : CoordinatePlane) : ℝ :=
  if 0 ≤ x 0 then q x else oddLowerJet order q x

def oddExtendValue (f : CoordinatePlane → ℝ) : CoordinatePlane → ℝ :=
  oddJetExtension 0 f

def oddExtendFirst (g : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) : CoordinatePlane → ℝ :=
  oddJetExtension (normalMultiplicity₁ i) (g i)

def oddExtendSecond (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i j : Fin 2) : CoordinatePlane → ℝ :=
  oddJetExtension (normalMultiplicity₂ i j) (h i j)

/-- Compact support is preserved by the lower branch of the odd jet
extension. -/
theorem oddLowerJet_hasCompactSupport (order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (oddLowerJet order q) := by
  have hcomp : HasCompactSupport (q ∘ normalRescale 1) := by
    convert hq.comp_homeomorph
      (normalRescaleContinuousLinearEquiv 1 one_ne_zero).toHomeomorph using 1
    funext x
    rfl
  exact hcomp.mul_left

/-- Every compactly supported upper jet slot has a compactly supported odd
full-plane representative. -/
theorem oddJetExtension_hasCompactSupport (order : ℕ)
    {q : CoordinatePlane → ℝ} (hq : HasCompactSupport q) :
    HasCompactSupport (oddJetExtension order q) := by
  have hl := oddLowerJet_hasCompactSupport order hq
  apply HasCompactSupport.intro (hq.union hl)
  intro x hx
  have hq0 : q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h))
  have hl0 : oddLowerJet order q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr h))
  simp [oddJetExtension, hq0, hl0]

theorem oddExtendValue_hasCompactSupport {f : CoordinatePlane → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (oddExtendValue f) :=
  oddJetExtension_hasCompactSupport 0 hf

theorem oddExtendFirst_hasCompactSupport
    {g : Fin 2 → CoordinatePlane → ℝ} (hg : ∀ i, HasCompactSupport (g i))
    (i : Fin 2) : HasCompactSupport (oddExtendFirst g i) :=
  oddJetExtension_hasCompactSupport (normalMultiplicity₁ i) (hg i)

@[simp] theorem oddCoefficient_zero : oddCoefficient 0 = -1 := by
  simp [oddCoefficient]

@[simp] theorem oddCoefficient_two : oddCoefficient 2 = -1 := by
  norm_num [oddCoefficient]

@[simp] theorem oddJetExtension_of_mem_upper (order : ℕ) (q : CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    oddJetExtension order q x = q x := by
  have hx' : 0 ≤ x 0 := hx
  simp [oddJetExtension, hx']

@[simp] theorem oddJetExtension_of_mem_lower (order : ℕ) (q : CoordinatePlane → ℝ)
    {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    oddJetExtension order q x = oddLowerJet order q x := by
  have hx' : ¬ 0 ≤ x 0 := not_le.mpr hx
  simp [oddJetExtension, hx']

theorem memLp_oddLowerJet (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (oddLowerJet order q) 2 (volume.restrict openLowerHalfPlane) := by
  exact (memLp_comp_normalRescale_restrict_openLower one_pos hq).const_mul _

theorem memLp_oddJetExtension (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    MemLp (oddJetExtension order q) 2 volume := by
  classical
  change MemLp (upperHalfPlane.piecewise q (oddLowerJet order q)) 2 volume
  apply MemLp.piecewise measurableSet_upperHalfPlane.nullMeasurableSet hq
  have hcompl : upperHalfPlaneᶜ = openLowerHalfPlane := by
    ext x
    simp [upperHalfPlane, openLowerHalfPlane]
  rw [hcompl]
  exact memLp_oddLowerJet order hq

/-- The odd extension has the simple uniform `L²` bound `2`; the factor is intentionally stated
in `ℝ≥0∞`, matching the graph-norm estimates used by the boundary chart library. -/
theorem eLpNorm_oddJetExtension_le (order : ℕ) {q : CoordinatePlane → ℝ}
    (hq : MemLp q 2 (volume.restrict upperHalfPlane)) :
    eLpNorm (oddJetExtension order q) 2 volume ≤
      2 * eLpNorm q 2 (volume.restrict upperHalfPlane) := by
  have hLower := memLp_oddLowerJet order hq
  have hUpperIndicator : MemLp (upperHalfPlane.indicator q) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).2 hq
  have hLowerIndicator : MemLp (openLowerHalfPlane.indicator (oddLowerJet order q)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_openLowerHalfPlane.nullMeasurableSet).2 hLower
  have hext : oddJetExtension order q =
      upperHalfPlane.indicator q + openLowerHalfPlane.indicator (oddLowerJet order q) := by
    funext x
    by_cases hx : 0 ≤ x 0
    · have hxU : x ∈ upperHalfPlane := hx
      have hxL : x ∉ openLowerHalfPlane := by simpa [openLowerHalfPlane] using hx
      simp [oddJetExtension, hx, hxU, hxL]
    · have hxU : x ∉ upperHalfPlane := hx
      have hxL : x ∈ openLowerHalfPlane := lt_of_not_ge hx
      simp [oddJetExtension, hx, hxU, hxL]
  rw [hext]
  calc
    eLpNorm (upperHalfPlane.indicator q +
        openLowerHalfPlane.indicator (oddLowerJet order q)) 2 volume ≤
        eLpNorm (upperHalfPlane.indicator q) 2 volume +
          eLpNorm (openLowerHalfPlane.indicator (oddLowerJet order q)) 2 volume :=
      eLpNorm_add_le
        (by norm_num)
    _ = eLpNorm q 2 (volume.restrict upperHalfPlane) +
        eLpNorm (oddLowerJet order q) 2 (volume.restrict openLowerHalfPlane) := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalfPlane.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_openLowerHalfPlane.nullMeasurableSet]
    _ ≤ eLpNorm q 2 (volume.restrict upperHalfPlane) +
        eLpNorm q 2 (volume.restrict upperHalfPlane) := by
      gcongr
      rw [show oddLowerJet order q =
        oddCoefficient order • (q ∘ normalRescale 1) by rfl, eLpNorm_const_smul]
      have hc : ‖oddCoefficient order‖ₑ = 1 := by
        simp [oddCoefficient]
      rw [hc, one_mul]
      simpa using eLpNorm_comp_normalRescale_restrict_openLower_le one_pos hq
    _ = 2 * eLpNorm q 2 (volume.restrict upperHalfPlane) := by ring

/-- A compact set containing both the upper support and its single normal
reflection used by the odd extension. -/
def oddReflectedSupport (S : Set CoordinatePlane) : Set CoordinatePlane :=
  S ∪ (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm '' S

theorem oddReflectedSupport_compact {S : Set CoordinatePlane} (hS : IsCompact S) :
    IsCompact (oddReflectedSupport S) :=
  hS.union (hS.image
    (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm.continuous)

private theorem normalRescale_one_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (normalRescale 1) volume volume := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional (normalRescale 1)).measurable, ?_⟩
  rw [map_normalRescale_volume (by norm_num)]
  exact Measure.smul_absolutelyContinuous

/-- Almost-everywhere support is preserved by the single reflection defining
the odd jet extension. -/
theorem oddJetExtension_zero_ae_outside (order : ℕ) {S : Set CoordinatePlane}
    {q : CoordinatePlane → ℝ}
    (hz : ∀ᵐ x ∂volume, x ∉ S → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ oddReflectedSupport S → oddJetExtension order q x = 0 := by
  have h1 := Measure.QuasiMeasurePreserving.ae normalRescale_one_quasiMeasurePreserving hz
  filter_upwards [hz, h1] with x hx hx1 hnot
  have hnot0 : x ∉ S := fun hs ↦ hnot (Or.inl hs)
  have hnot1 : normalRescale 1 x ∉ S := by
    intro hs
    apply hnot
    apply Or.inr
    refine ⟨normalRescale 1 x, hs, ?_⟩
    exact (normalRescaleContinuousLinearEquiv 1 (by norm_num)).symm_apply_apply x
  have hz0 := hx hnot0
  have hz1 := hx1 hnot1
  by_cases hxu : 0 ≤ x 0
  · simp [oddJetExtension, hxu, hz0]
  · simp [oddJetExtension, oddLowerJet, hxu, hz1]

/-- The two pure second-coordinate slots have the same odd parity. -/
theorem oddExtendSecond_diagonal (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (i : Fin 2) (x : CoordinatePlane) :
    oddExtendSecond h i i x = oddJetExtension 0 (h i i) x := by
  fin_cases i <;>
    simp [oddExtendSecond, normalMultiplicity₂, normalMultiplicity₁, oddJetExtension,
      oddLowerJet, oddCoefficient]

/-- Exact commutation of the flat Laplacian with odd extension.  This identity is the reason to
use the odd extension on the zero-trace subspace: the reflected principal right-hand side is a
single extension of `h₀₀ + h₁₁`, with no uncontrolled second-derivative remainder. -/
theorem odd_laplacian_commutes (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (x : CoordinatePlane) :
    oddExtendSecond h 0 0 x + oddExtendSecond h 1 1 x =
      oddJetExtension 0 (fun y => h 0 0 y + h 1 1 y) x := by
  rw [oddExtendSecond_diagonal h 0 x, oddExtendSecond_diagonal h 1 x]
  by_cases hx : 0 ≤ x 0
  · simp [oddJetExtension, hx]
  · simp [oddJetExtension, oddLowerJet, hx]
    ring

/-! ## Weak seam closure under zero Dirichlet data -/

/-- Odd extension closes the first weak derivative across the seam when the value trace vanishes. -/
theorem UpperGreenW22Data.odd_global_weak_first
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh)
    (hvalue : data.valueTrace =ᵐ[volume] (0 : ℝ → ℝ)) (i : Fin 2) :
    WeakDeriv.HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (oddExtendValue f) (oddExtendFirst g i) (coordinateAxis i) := by
  intro φ hφ hφc
  have hdmem : MemLp (fun x => fderiv ℝ φ x (coordinateAxis i)) 2
      (volume : Measure CoordinatePlane) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hbvalue : boundaryPairing data.valueTrace φ = 0 := by
    rw [boundaryPairing]
    apply integral_eq_zero_of_ae
    filter_upwards [hvalue] with t ht
    simp [ht]
  have hintLHS : Integrable
      (fun x => oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)) volume :=
    (memLp_oddJetExtension 0 data.value_memLp).integrable_mul hdmem
  have hintRHS : Integrable (fun x => oddExtendFirst g i x * φ x) volume :=
    (memLp_oddJetExtension (normalMultiplicity₁ i) (data.first_memLp i)).integrable_mul hφmem
  have hUpperL :
      ∫ x, oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [show oddExtendValue f x = f x by
      exact oddJetExtension_of_mem_upper 0 f hx]
  have hLowerL :
      ∫ x, oddExtendValue f x * fderiv ℝ φ x (coordinateAxis i)
          ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient 0 *
          ∫ x, f (normalRescale 1 x) * fderiv ℝ φ x (coordinateAxis i)
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendValue f x = oddLowerJet 0 f x by
      exact oddJetExtension_of_mem_lower 0 f hx]
    simp only [oddLowerJet]
    ring
  have hUpperR :
      ∫ x, oddExtendFirst g i x * φ x ∂(volume.restrict upperHalfPlane) =
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    exact congrArg (fun t => t * φ x) (oddJetExtension_of_mem_upper _ _ hx)
  have hLowerR :
      ∫ x, oddExtendFirst g i x * φ x ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient (normalMultiplicity₁ i) *
          ∫ x, g i (normalRescale 1 x) * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendFirst g i x = oddLowerJet (normalMultiplicity₁ i) (g i) x by
      exact oddJetExtension_of_mem_lower _ _ hx]
    simp only [oddLowerJet]
    ring
  rw [integral_split_upper_lower hintLHS, integral_split_upper_lower hintRHS,
    hUpperL, data.firstGreen i φ hφ hφc, hLowerL,
    lower_value_deriv_green data one_pos i hφ hφc, hUpperR, hLowerR,
    integral_comp_mul_restrict_openLower one_pos (data.first_memLp i) hφ.continuous]
  fin_cases i <;>
    simp [oddCoefficient, normalMultiplicity₁, jacobianDirectionScale, hbvalue,
      pullbackTest, normalRescaleCLM] <;> ring

/-- Odd extension closes the second weak derivatives when the tangential first trace vanishes.
For zero Dirichlet smooth data this is the tangential derivative of the zero boundary value. -/
theorem UpperGreenW22Data.odd_global_weak_second
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh)
    (htangent : data.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ))
    (i j : Fin 2) :
    WeakDeriv.HasWeakLineDerivAt (volume : Measure CoordinatePlane)
      (oddExtendFirst g i) (oddExtendSecond hh i j) (coordinateAxis j) := by
  intro φ hφ hφc
  have hdmem : MemLp (fun x => fderiv ℝ φ x (coordinateAxis j)) 2
      (volume : Measure CoordinatePlane) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis j)).continuous
      |>.memLp_of_hasCompactSupport
        (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis j))
  have hφmem : MemLp φ 2 (volume : Measure CoordinatePlane) :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hbtangent : boundaryPairing (data.firstTrace 1) φ = 0 := by
    rw [boundaryPairing]
    apply integral_eq_zero_of_ae
    filter_upwards [htangent] with t ht
    simp [ht]
  have hintLHS : Integrable
      (fun x => oddExtendFirst g i x * fderiv ℝ φ x (coordinateAxis j)) volume :=
    (memLp_oddJetExtension (normalMultiplicity₁ i) (data.first_memLp i)).integrable_mul hdmem
  have hintRHS : Integrable (fun x => oddExtendSecond hh i j x * φ x) volume :=
    (memLp_oddJetExtension (normalMultiplicity₂ i j)
      (data.second_memLp i j)).integrable_mul hφmem
  have hUpperL :
      ∫ x, oddExtendFirst g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) =
        ∫ x, g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    exact congrArg (fun t => t * fderiv ℝ φ x (coordinateAxis j))
      (oddJetExtension_of_mem_upper _ _ hx)
  have hLowerL :
      ∫ x, oddExtendFirst g i x * fderiv ℝ φ x (coordinateAxis j)
          ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient (normalMultiplicity₁ i) *
          ∫ x, g i (normalRescale 1 x) * fderiv ℝ φ x (coordinateAxis j)
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendFirst g i x = oddLowerJet (normalMultiplicity₁ i) (g i) x by
      exact oddJetExtension_of_mem_lower _ _ hx]
    simp only [oddLowerJet]
    ring
  have hUpperR :
      ∫ x, oddExtendSecond hh i j x * φ x ∂(volume.restrict upperHalfPlane) =
        ∫ x, hh i j x * φ x ∂(volume.restrict upperHalfPlane) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    exact congrArg (fun t => t * φ x) (oddJetExtension_of_mem_upper _ _ hx)
  have hLowerR :
      ∫ x, oddExtendSecond hh i j x * φ x ∂(volume.restrict openLowerHalfPlane) =
        oddCoefficient (normalMultiplicity₂ i j) *
          ∫ x, hh i j (normalRescale 1 x) * φ x
            ∂(volume.restrict openLowerHalfPlane) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [show oddExtendSecond hh i j x = oddLowerJet (normalMultiplicity₂ i j) (hh i j) x by
      exact oddJetExtension_of_mem_lower _ _ hx]
    simp only [oddLowerJet]
    ring
  rw [integral_split_upper_lower hintLHS, integral_split_upper_lower hintRHS,
    hUpperL, data.secondGreen i j φ hφ hφc, hLowerL,
    lower_first_deriv_green data one_pos i j hφ hφc, hUpperR, hLowerR,
    integral_comp_mul_restrict_openLower one_pos (data.second_memLp i j) hφ.continuous]
  fin_cases i <;> fin_cases j <;>
    simp [oddCoefficient, normalMultiplicity₁, normalMultiplicity₂, jacobianDirectionScale,
      hbtangent, pullbackTest, normalRescaleCLM] <;> ring

/-- The zero-Dirichlet odd reflection is a genuine whole-plane weak `W²,²` jet. -/
noncomputable def UpperGreenW22Data.toOddWholePlaneWeakW22
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh)
    (hvalue : data.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (htangent : data.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ)) : WholePlaneWeakW22 where
  value := oddExtendValue f
  first := oddExtendFirst g
  second := oddExtendSecond hh
  value_memLp := memLp_oddJetExtension 0 data.value_memLp
  first_memLp := fun i => memLp_oddJetExtension _ (data.first_memLp i)
  second_memLp := fun i j => memLp_oddJetExtension _ (data.second_memLp i j)
  weak_first := odd_global_weak_first data hvalue
  weak_second := odd_global_weak_second data htangent

/-- The odd weak extension changes no jet slot on the closed upper half-plane. -/
theorem UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh)
    (hvalue : data.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (htangent : data.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ))
    {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    let W := UpperGreenW22Data.toOddWholePlaneWeakW22 data hvalue htangent
    W.value x = f x ∧ (∀ i, W.first i x = g i x) ∧
      ∀ i j, W.second i j x = hh i j x := by
  dsimp only [UpperGreenW22Data.toOddWholePlaneWeakW22, oddExtendValue,
    oddExtendFirst, oddExtendSecond]
  exact ⟨oddJetExtension_of_mem_upper 0 f hx,
    fun i ↦ oddJetExtension_of_mem_upper _ (g i) hx,
    fun i j ↦ oddJetExtension_of_mem_upper _ (hh i j) hx⟩

/-- A whole-plane error against an odd jet controls the corresponding
one-sided error against the original upper-half-plane slot. -/
theorem eLpNorm_sub_le_oddJetExtension (order : ℕ)
    (q f : CoordinatePlane → ℝ) :
    eLpNorm (q - f) 2 (volume.restrict upperHalfPlane) ≤
      eLpNorm (q - oddJetExtension order f) 2 volume := by
  calc
    eLpNorm (q - f) 2 (volume.restrict upperHalfPlane) =
        eLpNorm (q - oddJetExtension order f) 2
          (volume.restrict upperHalfPlane) := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
      simp only [Pi.sub_apply, oddJetExtension_of_mem_upper _ _ hx]
    _ ≤ eLpNorm (q - oddJetExtension order f) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self

/-- All seven slots of an odd extension share the reflected compact support
whenever the original Green jet shares one support. -/
theorem UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {hh : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : UpperGreenW22Data f g hh)
    (hvalue : data.valueTrace =ᵐ[volume] (0 : ℝ → ℝ))
    (htangent : data.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ))
    {S : Set CoordinatePlane}
    (hz : ∀ᵐ x ∂volume, x ∉ S →
      f x = 0 ∧ (∀ i, g i x = 0) ∧ ∀ i j, hh i j x = 0) :
    ∀ᵐ x ∂volume, x ∉ oddReflectedSupport S →
      (UpperGreenW22Data.toOddWholePlaneWeakW22 data hvalue htangent).value x = 0 ∧
      (∀ i, (UpperGreenW22Data.toOddWholePlaneWeakW22 data hvalue htangent).first i x = 0) ∧
      ∀ i j, (UpperGreenW22Data.toOddWholePlaneWeakW22 data hvalue htangent).second i j x = 0 := by
  have hv := oddJetExtension_zero_ae_outside 0
    (hz.mono fun x hx hnot ↦ (hx hnot).1)
  have hg := ae_all_iff.mpr fun i ↦ oddJetExtension_zero_ae_outside
    (normalMultiplicity₁ i) (hz.mono fun x hx hnot ↦ (hx hnot).2.1 i)
  have hhzero := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    oddJetExtension_zero_ae_outside (normalMultiplicity₂ i j)
      (hz.mono fun x hx hnot ↦ (hx hnot).2.2 i j)
  filter_upwards [hv, hg, hhzero] with x hvx hgx hhx hnot
  exact ⟨hvx hnot, fun i ↦ hgx i hnot, fun i j ↦ hhx i j hnot⟩

end SteklovLean.HalfSpaceDirichletOddExtension

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.oddJetExtension_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.oddJetExtension_hasCompactSupport

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_on_upper

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.eLpNorm_sub_le_oddJetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.eLpNorm_sub_le_oddJetExtension

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.memLp_oddJetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.memLp_oddJetExtension

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.eLpNorm_oddJetExtension_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.eLpNorm_oddJetExtension_le

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.odd_laplacian_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.odd_laplacian_commutes

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.oddJetExtension_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.oddJetExtension_zero_ae_outside

/-- info: 'SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDirichletOddExtension.UpperGreenW22Data.toOddWholePlaneWeakW22_zero_ae_outside

end AxiomCheck
