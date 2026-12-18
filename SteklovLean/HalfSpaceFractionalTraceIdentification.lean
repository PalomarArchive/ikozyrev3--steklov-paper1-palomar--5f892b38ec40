module

public import SteklovLean.BoundaryLineFourierReading

@[expose] public section

/-!
# Identification of the fractional and line L² boundary limits

Both constructions use the same actual smooth approximations. Continuity of
line periodization and Fourier analysis, together with uniqueness of limits,
identifies the zero-order image of each fractional limit with its genuine
line L² trace. Injectivity of the Sobolev inclusion then gives independence
from the interior approximation and the almost-everywhere representatives.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped Topology ContDiff

namespace SteklovLean.HalfSpaceFractionalTraceIdentification

open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier
open HalfSpaceBoundaryLimits HalfSpaceFractionalTraceLimits BoundaryCircle
open BoundaryLinePeriodization BoundaryLineFourierReading SmoothBoundaryFourierJet

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
  {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (A : InteriorApprox f g h)

/-- The previously derived line L² value trace as an actual Lp class. -/
def valueL2 : LineL2 := (exists_valueTrace A).choose_spec.1.toLp (valueTrace A)

/-- The previously derived line L² normal-derivative trace as an Lp class. -/
def normalL2 : LineL2 := (exists_firstTrace A 0).choose_spec.1.toLp (firstTrace A 0)

theorem valueL2_coe_ae : (valueL2 A : ℝ → ℝ) =ᵐ[volume] valueTrace A :=
  (exists_valueTrace A).choose_spec.1.coeFn_toLp

theorem normalL2_coe_ae : (normalL2 A : ℝ → ℝ) =ᵐ[volume] firstTrace A 0 :=
  (exists_firstTrace A 0).choose_spec.1.coeFn_toLp

def valueLineSeq (k : ℕ) : LineL2 :=
  smoothBoundaryL2 (A.seq k) (A.seq_contDiff k).continuous (A.seq_hasCompactSupport k)

def normalLineSeq (k : ℕ) : LineL2 :=
  smoothBoundaryL2 (coordDeriv (A.seq k) 0) (coordDeriv_contDiff (A.seq_contDiff k) 0).continuous
    (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport k) (coordinateAxis 0))

private theorem tendsto_toLp {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ k, MemLp (u k) 2 volume) (hv : MemLp v 2 volume)
    (h : Tendsto (fun k ↦ (eLpNorm (fun t ↦ u k t - v t) 2 volume).toReal) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  exact h

/-- Actual line L² convergence, from the already proved boundary limits. -/
theorem valueLineSeq_tendsto : Tendsto (valueLineSeq A) atTop (𝓝 (valueL2 A)) := by
  exact tendsto_toLp
    (fun k ↦ HalfSpaceSmoothGreenWitness.memLp_boundaryComp
      (A.seq_contDiff k).continuous (A.seq_hasCompactSupport k))
    (exists_valueTrace A).choose_spec.1 (exists_valueTrace A).choose_spec.2

theorem normalLineSeq_tendsto : Tendsto (normalLineSeq A) atTop (𝓝 (normalL2 A)) := by
  exact tendsto_toLp
    (fun k ↦ HalfSpaceSmoothGreenWitness.memLp_boundaryComp
      (coordDeriv_contDiff (A.seq_contDiff k) 0).continuous
      (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport k) (coordinateAxis 0)))
    (exists_firstTrace A 0).choose_spec.1 (exists_firstTrace A 0).choose_spec.2

variable {R scale : ℝ} (hs : ∀ k, tsupport (A.seq k) ⊆ {x | |x 1| ≤ R})
  (hfit : R < scale * Real.pi) (hscale : 0 < scale)

theorem valueApprox_zero_eq (k : ℕ) :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (valueApprox A hs hfit hscale k) = lineFourier hscale (valueLineSeq A k) := by
  exact reading_zero_eq_lineFourier hscale (by norm_num) (A.seq k) _ _
    (smoothBoundaryL2_coe_ae _ _ _)

theorem normalApprox_zero_eq (k : ℕ) :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (normalApprox A hs hfit hscale k) = lineFourier hscale (normalLineSeq A k) := by
  exact reading_zero_eq_lineFourier hscale (by norm_num) (coordDeriv (A.seq k) 0) _ _
    (smoothBoundaryL2_coe_ae _ _ _)

/-- The fractional value limit has exactly the Fourier reading of the
previously derived line L² trace. This is an identity, not a supplied compatibility. -/
theorem valueLimit_zero_eq :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (valueLimit A hs hfit hscale) = lineFourier hscale (valueL2 A) := by
  let J := conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have H₁ := (J.continuous.tendsto _).comp (valueApprox_tendsto A hs hfit hscale)
  have H₂ := ((lineFourier hscale).continuous.tendsto _).comp (valueLineSeq_tendsto A)
  have H₂' : Tendsto (fun k ↦ J (valueApprox A hs hfit hscale k)) atTop
      (𝓝 (lineFourier hscale (valueL2 A))) :=
    H₂.congr (fun k ↦ (valueApprox_zero_eq A hs hfit hscale k).symm)
  exact tendsto_nhds_unique H₁ H₂'

/-- The same identification holds for the true normal derivative trace. -/
theorem normalLimit_zero_eq :
    conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (normalLimit A hs hfit hscale) = lineFourier hscale (normalL2 A) := by
  let J := conjugateSymmetricFiniteHsInclusion (κ := Unit) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have H₁ := (J.continuous.tendsto _).comp (normalApprox_tendsto A hs hfit hscale)
  have H₂ := ((lineFourier hscale).continuous.tendsto _).comp (normalLineSeq_tendsto A)
  have H₂' : Tendsto (fun k ↦ J (normalApprox A hs hfit hscale k)) atTop
      (𝓝 (lineFourier hscale (normalL2 A))) :=
    H₂.congr (fun k ↦ (normalApprox_zero_eq A hs hfit hscale k).symm)
  exact tendsto_nhds_unique H₁ H₂'

/-- The zero-order real L² realization of the fractional value limit is
literally the periodized line L² trace, via the proved Fourier equivalence. -/
theorem valueLimit_synthesis_eq :
    (boundaryFourierRealEquiv (κ := Unit)).symm
      (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (valueLimit A hs hfit hscale)) = singleCircle (periodize hscale (valueL2 A)) := by
  rw [valueLimit_zero_eq, synthesis_lineFourier]

theorem normalLimit_synthesis_eq :
    (boundaryFourierRealEquiv (κ := Unit)).symm
      (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (normalLimit A hs hfit hscale)) = singleCircle (periodize hscale (normalL2 A)) := by
  rw [normalLimit_zero_eq, synthesis_lineFourier]

variable {f' : CoordinatePlane → ℝ} {g' : Fin 2 → CoordinatePlane → ℝ}
  {h' : Fin 2 → Fin 2 → CoordinatePlane → ℝ} (B : InteriorApprox f' g' h')

theorem valueL2_eq_of_ae
    (hv : f =ᵐ[volume.restrict upperHalfPlane] f')
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] g' 0) : valueL2 A = valueL2 B := by
  apply Lp.ext
  exact (valueL2_coe_ae A).trans
    ((valueTrace_ae_eq_of_ae A B hv hd).trans (valueL2_coe_ae B).symm)

theorem normalL2_eq_of_ae
    (hv : g 0 =ᵐ[volume.restrict upperHalfPlane] g' 0)
    (hd : h 0 0 =ᵐ[volume.restrict upperHalfPlane] h' 0 0) : normalL2 A = normalL2 B := by
  apply Lp.ext
  exact (normalL2_coe_ae A).trans
    ((firstTrace_ae_eq_of_ae A B 0 hv hd).trans (normalL2_coe_ae B).symm)

/-- At a fixed angular scale, the fractional value is independent of the
approximation, the support bound, and the interior representatives. -/
theorem valueLimit_eq_of_ae {S : ℝ}
    (hbs : ∀ k, tsupport (B.seq k) ⊆ {x | |x 1| ≤ S}) (hbfit : S < scale * Real.pi)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] f')
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] g' 0) :
    valueLimit A hs hfit hscale = valueLimit B hbs hbfit hscale := by
  apply conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [valueLimit_zero_eq, valueLimit_zero_eq, valueL2_eq_of_ae A B hv hd]

theorem normalLimit_eq_of_ae {S : ℝ}
    (hbs : ∀ k, tsupport (B.seq k) ⊆ {x | |x 1| ≤ S}) (hbfit : S < scale * Real.pi)
    (hv : g 0 =ᵐ[volume.restrict upperHalfPlane] g' 0)
    (hd : h 0 0 =ᵐ[volume.restrict upperHalfPlane] h' 0 0) :
    normalLimit A hs hfit hscale = normalLimit B hbs hbfit hscale := by
  apply conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [normalLimit_zero_eq, normalLimit_zero_eq, normalL2_eq_of_ae A B hv hd]

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueL2

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalL2

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueL2_coe_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalL2_coe_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalL2_coe_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueLineSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLineSeq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalLineSeq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLineSeq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueLineSeq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLineSeq_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalLineSeq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLineSeq_tendsto

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueApprox_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueApprox_zero_eq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalApprox_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalApprox_zero_eq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueLimit_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLimit_zero_eq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalLimit_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLimit_zero_eq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueL2_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueL2_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalL2_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalL2_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueLimit_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLimit_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalLimit_eq_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLimit_eq_of_ae

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.valueLimit_synthesis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valueLimit_synthesis_eq

/-- info: 'SteklovLean.HalfSpaceFractionalTraceIdentification.normalLimit_synthesis_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalLimit_synthesis_eq

end SteklovLean.HalfSpaceFractionalTraceIdentification
