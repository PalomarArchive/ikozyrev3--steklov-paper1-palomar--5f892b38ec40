module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import SteklovLean.CatenoidRadialHarmonic
public import SteklovLean.ComplexModeODE

@[expose] public section

/-!
# Mode completeness of a genuine (non-mode-form) harmonic field: the forward projection

**Scope, stated before any declaration.**  `SteklovLean.CatenoidRadialHarmonic` built the
*separated-mode* 2-D harmonic object: it defined `IsSeparatedHarmonic` (each angular Fourier
coefficient of the field solves the radial ODE `R'' = n²R`), proved that a genuine radial solution
tensored with an angular character is separated-harmonic, and assembled a separated-harmonic field
from its modes (`separatedHarmonic_assembly`).  What it *assumed* — and both the field-5 and field-6
mode-decomposition reports named this as the single shared remaining blocker — is the **forward
projection**: that an arbitrary harmonic field, *not presented in separated-mode form*, has each of
its angular Fourier coefficients lying in `catRadialSolutions n`.  Without that, `IsSeparatedHarmonic`
is a hypothesis one must *impose*, and the head+tail presentation of rows 5/6 is postulated rather
than derived.

This file closes that forward projection for a **genuinely smooth (classical) harmonic field**, using
the landed flat-cylinder Fourier-mode machinery.  Concretely: for a jointly continuous slice family
`u : ℝ → S¹ → ℂ` with longitudinal derivatives `ut`, `utt` and angular second derivative `theta2`
satisfying the flat-cylinder Laplace equation `utt + theta2 = 0` pointwise (this is catenoid
harmonicity, by the derived conformal factor `cosh²σ` — `catenoid_conformal_harmonic_iff`), the
`CylinderFourierODE.flatLaplace_modeData_of_joint_continuous` package produces, mode by mode, the
per-frequency coefficient ODE `c_n'' = n²c_n` (dominated differentiation under the Haar integral in
`σ`, angular integration by parts on the circle in `θ`).  `ComplexModeODE.solves_{re,im}_of_flatLaplace_mode`
turns each complex coefficient ODE into the real `CrossSection.Solves n` for its real and imaginary
parts.  We package the field as the abstract `angularL2`-valued field `toAngularField u` (each slice
placed in `L²` by the continuous-function embedding), identify its `fieldRadialProfile` with the Haar
Fourier coefficient (`fourierCoeff_toLp`), and conclude `IsSeparatedHarmonic (toAngularField u)`.
Composed with `separatedHarmonic_assembly` this **derives** — no separated/mode-form premise — the
head+tail Hilbert-sum presentation that rows 5/6 previously assumed.

**LIMITATION (the exact remaining residual, before the results).**  This closes the projection for a
*classical/smooth* harmonic field: the hypotheses are joint continuity, genuine longitudinal
derivatives, and a periodic `C²` angular representative (exactly the smooth-flat-harmonic hypothesis
block already carried by `ComplexModeODE.toLp_eq_positiveTailDampedSynthesize_of_joint_continuous_flat_harmonic`).
It does **not** derive that smoothness from bare weak-`W²·²_δ` membership: the *interior elliptic
regularity* step (a weak `W²·²` catenoid-end solution is jointly-`C²` smooth, so this projection
applies) is the sole remaining residual, and is not carried out here.  Rows 5/6/8 therefore stay
`reduction`; this file removes the "`IsSeparatedHarmonic` is postulated" gap and re-narrows the shared
residual to weak-⇒-smooth elliptic regularity.  Nothing is faked: the harmonicity hypothesis is the
genuine pointwise flat Laplace equation (not a mode-form premise), and the conclusion's non-vacuity is
inherited from the identical smooth-field hypothesis block already in the tree.
-/

open Real Complex MeasureTheory
open scoped Real

noncomputable section

namespace SteklovLean.CatenoidWeakHarmonicModeCompleteness

open SteklovLean.CatenoidHarmonicEndData
open SteklovLean.CatenoidFourierSynthesis
open SteklovLean.CatenoidRadialHarmonic
open SteklovLean.CylinderFourierODE
open SteklovLean.ComplexModeODE

/-- The abstract angular-`L²` field of a jointly continuous slice family.  At each longitudinal
coordinate `σ` the circle slice `θ ↦ u σ θ` is a continuous function, placed into the angular `L²`
space `angularL2` by the continuous-function embedding `ContinuousMap.toLp`.  This is the bridge from
the concrete pointwise field `u` to the abstract `fieldRadialProfile`/`IsSeparatedHarmonic` world. -/
def toAngularField (u : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hu : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => u p.1 p.2) : ℝ → angularL2 :=
  fun σ => ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ⟨u σ, hu.comp (Continuous.prodMk_right σ)⟩

/-- The radial profile of `toAngularField u` at frequency `n` is the genuine Haar Fourier coefficient
of the slice: `ContinuousMap.toLp` is a.e. equal to the continuous slice, so its Fourier coefficient
coincides (`fourierCoeff_toLp`). -/
theorem fieldRadialProfile_toAngularField (u : ℝ → AddCircle (2 * Real.pi) → ℂ)
    (hu : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => u p.1 p.2) (n : ℤ) (σ : ℝ) :
    fieldRadialProfile (toAngularField u hu) n σ = fourierCoeff (u σ) n :=
  fourierCoeff_toLp (f := ⟨u σ, hu.comp (Continuous.prodMk_right σ)⟩) n

/-- **The forward projection (smooth/classical case).**  A jointly continuous flat-cylinder harmonic
field — joint continuity of the slice `u`, its longitudinal derivatives `ut`, `utt`, a periodic `C²`
angular representative, and the pointwise flat Laplace equation `utt + theta2 = 0` — has each angular
Fourier coefficient of its abstract `angularL2` field solving the radial ODE `R'' = n²R`; that is, it
**is** separated-harmonic.  No separated/mode-form premise is imposed on `u`: the mode structure is
*derived* from the flat Laplace equation via the landed Fourier-mode reduction
(`flatLaplace_modeData_of_joint_continuous`, `solves_{re,im}_of_flatLaplace_mode`).

LIMITATION: this is the *classical* case (smoothness hypotheses on `u`); it does not derive that
smoothness from weak-`W²·²_δ` membership (interior elliptic regularity), which is the remaining
residual. -/
theorem isSeparatedHarmonic_toAngularField
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hu : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => u p.1 p.2)
    (hut : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => ut p.1 p.2)
    (hutt : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => utt p.1 p.2)
    (hlong : ∀ θ t, HasDerivAt (fun s => u s θ) (ut t θ) t)
    (hlong2 : ∀ θ t, HasDerivAt (fun s => ut s θ) (utt t θ) t)
    (hang : ∀ t, ∃ f f1 f2 : ℝ → ℂ,
      u t = AddCircle.liftIoc (2 * Real.pi) 0 f ∧
        theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 f2 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f (f1 x) x) ∧
        IntervalIntegrable f1 volume 0 (2 * Real.pi) ∧ f (2 * Real.pi) = f 0 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f1 (f2 x) x) ∧
        IntervalIntegrable f2 volume 0 (2 * Real.pi) ∧ f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ t θ, utt t θ + theta2 t θ = 0) :
    IsSeparatedHarmonic (toAngularField u hu) := by
  have hdata := flatLaplace_modeData_of_joint_continuous hu hut hutt hlong hlong2 hang hlaplace
  intro n
  have hre := solves_re_of_flatLaplace_mode (n := n)
    (fun t => (hdata n t).1) (fun t => (hdata n t).2.1) (fun t => (hdata n t).2.2)
  have him := solves_im_of_flatLaplace_mode (n := n)
    (fun t => (hdata n t).1) (fun t => (hdata n t).2.1) (fun t => (hdata n t).2.2)
  have hfunre : (fun σ => (fieldRadialProfile (toAngularField u hu) n σ).re)
      = fun t => (fourierCoeff (u t) n).re := by
    funext σ; rw [fieldRadialProfile_toAngularField]
  have hfunim : (fun σ => (fieldRadialProfile (toAngularField u hu) n σ).im)
      = fun t => (fourierCoeff (u t) n).im := by
    funext σ; rw [fieldRadialProfile_toAngularField]
  refine ⟨?_, ?_⟩
  · rw [mem_catRadialSolutions, hfunre]; exact hre
  · rw [mem_catRadialSolutions, hfunim]; exact him

/-- **The head+separated-mode presentation is derived, not assumed.**  A jointly continuous
flat-cylinder harmonic field's abstract `angularL2` field is (i) at each `σ` the angular `L²`-Hilbert
sum over frequency of `(radial profile) ⊗ (angular character)` and (ii) each radial profile is
annihilated by the catenoid Laplace–Beltrami radial operator `catModeRadial` of its frequency.  This
is exactly the head + decaying-mode series presentation rows 5/6 previously postulated, now obtained
from the pointwise flat Laplace equation through `isSeparatedHarmonic_toAngularField` and
`separatedHarmonic_assembly`.

LIMITATION: smooth/classical harmonic field; the weak-`W²·²_δ` ⇒ smoothness elliptic-regularity step
remains the sole residual, so rows 5/6/8 stay `reduction`. -/
theorem catenoid_smoothHarmonic_head_plus_separated_modes
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hu : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => u p.1 p.2)
    (hut : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => ut p.1 p.2)
    (hutt : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => utt p.1 p.2)
    (hlong : ∀ θ t, HasDerivAt (fun s => u s θ) (ut t θ) t)
    (hlong2 : ∀ θ t, HasDerivAt (fun s => ut s θ) (utt t θ) t)
    (hang : ∀ t, ∃ f f1 f2 : ℝ → ℂ,
      u t = AddCircle.liftIoc (2 * Real.pi) 0 f ∧
        theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 f2 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f (f1 x) x) ∧
        IntervalIntegrable f1 volume 0 (2 * Real.pi) ∧ f (2 * Real.pi) = f 0 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f1 (f2 x) x) ∧
        IntervalIntegrable f2 volume 0 (2 * Real.pi) ∧ f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ t θ, utt t θ + theta2 t θ = 0) :
    (∀ σ, HasSum
        (fun n : ℤ => fieldRadialProfile (toAngularField u hu) n σ • angularSeparatedMode n)
        (toAngularField u hu σ)) ∧
      (∀ n : ℤ, ∀ σ,
        catModeRadial (n : ℝ) (fun σ => (fieldRadialProfile (toAngularField u hu) n σ).re) σ = 0 ∧
        catModeRadial (n : ℝ) (fun σ => (fieldRadialProfile (toAngularField u hu) n σ).im) σ = 0) :=
  separatedHarmonic_assembly
    (isSeparatedHarmonic_toAngularField hu hut hutt hlong hlong2 hang hlaplace)

/-- **`paper1_catenoid_smooth_harmonic_mode_completeness` (forward projection, rows 5–8 shared
residual).**  Combining the two directions of `CatenoidRadialHarmonic` with the projection landed
here: a genuine (non-mode-form) smooth flat-cylinder harmonic field is separated-harmonic, and hence
assembled from its `(radial profile) ⊗ (angular character)` modes — the head + decaying-mode series.

LIMITATION: the smoothness hypotheses (joint continuity, longitudinal derivatives, periodic `C²`
angular representative) are the *classical* input; deriving them from bare weak-`W²·²_δ` membership
(interior elliptic regularity) is the remaining residual, so no row is promoted to `proved`. -/
theorem paper1_catenoid_smooth_harmonic_mode_completeness
    {u ut utt theta2 : ℝ → AddCircle (2 * Real.pi) → ℂ}
    (hu : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => u p.1 p.2)
    (hut : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => ut p.1 p.2)
    (hutt : Continuous fun p : ℝ × AddCircle (2 * Real.pi) => utt p.1 p.2)
    (hlong : ∀ θ t, HasDerivAt (fun s => u s θ) (ut t θ) t)
    (hlong2 : ∀ θ t, HasDerivAt (fun s => ut s θ) (utt t θ) t)
    (hang : ∀ t, ∃ f f1 f2 : ℝ → ℂ,
      u t = AddCircle.liftIoc (2 * Real.pi) 0 f ∧
        theta2 t = AddCircle.liftIoc (2 * Real.pi) 0 f2 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f (f1 x) x) ∧
        IntervalIntegrable f1 volume 0 (2 * Real.pi) ∧ f (2 * Real.pi) = f 0 ∧
        (∀ x, x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → HasDerivAt f1 (f2 x) x) ∧
        IntervalIntegrable f2 volume 0 (2 * Real.pi) ∧ f1 (2 * Real.pi) = f1 0)
    (hlaplace : ∀ t θ, utt t θ + theta2 t θ = 0) :
    IsSeparatedHarmonic (toAngularField u hu) ∧
      (∀ σ, HasSum
        (fun n : ℤ => fieldRadialProfile (toAngularField u hu) n σ • angularSeparatedMode n)
        (toAngularField u hu σ)) :=
  ⟨isSeparatedHarmonic_toAngularField hu hut hutt hlong hlong2 hang hlaplace,
    (catenoid_smoothHarmonic_head_plus_separated_modes
      hu hut hutt hlong hlong2 hang hlaplace).1⟩

/-! ## Non-vacuity: a genuine (non-degenerate) harmonic field satisfying the hypotheses -/

/-- **Non-vacuity witness — the affine zero mode.**  The field `u σ θ = σ`, constant along each
angular circle and affine in the longitudinal coordinate.  This is a genuine minimal-catenoid
harmonic field: it is the retained affine head mode (the `b₀` coefficient of field 5), not a
flat/degenerate placeholder.  It satisfies every hypothesis of the projection theorem, so the theorem
is non-vacuous. -/
def affineZeroMode : ℝ → AddCircle (2 * Real.pi) → ℂ := fun σ _ => (σ : ℂ)

theorem continuous_affineZeroMode :
    Continuous fun p : ℝ × AddCircle (2 * Real.pi) => affineZeroMode p.1 p.2 :=
  Complex.continuous_ofReal.comp continuous_fst

/-- The affine zero-mode field is separated-harmonic: the projection theorem fires on a genuine,
non-degenerate harmonic field, so its hypotheses are satisfiable. -/
theorem isSeparatedHarmonic_affineZeroMode :
    IsSeparatedHarmonic (toAngularField affineZeroMode continuous_affineZeroMode) := by
  refine isSeparatedHarmonic_toAngularField
    (u := affineZeroMode) (ut := fun _ _ => 1) (utt := fun _ _ => 0) (theta2 := fun _ _ => 0)
    continuous_affineZeroMode continuous_const continuous_const
    (fun θ t => by
      have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      exact h)
    (fun θ t => hasDerivAt_const t (1 : ℂ))
    (fun t => ⟨fun _ => (t : ℂ), fun _ => 0, fun _ => 0, rfl, rfl,
      (fun x _ => by simpa using hasDerivAt_const x (t : ℂ)),
      intervalIntegrable_const, rfl,
      (fun x _ => hasDerivAt_const x (0 : ℂ)), intervalIntegrable_const, rfl⟩)
    (fun t θ => by simp)

/-- The affine zero-mode field is genuinely nonzero: its zeroth radial profile at `σ = 1` is the
constant `1`, a nonzero separated radial solution.  So the non-vacuity witness is non-degenerate — not
the zero field. -/
theorem fieldRadialProfile_affineZeroMode :
    fieldRadialProfile (toAngularField affineZeroMode continuous_affineZeroMode) 0 1 = 1 := by
  rw [fieldRadialProfile_toAngularField]
  have hconst : affineZeroMode 1 = fun _ : AddCircle (2 * Real.pi) => (1 : ℂ) := by
    funext θ; simp [affineZeroMode]
  rw [hconst]
  simp [fourierCoeff]

/-! ## Consolidated 2-D radial⊗angular separated-mode completeness (rows 7/8 shared residual) -/

/-- **`paper1_catenoid_two_d_separated_mode_completeness` (the 2-D radial⊗angular Fourier
completeness object shared by ledger rows 7/8).**  This lifts the already-landed *angular*
Hilbert-basis completeness of `CatenoidFourierSynthesis` together with the *radial* separated-mode ODE
structure of `CatenoidRadialHarmonic` and the *forward projection* of this file into one citable
statement of the 2-D separated-mode completeness:

1. **Angular Hilbert-basis completeness** — the topological closure of the `ℂ`-span of the separated
   angular modes `angularSeparatedMode` is the *entire* angular `L²` space
   (`catenoid_angular_fourier_synthesis`).
2. **Genuine 2-D modes** — every radial ODE solution `R ∈ catRadialSolutions n₀` tensored with the
   angular character of frequency `n₀` is a separated-harmonic 2-D field.
3. **2-D assembly** — every separated-harmonic field is, at each longitudinal `σ`, the angular
   `L²`-Hilbert sum over frequency of its `(radial profile) ⊗ (angular character)` separated modes.
4. **Non-vacuity by a non-mode-form harmonic field** — the genuine nonzero affine head field `u = σ`,
   presented *without* any separated-mode form, is separated-harmonic (via the forward projection
   `isSeparatedHarmonic_affineZeroMode`), so the completeness object captures an honest harmonic field
   and is not a vacuous relabelling of the mode space.

**LIMITATION (stated before use, no overclaim).**  Parts 2–4 identify the 2-D separated-mode
harmonic object and, for a *classical/smooth* harmonic field, its assembly from separated modes; part
4's forward projection consumes the smoothness hypotheses of
`paper1_catenoid_smooth_harmonic_mode_completeness`.  Deriving those hypotheses — i.e. that an
*arbitrary bare weak-`W²·²_δ`* catenoid-end harmonic field is jointly-`C²` and hence separated-mode —
is interior elliptic regularity (the named `next_closure_theorem`
`bare_weak_W22_catenoid_end_field_satisfies_flat_laplace_equation_and_completes_angular_fourier_synthesis`),
the single hard PDE core shared by ledger rows 5–8 and *not* carried out anywhere in the tree.
Consequently this does **not** identify the *full* (weak) geometric harmonic space with the `L²`-span
of the separated modes with zero hypotheses, and rows 7/8 stay `reduction`. -/
theorem paper1_catenoid_two_d_separated_mode_completeness :
    (Submodule.span ℂ (Set.range angularSeparatedMode)).topologicalClosure = ⊤ ∧
      (∀ (n₀ : ℤ) (R : ℝ → ℝ), R ∈ catRadialSolutions (n₀ : ℝ) →
        IsSeparatedHarmonic (separatedModeField n₀ R)) ∧
      (∀ F : ℝ → angularL2, IsSeparatedHarmonic F →
        ∀ σ, HasSum (fun n : ℤ => fieldRadialProfile F n σ • angularSeparatedMode n) (F σ)) ∧
      IsSeparatedHarmonic (toAngularField affineZeroMode continuous_affineZeroMode) :=
  ⟨catenoid_angular_fourier_synthesis,
    paper1_catenoid_radial_harmonic_assembly.1,
    paper1_catenoid_radial_harmonic_assembly.2,
    isSeparatedHarmonic_affineZeroMode⟩

end SteklovLean.CatenoidWeakHarmonicModeCompleteness

section AxiomCheck

open SteklovLean.CatenoidWeakHarmonicModeCompleteness

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.toAngularField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.toAngularField

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.fieldRadialProfile_toAngularField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.fieldRadialProfile_toAngularField

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_toAngularField

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.catenoid_smoothHarmonic_head_plus_separated_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.catenoid_smoothHarmonic_head_plus_separated_modes

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.paper1_catenoid_smooth_harmonic_mode_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.paper1_catenoid_smooth_harmonic_mode_completeness

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.affineZeroMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.affineZeroMode

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.continuous_affineZeroMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.continuous_affineZeroMode

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_affineZeroMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.isSeparatedHarmonic_affineZeroMode

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.fieldRadialProfile_affineZeroMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.fieldRadialProfile_affineZeroMode

/-- info: 'SteklovLean.CatenoidWeakHarmonicModeCompleteness.paper1_catenoid_two_d_separated_mode_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CatenoidWeakHarmonicModeCompleteness.paper1_catenoid_two_d_separated_mode_completeness

end AxiomCheck
