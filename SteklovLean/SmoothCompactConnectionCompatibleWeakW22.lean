module

public import SteklovLean.ConnectionCompatibleWeakW22
public import SteklovLean.ClassicalWeakSecondChartDerivative
public import SteklovLean.ContGrad
public import SteklovLean.CompactChartL2Transport

@[expose] public section

/-!
# Smooth compact scalar fields in the compatible weak carrier

This module isolates the exact remaining physical-Hessian obligations in the construction of a
`CompatibleWeakW22` representative.  For a compactly supported `C²` scalar it proves the value
and gradient weighted slots and all classical weak chart identities.  Canonical assembly through
`rawFromFields` proves the chart reconstruction laws and the Levi--Civita compatibility equation.

The caller supplies a physical symmetric Hessian field, measurability of its chart coefficients,
its invariant weighted `L²` slot, and the pointwise identification of the canonical raw second
reading with the classical ordered chart derivative on each weak test domain.  These are exactly
the facts still needed to connect the strong induced Hessian built in `SecondOrderPre` to the weak
physical carrier; no abstract interface or new axiom is introduced here.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.SmoothCompactConnectionCompatibleWeakW22

open ClosableManifold GenuineWeakW22 InvariantWeakW22 InvariantWeakLimitCarrier
open ClassicalWeakChartDerivative ClassicalWeakSecondChartDerivative
open ConnectionCompatibleWeakW22

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The canonical physical raw field associated to a scalar differential and a supplied
covariant-two-tensor field. -/
def raw (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) (f : M → ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    WeakW22Raw I A :=
  rawFromFields I b Gamma A f (fun p ↦ mvfderiv I f p) Q

@[simp] theorem raw_fn (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) (f : M → ℝ)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    (raw I b Gamma A f Q).fn = f := rfl

theorem gradientCoeff_aestronglyMeasurable (rho : M → ℝ) (delta : ℝ)
    (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (n : ℕ) (i : Fin 2) :
    AEStronglyMeasurable ((raw I b Gamma A f Q).gradientCoeff n i)
      ((MS.mu1 I mu b rho delta).restrict (A.patch n)) := by
  obtain ⟨_, X, hXc, hXr⟩ := ContGrad.hasContGrad_of_contMDiff I (hf.of_le (by norm_num))
  set e := extChartAt I (A.centres n)
  have hframe : ContinuousOn
      (fun p : M ↦ (TotalSpace.mk' E p (chartFrameFib I (A.centres n) p (b i)) :
        TotalSpace E (fun q : M ↦ TangentSpace I q))) (A.patch n) := by
    have hbase := continuousOn_mk_chartFrame I (A.centres n) (b i)
    have hcomp := (hbase.comp (continuousOn_extChartAt (A.centres n)) e.mapsTo).mono
      (A.patch_subset_source n)
    refine hcomp.congr ?_
    intro p hp
    simp only [Function.comp_apply]
    rw [e.left_inv (A.patch_subset_source n hp)]
  have hinner : ContinuousOn
      (fun p : M ↦ inner ℝ (X p) (chartFrameFib I (A.centres n) p (b i))) (A.patch n) :=
    ContinuousOn.inner_bundle hXc.continuousOn hframe
  apply (hinner.congr fun p _ ↦ hXr p (chartFrameFib I (A.centres n) p (b i))).aestronglyMeasurable
  exact A.patch_measurable n

/-- Classical `C²` regularity supplies the complete local weak second identity once the physical
raw second reading is identified pointwise with the ordered classical derivative. -/
theorem weak_reading (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) {f : M → ℝ}
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hjet : ∀ n i j z, z ∈ WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I (raw I b Gamma A f Q) n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i)) z (b j))
    (n : ℕ) (i j : Fin 2) :
    WeakDeriv.HasWeakSecondLineDerivAtOnLocallyL2 mu
      (chartRep I (A.centres n) (raw I b Gamma A f Q).fn)
      (gradientCoeffChartReading I (raw I b Gamma A f Q) n i)
      (rawSecondChartReading I (raw I b Gamma A f Q) n i j)
      (b i) (b j) (WeakW22Atlas.testDomain I A n) := by
  have hclass := hasWeakSecond_chartRep I mu (A.centres n) isOpen_univ hf.contMDiffOn
    (b i) (b j)
  have hsub : WeakW22Atlas.testDomain I A n ⊆ modelDomain I (A.centres n) Set.univ :=
    fun z hz ↦ ⟨CompactChartL2Transport.testDomain_subset_chartU I A n hz, Set.mem_univ _⟩
  apply (hclass.restrict hsub).congr_on
  · intro z _
    rfl
  · intro z hz
    have hz' := hsub hz
    simp only [gradientCoeffChartReading, raw,
      ConnectionCompatibleWeakW22.rawFromFields]
    exact fderiv_chartRep_reading I (A.centres n) isOpen_univ
      (hf.of_le (by norm_num)).contMDiffOn hz' (b i)
  · intro z hz
    exact (hjet n i j z hz).symm

/-- Assemble a globally `C²` scalar with explicitly finite weighted value,
gradient and Hessian slots into the actual Levi-compatible weak carrier. This
is the noncompact counterpart of `ofSmoothCompactFields`; no support condition
is hidden in the interface. -/
def ofSmoothFields (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2)
    (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) (f : M → ℝ)
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hQsym : ∀ p v w, Q p v w = Q p w v)
    (hQmeas : ∀ n i j, AEStronglyMeasurable ((raw I b Gamma A f Q).hessianCoeff n i j)
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)))
    (hvalue : MemLp f 2 (MS.mu0 I mu b rho delta))
    (hgradient : MemLp (invariantGradientNorm I (raw I b Gamma A f Q)) 2
      (MS.mu1 I mu b rho delta))
    (hQmem : MemLp (invariantHessianNorm I hE (raw I b Gamma A f Q)) 2
      (MS.mu2 I mu b rho delta))
    (hjet : ∀ n i j z, z ∈ WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I (raw I b Gamma A f Q) n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i)) z (b j)) :
    CompatibleWeakW22 I b Gamma A mu rho delta hE := by
  let u : InvariantWeakW22T I mu b rho delta hE A := ⟨raw I b Gamma A f Q, by
    refine ⟨?_, hQmeas, ?_, ?_, hQsym, ?_, hvalue, hgradient, hQmem⟩
    · exact gradientCoeff_aestronglyMeasurable I mu b rho delta Gamma A hf Q
    · intro n
      filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
      exact localCotangentField_of_frame_readings I b (A.patch_subset_source n hp) _
    · intro n
      filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
      exact localCovariant2Field_of_frame_readings I b (A.patch_subset_source n hp) _
    · exact weak_reading I mu b Gamma A hf Q hjet⟩
  exact ⟨u, rawFromFields_hasConnectionHessian I b Gamma (MS.mu2 I mu b rho delta) A
    f (fun p ↦ mvfderiv I f p) Q⟩

set_option linter.style.haveILetI false in
/-- Assemble a compactly supported smooth scalar and its genuine physical Hessian into the actual
Levi-compatible weak `W²²` carrier.  Smoothness discharges the scalar, gradient, and distributional
slots; `rawFromFields` discharges both tensor reconstruction and Levi compatibility. -/
def ofSmoothCompactFields (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) (f : M → ℝ)
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hQsym : ∀ p v w, Q p v w = Q p w v)
    (hQmeas : ∀ n i j, AEStronglyMeasurable ((raw I b Gamma A f Q).hessianCoeff n i j)
      ((MS.mu2 I mu b rho delta).restrict (A.patch n)))
    (hQmem : MemLp (invariantHessianNorm I hE (raw I b Gamma A f Q)) 2
      (MS.mu2 I mu b rho delta))
    (hjet : ∀ n i j z, z ∈ WeakW22Atlas.testDomain I A n →
      rawSecondChartReading I (raw I b Gamma A f Q) n i j z =
        fderiv ℝ (fun y ↦ fderiv ℝ (chartRep I (A.centres n) f) y (b i)) z (b j)) :
    CompatibleWeakW22 I b Gamma A mu rho delta hE := by
  letI : IsFiniteMeasureOnCompacts (MS.mu0 I mu b rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu0 I mu b rho delta hrho hrhop
  letI : IsFiniteMeasureOnCompacts (MS.mu1 I mu b rho delta) :=
    MS.isFiniteMeasureOnCompacts_mu1 I mu b rho delta hrho hrhop
  let u : InvariantWeakW22T I mu b rho delta hE A := ⟨raw I b Gamma A f Q, by
    refine ⟨?_, hQmeas, ?_, ?_, hQsym, ?_, ?_, ?_, hQmem⟩
    · exact gradientCoeff_aestronglyMeasurable I mu b rho delta Gamma A hf Q
    · intro n
      filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
      exact localCotangentField_of_frame_readings I b (A.patch_subset_source n hp) _
    · intro n
      filter_upwards [ae_restrict_mem (A.patch_measurable n)] with p hp
      exact localCovariant2Field_of_frame_readings I b (A.patch_subset_source n hp) _
    · exact weak_reading I mu b Gamma A hf Q hjet
    · exact hf.continuous.memLp_of_hasCompactSupport hfsupp
    · exact (ContGrad.mem_C1d_of_contMDiff I mu b rho delta
        (hf.of_le (by norm_num)) hfsupp).2.2⟩
  exact ⟨u, rawFromFields_hasConnectionHessian I b Gamma (MS.mu2 I mu b rho delta) A
    f (fun p ↦ mvfderiv I f p) Q⟩

@[simp] theorem ofSmoothCompactFields_fn (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hrhop : ∀ p, 0 < rho p)
    (Gamma : ConnectionCompatibleWeakW22.Coefficients (E := E) (M := M))
    (A : WeakW22Atlas (M := M) I) (f : M → ℝ)
    (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) 2 f) (hfsupp : HasCompactSupport f)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hQsym hQmeas hQmem hjet) :
    (InvariantWeakW22T.raw I mu b
      (ofSmoothCompactFields I mu b rho delta hE hrho hrhop Gamma A f hf hfsupp Q
        hQsym hQmeas hQmem hjet).1).fn = f := rfl

end SteklovLean.SmoothCompactConnectionCompatibleWeakW22

/-- info: 'SteklovLean.SmoothCompactConnectionCompatibleWeakW22.ofSmoothCompactFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactConnectionCompatibleWeakW22.ofSmoothCompactFields

/-- info: 'SteklovLean.SmoothCompactConnectionCompatibleWeakW22.ofSmoothFields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactConnectionCompatibleWeakW22.ofSmoothFields
