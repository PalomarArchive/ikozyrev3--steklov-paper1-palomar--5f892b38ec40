module

public import SteklovLean.HalfSpaceWeakFirstTrace
public import SteklovLean.HalfSpaceWithinGreen

@[expose] public section

/-! # First-order Green, locality and classical reading of the weak trace

The constructed trace satisfies the actual half-plane integration-by-parts
identity. Locality and agreement with C1 representatives up to the boundary
follow from that identity. Only value and first weak derivatives are used.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakFirstTrace HalfSpaceGreenDensityTransfer HalfSpaceSmoothGreenWitness
open HalfSpaceWithinGreen

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Both first Green identities, including the outward normal minus sign,
hold for the boundary value constructed from interior first-order data. -/
theorem firstGreen (A : Approx f g) (i : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then boundaryPairing (trace A) φ else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) := by
  have hdφ : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2
      (volume.restrict upperHalfPlane) :=
    ((EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
      (EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i))).restrict _
  have hφμ : MemLp φ 2 (volume.restrict upperHalfPlane) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict _
  have hφbd := memLp_boundaryComp hφ.continuous hφc
  have hseqbd := fun n ↦ HalfSpaceWeakTraceOperator.traceMemLp (smoothCore A n)
  have limL := integral_mul_tendsto hdφ A.seq_value_memLp A.value_memLp A.tendsto_value
  have limR := integral_mul_tendsto hφμ (fun n ↦ A.seq_first_memLp n i)
    (A.first_memLp i) (A.tendsto_first i)
  have limB := integral_mul_tendsto hφbd hseqbd (Lp.memLp (trace A)) (tendsto_boundary A)
  have green : ∀ n, ∫ x, A.seq n x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else 0) -
        ∫ x, fderiv ℝ (A.seq n) x (coordinateAxis i) * φ x
          ∂(volume.restrict upperHalfPlane) :=
    fun n ↦ green_of_smooth (A.seq_contDiff n) (A.seq_hasCompactSupport n) i hφ hφc
  have limIf : Tendsto (fun n ↦ if i = 0 then
      ∫ t, A.seq n (boundaryPoint t) * φ (boundaryPoint t) else (0 : ℝ)) atTop
      (𝓝 (if i = 0 then boundaryPairing (trace A) φ else 0)) := by
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact limB
    · simp only [ite_eq_right hi]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique (Filter.Tendsto.congr green limL) (limIf.neg.sub limR)

/-- Equality of the interior value and normal derivative on an open set
forces equality of the actual boundary traces there. -/
theorem trace_locality {F : CoordinatePlane → ℝ} {G : Fin 2 → CoordinatePlane → ℝ}
    (A : Approx f g) (B : Approx F G) {U : Set CoordinatePlane} (hU : IsOpen U)
    (hv : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → f x = F x)
    (hd : ∀ᵐ x ∂(volume.restrict upperHalfPlane), x ∈ U → g 0 x = G 0 x) :
    ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → trace A t = trace B t :=
  HalfSpaceTraceLocality.trace_ae_eq_on_of_green (Lp.memLp (trace A)) (Lp.memLp (trace B))
    (fun _ hφ hφc ↦ by simpa only [ite_true] using firstGreen A 0 hφ hφc)
    (fun _ hφ hφc ↦ by simpa only [ite_true] using firstGreen B 0 hφ hφc) hU hv hd

/-- Agreement with the literal boundary restriction of a representative
that is C1 only within the closed half-plane. No boundary reading is assumed. -/
theorem trace_eq_boundary {F : CoordinatePlane → ℝ}
    (A : Approx f g) (hF : ContDiffOn ℝ 1 F upperHalfPlane) (hFc : HasCompactSupport F)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] F)
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] withinPartial F 0) :
    trace A =ᵐ[volume] fun t ↦ F (boundaryPoint t) := by
  have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
    (Lp.memLp (trace A)) (memLp_boundary hF.continuousOn hFc 2)
    (fun _ hφ hφc ↦ by simpa only [ite_true] using firstGreen A 0 hφ hφc)
    (fun _ hφ hφc ↦ green_normal hF hFc hφ hφc) isOpen_univ
    (hv.mono fun _ hx _ ↦ hx) (hd.mono fun _ hx _ ↦ hx)
  exact H.mono fun t ht ↦ ht (mem_univ _)

/-- The constructed trace of arbitrary compact weak first-order input
satisfies Green, with no ready approximation or boundary identity as input. -/
theorem weakTrace_green (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f)) (i : Fin 2)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ φ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane) =
      -(if i = 0 then boundaryPairing (weakTrace hf hg H hfc) φ else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) :=
  firstGreen (approx hf hg H hfc) i hφ hφc

/-- The same weak-input construction reads a C1 representative literally
at the boundary, using only its interior value and normal derivative. -/
theorem weakTrace_eq_boundary (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, WeakDeriv.HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f)) {F : CoordinatePlane → ℝ}
    (hF : ContDiffOn ℝ 1 F upperHalfPlane) (hFc : HasCompactSupport F)
    (hv : f =ᵐ[volume.restrict upperHalfPlane] F)
    (hd : g 0 =ᵐ[volume.restrict upperHalfPlane] withinPartial F 0) :
    weakTrace hf hg H hfc =ᵐ[volume] fun t ↦ F (boundaryPoint t) :=
  trace_eq_boundary (approx hf hg H hfc) hF hFc hv hd

end SteklovLean.HalfSpaceWeakFirstGreen

/-- info: 'SteklovLean.HalfSpaceWeakFirstGreen.firstGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstGreen.firstGreen

/-- info: 'SteklovLean.HalfSpaceWeakFirstGreen.trace_locality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstGreen.trace_locality

/-- info: 'SteklovLean.HalfSpaceWeakFirstGreen.trace_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstGreen.trace_eq_boundary

/-- info: 'SteklovLean.HalfSpaceWeakFirstGreen.weakTrace_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstGreen.weakTrace_green

/-- info: 'SteklovLean.HalfSpaceWeakFirstGreen.weakTrace_eq_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakFirstGreen.weakTrace_eq_boundary
