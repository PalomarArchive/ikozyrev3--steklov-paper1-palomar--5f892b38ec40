module

public import SteklovLean.WeakW12PlaneNorm

@[expose] public section

/-! # Local smooth approximation in the original physical weighted weak norm
Every full weak input multiplied by a geometric compact chart cutoff is
approximated by the actual classical smooth lifts in the original norm.
Global reconstruction and cutoffs at infinity remain separate obligations.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.WeakW12LocalSmoothApprox
open WeakW12Carrier WeakW12Classical FullChartAffineWeakJet
open WeakW12SmoothChartLift WeakW12SmoothLiftLimit WeakW12PlaneNorm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] {rho : M → ℝ} {δ : ℝ}
  (c : M) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
  {K : Set E} (hK : IsCompact K)
  (hKT : K ⊆ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target)
  (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
  (hsupport : tsupport ψ ∩ range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K)
  (z : E) (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hs : tsupport ψ ∩ interior (range ((𝓡∂ 2).transContinuousLinearEquiv e)) ⊆ interior K)

/-- The actual compact smooth lifts approximate the original global weak
cutoff product in its physical weighted quadratic norm. One support and index
are chosen before every full weak input; boundary values are unrestricted. -/
theorem exists_approx :
    ∃ (S : Set M) (N : ℕ), IsCompact S ∧ S ⊆ (chartAt (EuclideanHalfSpace 2) c).source ∧
      ∀ u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
      ∃ s : ℕ → MS.C1dT ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ,
        let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
        (∀ n, MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s n) =
          liftApprox e μ c hrho hpos hK hKT ψ hψ z hs hz u (n + N) ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ (MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s n)) ∧
          tsupport (MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s n)) ⊆ S) ∧
        Tendsto (fun n ↦ ‖toWeakRaw I μ (halfSpaceBasis e) (s n) -
          cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u‖) atTop (𝓝 0) := by
  obtain ⟨S₀, N, hS₀, hS₀c, hseq⟩ :=
    exists_classical_sequence_to_cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs
  obtain ⟨S₁, hS₁, hS₁c, hcut⟩ := exists_cutoff_support e μ c hrho hpos hK hKT ψ hψ hsupport
  let I := ((𝓡∂ 2).transContinuousLinearEquiv e)
  let S := S₀ ∪ S₁
  have hS : IsCompact S := hS₀.union hS₁
  have hSc : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source := union_subset hS₀c hS₁c
  have hSc' : S ⊆ (extChartAt I c).source := by simpa only [extChartAt_source] using hSc
  let B := (extChartAt I c) '' S
  have hB : IsCompact B := hS.image_of_continuousOn ((continuousOn_extChartAt c).mono hSc')
  have hBT : B ⊆ (extChartAt I c).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (extChartAt I c).map_source (hSc' hp)
  have hBS : (extChartAt I c).symm '' B = S := (extChartAt I c).symm_image_image_of_subset_source hSc'
  refine ⟨S, N, hS, hSc, fun u ↦ ?_⟩
  obtain ⟨s, hclass, hmem, hval, hfirst⟩ := hseq u
  let f := fun n ↦ MS.C1dT.fn I μ (halfSpaceBasis e) rho δ (s n)
  let r := raw I μ (halfSpaceBasis e) (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)
  let v := fun n ↦ toWeakRaw I μ (halfSpaceBasis e) (s n) -
    cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u
  refine ⟨s, fun n ↦ ⟨(hclass n).1, (hclass n).2.1,
    fun p hp ↦ Or.inl ((hclass n).2.2 hp)⟩, ?_⟩
  have hv (n : ℕ) : read e c z (raw I μ (halfSpaceBasis e) (v n)).1 =
      fun x ↦ read e c z (f n) x - read e c z r.1 x := by
    change read e c z (f n - r.1) = _
    exact read_sub e c z _ _
  have hg (n : ℕ) (i : Fin 2) : readFirst e c z (raw I μ (halfSpaceBasis e) (v n)).2 i =
      fun x ↦ readFirst e c z (mvfderiv I (f n)) i x - readFirst e c z r.2 i x := by
    change readFirst e c z (mvfderiv I (f n) - r.2) i = _
    exact readFirst_sub e c z _ _ i
  apply tendsto_norm_zero_of_plane_limits e μ c hrho hpos hB hBT z hz (u := v)
  · intro n p hp
    rw [hBS] at hp
    have hp₀ : p ∉ S₀ := fun h ↦ hp (Or.inl h)
    have hp₁ : p ∉ S₁ := fun h ↦ hp (Or.inr h)
    have hn : p ∉ tsupport (f n) := fun h ↦ hp₀ ((hclass n).2.2 h)
    have hf0 : f n p = 0 := image_eq_zero_of_notMem_tsupport hn
    have he : f n =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hmf : mfderiv I 𝓘(ℝ, ℝ) (f n) p = 0 := by
      rw [he.mfderiv_eq]
      rw [show mfderiv I 𝓘(ℝ, ℝ) (fun _ : M ↦ (0 : ℝ)) p = 0 from mfderiv_const,
        ContinuousLinearMap.comp_zero]
    have hd0 : mvfderiv I (f n) p = 0 := by
      change (NormedSpace.fromTangentSpace (f n p)).toContinuousLinearMap ∘L
        mfderiv I 𝓘(ℝ, ℝ) (f n) p = 0
      rw [hmf]
      exact ContinuousLinearMap.comp_zero _
    have hc0 := hcut u p hp₁
    have hcval : r.1 p = 0 := congrArg Prod.fst hc0
    have hcgrad : r.2 p = 0 := congrArg Prod.snd hc0
    change (f n p - r.1 p, mvfderiv I (f n) p - r.2 p) = (0, 0)
    rw [hf0, hd0, hcval, hcgrad, sub_self, sub_self]
  · intro n
    constructor
    · rw [hv n]
      exact (hmem n).1
    · intro i
      rw [hg n i]
      exact (hmem n).2 i
  · change Tendsto (fun n ↦ GenuineWeakW22.weakLpTerm
      (read e c z (raw I μ (halfSpaceBasis e) (v n)).1)
      (volume.restrict HalfSpaceW22Extension.upperHalfPlane)) atTop (𝓝 0)
    simpa only [hv, GenuineWeakW22.weakLpTerm] using hval
  · intro i
    change Tendsto (fun n ↦ GenuineWeakW22.weakLpTerm
      (readFirst e c z (raw I μ (halfSpaceBasis e) (v n)).2 i)
      (volume.restrict HalfSpaceW22Extension.upperHalfPlane)) atTop (𝓝 0)
    simpa only [hg, GenuineWeakW22.weakLpTerm] using hfirst i

include z hz hs in
/-- Every local weak cutoff product lies in the closure of the original
classical inclusion, as a consequence of the constructed physical-norm limit. -/
theorem cutoffRaw_mem_closure
    (u : Carrier ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    SeparationQuotient.mk (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u) ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) := by
  obtain ⟨_, _, _, _, hseq⟩ := exists_approx e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs
  obtain ⟨s, _, hnorm⟩ := hseq u
  have ht : Tendsto (fun n ↦ toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) (s n))
      atTop (𝓝 (SeparationQuotient.mk (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    change Tendsto (fun n ↦ ‖SeparationQuotient.mk (toWeakRaw _ μ (halfSpaceBasis e) (s n)) -
      SeparationQuotient.mk (cutoffRaw e μ c hrho hpos hK hKT ψ hψ hsupport u)‖) atTop (𝓝 0)
    simpa only [← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk] using hnorm
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨s n, rfl⟩)

include z hz hs in
/-- The actual bounded cutoff operator on the entire weak quotient takes
every input into the closure of the original classical inclusion. -/
theorem cutoff_mem_closure
    (x : WeakW12.Space ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e) rho δ) :
    WeakW12Cutoff.cutoff ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
      (FullChartCompactPush.smooth_push _ c hK hKT hsupport hψ)
      (FullChartCompactPush.compact_push _ c hK hKT hsupport) hrho hpos x ∈
      closure (range (toWeak ((𝓡∂ 2).transContinuousLinearEquiv e) μ (halfSpaceBasis e)
        (rho := rho) (δ := δ))) := by
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  exact cutoffRaw_mem_closure e μ c hrho hpos hK hKT ψ hψ hsupport z hz hs u

end SteklovLean.WeakW12LocalSmoothApprox

/-- info: 'SteklovLean.WeakW12LocalSmoothApprox.exists_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalSmoothApprox.exists_approx

/-- info: 'SteklovLean.WeakW12LocalSmoothApprox.cutoffRaw_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalSmoothApprox.cutoffRaw_mem_closure

/-- info: 'SteklovLean.WeakW12LocalSmoothApprox.cutoff_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12LocalSmoothApprox.cutoff_mem_closure
