module

public import SteklovLean.RiemannianFullChartBoundaryGreen
public import SteklovLean.RiemannianCompatibleWeakTraceW12Local
public import SteklovLean.RiemannianFullChartScalarReading
public import SteklovLean.RiemannianPoissonHarmonicGreen

@[expose] public section

/-! # Boundary Green packets for the retained intrinsic Poisson carrier

The harmonic-lift decomposition retains a particular completed intrinsic
Poisson carrier.  This file records that relation as a named predicate and
applies the intrinsic full-chart construction to that same carrier.  Thus the
local `UpperGreenW22Data` is not an unrelated regular representative.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPoissonBoundaryGreenBridge

open GenuineWeakW22 WeakW12Carrier
open BoundaryInteriorAtlas
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianFullChartAffineWeakJet RiemannianFullChartBoundaryDensity
open RiemannianFullChartBoundaryGreen

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev Raw (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) :=
  RiemannianCompatibleWeakW22.CompatibleWeakW22
    (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE (C.fullAtlas (I e))
abbrev X (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) := UniformSpace.Completion (Raw e C hE)

/-- The correction-side local regularity and both Green packets on one
specified radius.  Unlike `HasCorrectionAt`, this predicate does not hide
the radius behind an existential quantifier. -/
def HasCorrectionAtRadius (S : Set M) (rho : M → ℝ)
    (fc : M → ℝ) (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (chart : M) (z0 : E) (radius : ℝ) : Prop :=
  0 < radius ∧
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z0)
    OriginalCenteredFixedHessian.OnBall
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius ∧
    OriginalRobinFixedH2Regularity.FirstTraceOn
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun _ ↦ 0) (T z0) radius ∧
    RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius ∧
    RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
      e chart z0 S rho Gc
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius

/-- The correction-side local regularity and Green data at one fixed full
chart point.  This is the pointwise specialization of
`HasLocalBoundaryGreen`, kept as a reusable target for pairing with the
Poisson packet. -/
def HasCorrectionAt (S : Set M) (rho : M → ℝ)
    (fc : M → ℝ) (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (chart : M) (z0 : E) : Prop :=
  ∃ radius : ℝ, 0 < radius ∧
    let T := AffineHaarWeakTransport.affine
      (FullChartAffineWeakJet.coordinateFrame e)
      (-FullChartAffineWeakJet.coordinateFrame e z0)
    OriginalCenteredFixedHessian.OnBall
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius ∧
    OriginalRobinFixedH2Regularity.FirstTraceOn
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun _ ↦ 0) (T z0) radius ∧
    RiemannianFixedZeroTraceConormal.GreenConormalOn e chart z0
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius ∧
    RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalOn
      e chart z0 S rho Gc
      (fun x ↦ fc ((extChartAt (I e) chart).symm (T.symm x)))
      (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
        (I e) (b e) chart Gc i (T.symm x))
      (T z0) radius

/-- Forgetting the chosen radius recovers the earlier pointwise correction
interface. -/
theorem HasCorrectionAtRadius.to_hasCorrectionAt
    {S : Set M} {rho : M → ℝ} {fc : M → ℝ}
    {Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {chart : M} {z0 : E} {radius : ℝ}
    (h : HasCorrectionAtRadius e S rho fc Gc chart z0 radius) :
    HasCorrectionAt e S rho fc Gc chart z0 := by
  exact ⟨radius, h⟩

/-- A completed intrinsic element is the particular Poisson carrier retained
by a harmonic boundary-Green decomposition. -/
def IsPoissonCarrier
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) : Prop :=
  RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrier
    e C hE S f G u

/-- An identified completed Poisson carrier whose correction packet is
retained on one specified boundary radius.  The raw carrier and correction
fields are the same witnesses used in the value and gradient decomposition. -/
def IsPoissonCarrierAtRadius
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) (chart : M) (z0 : E) (radius : ℝ) : Prop :=
  ∃ (vp : WeakW12Carrier.Carrier
        (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
    (SeparationQuotient.mk vp :
        WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u ∧
    f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
    G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
    RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
      (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
      (fun p ↦ -((show Lp ℝ 2
          (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p)
      (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 ∧
    RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen e S
      (fun p ↦ -((show Lp ℝ 2
          (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p)
      fc Gc ∧
    HasCorrectionAtRadius e S
      (fun p ↦ -((show Lp ℝ 2
          (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
            (fun _ : M ↦ 1) (0 + 2)) from
        RiemannianCompatibleWeakW22.laplacian
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u) : M → ℝ) p)
      fc Gc chart z0 radius

/-- A carrier retaining an exact-radius correction packet also satisfies the
ordinary boundary-Green carrier interface. -/
theorem IsPoissonCarrierAtRadius.to_isPoissonCarrier
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {u : X e C hE} {chart : M} {z0 : E} {radius : ℝ}
    (hfixed : IsPoissonCarrierAtRadius
      e C hE S f G u chart z0 radius) :
    IsPoissonCarrier e C hE S f G u := by
  rcases hfixed with ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal, _hfixed⟩
  exact ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal⟩

/-- The exact-radius carrier produced by the global harmonic Green theorem is
the public Poisson-carrier interface used by the local scalar decomposition.
No representative or radius is chosen again. -/
theorem isPoissonCarrierAtRadius_of_isBoundaryGreenCarrierAtRadius
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {u : X e C hE} {chart : M} {z0 : E} {radius : ℝ}
    (hfixed : RiemannianPoissonHarmonicGreen.IsBoundaryGreenCarrierAtRadius
      e C hE S f G u chart z0 radius) :
    IsPoissonCarrierAtRadius e C hE S f G u chart z0 radius := by
  rcases hfixed with
    ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal, hradius,
      hfixedCarrier, hfixedGreen, _hfixedCutoffs⟩
  refine ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal, ?_⟩
  refine ⟨hradius, ?_⟩
  dsimp only [RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt] at hfixedCarrier
  exact ⟨hfixedCarrier.1, hfixedCarrier.2,
    hfixedGreen.1, hfixedGreen.2⟩

/-- The retained decomposition supplies an actual, identified Poisson
carrier rather than only an abstract existence statement about local data. -/
theorem exists_poissonCarrier
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (h : RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
      e C hE S f G) :
    ∃ u : X e C hE, IsPoissonCarrier e C hE S f G u := by
  rcases h with ⟨u, vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal⟩
  exact ⟨u, vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal⟩

/-- At every boundary point in a chosen full chart, the exact Poisson carrier
retained by the harmonic decomposition has a genuine local
`UpperGreenW22Data` packet in the standard coordinate half-plane. -/
theorem exists_poisson_boundary_green
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (h : RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
      e C hE S f G)
    (n : ℕ) (z : E)
    (hzT : z ∈ (extChartAt (I e) (C.centres n)).target)
    (hz : z ∈ frontier (range (I e))) :
    ∃ (u : X e C hE)
      (K : Set E) (psi : E → ℝ) (hK : IsCompact K)
      (hKT : K ⊆ (extChartAt (I e) (C.centres n)).target)
      (hpsi : ContDiff ℝ ∞ psi),
      IsPoissonCarrier e C hE S f G u ∧
      HasCompactSupport psi ∧ psi =ᶠ[nhds z] 1 ∧
      tsupport psi ∩ range (I e) ⊆ K ∧
      tsupport psi ∩ interior (range (I e)) ⊆ interior K ∧
      let v := coordinateJet e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n hK hKT psi hpsi z u
      Nonempty (UpperGreenW22Data
        (coordinateValue e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) n (K := K) psi z u)
        (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j)) := by
  obtain ⟨u, hu⟩ := exists_poissonCarrier e C hE S f G h
  obtain ⟨K, psi, hK, hKT, hpsi, hcs, hone, hsr, hs, hgreen⟩ :=
    RiemannianFullChartBoundaryGreen.exists_boundary_green
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n z hz hzT
  exact ⟨u, K, psi, hK, hKT, hpsi, hu, hcs, hone, hsr, hs, hgreen u⟩

/-- One object retaining the identified Poisson carrier, the correction
decomposition attached to it, and the actual boundary Green packet built from
that carrier in a fixed chart. -/
structure PairedBoundaryGreen
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (n : ℕ) (z : E) where
  u : X e C hE
  K : Set E
  psi : E → ℝ
  K_compact : IsCompact K
  K_target : K ⊆ (extChartAt (I e) (C.centres n)).target
  psi_smooth : ContDiff ℝ ∞ psi
  identified : IsPoissonCarrier e C hE S f G u
  psi_compact : HasCompactSupport psi
  psi_one : psi =ᶠ[nhds z] 1
  support_range : tsupport psi ∩ range (I e) ⊆ K
  support_interior :
    tsupport psi ∩ interior (range (I e)) ⊆ interior K
  z_frontier : z ∈ frontier (range (I e))
  poissonGreen :
    let v := coordinateJet e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n K_compact K_target
        psi psi_smooth z u
    UpperGreenW22Data
      (coordinateValue e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n
          (K := K) psi z u)
      (fun i ↦ v.2.1 i) (fun i j ↦ v.2.2 i j)
  poissonGreen_canonical :
    poissonGreen =
      RiemannianFullChartBoundaryGreen.coordinateGreen
        e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) n K_compact K_target
            psi psi_smooth z u support_interior z_frontier

/-- The decomposition and the locally constructed Poisson packet can be
chosen simultaneously at every boundary chart point. -/
theorem exists_paired_boundary_green
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (h : RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
      e C hE S f G)
    (n : ℕ) (z : E)
    (hzT : z ∈ (extChartAt (I e) (C.centres n)).target)
    (hz : z ∈ frontier (range (I e))) :
    Nonempty (PairedBoundaryGreen e C hE S f G n z) := by
  obtain ⟨u, K, psi, hK, hKT, hpsi, hu, hcs, hone, hsr, hs, _hgreen⟩ :=
    exists_poisson_boundary_green e C hE S f G h n z hzT hz
  let Q := RiemannianFullChartBoundaryGreen.coordinateGreen
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n hK hKT
        psi hpsi z u hs hz
  exact ⟨⟨u, K, psi, hK, hKT, hpsi, hu, hcs, hone, hsr, hs, hz, Q, rfl⟩⟩

/-- Build the paired local Green packet from a prescribed identified carrier.
The returned structure retains that carrier by literal equality, which is
needed when an exact correction radius has already been attached to it. -/
theorem exists_paired_boundary_green_of_carrier
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) (hu : IsPoissonCarrier e C hE S f G u)
    (n : ℕ) (z : E)
    (hzT : z ∈ (extChartAt (I e) (C.centres n)).target)
    (hz : z ∈ frontier (range (I e))) :
    ∃ D : PairedBoundaryGreen e C hE S f G n z, D.u = u := by
  obtain ⟨K, psi, hK, hKT, hpsi, hcs, hone, hsr, hs, _hgreen⟩ :=
    RiemannianFullChartBoundaryGreen.exists_boundary_green
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n z hz hzT
  let Q := RiemannianFullChartBoundaryGreen.coordinateGreen
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n hK hKT
        psi hpsi z u hs hz
  exact ⟨⟨u, K, psi, hK, hKT, hpsi, hu, hcs, hone, hsr, hs, hz, Q, rfl⟩, rfl⟩

/-- Build a patch Green packet from a prescribed identified Poisson carrier. -/
theorem exists_paired_boundary_green_of_patch_of_carrier
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (u : X e C hE) (hu : IsPoissonCarrier e C hE S f G u)
    (P : FullChartFiniteBoundaryCover.Patch (I e) C) :
    ∃ D : PairedBoundaryGreen e C hE S f G P.chartIndex P.modelPoint,
      D.u = u ∧ D.K = P.buffer ∧ D.psi = P.cutoff := by
  have hone : P.cutoff =ᶠ[nhds P.modelPoint] 1 := by
    simpa only [FullChartFiniteBoundaryCover.Patch.modelPoint] using
      P.cutoff_one_on_core P.anchor.val
        (P.region_subset_core P.anchor_mem_region)
  let Q := RiemannianFullChartBoundaryGreen.coordinateGreen
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) P.chartIndex
        P.compact_buffer P.buffer_subset_target P.cutoff P.smooth_cutoff
          P.modelPoint u P.support_interior P.modelPoint_mem_frontier
  refine ⟨{
    u := u
    K := P.buffer
    psi := P.cutoff
    K_compact := P.compact_buffer
    K_target := P.buffer_subset_target
    psi_smooth := P.smooth_cutoff
    identified := hu
    psi_compact := P.compact_cutoff
    psi_one := hone
    support_range := P.support_range
    support_interior := P.support_interior
    z_frontier := P.modelPoint_mem_frontier
    poissonGreen := Q
    poissonGreen_canonical := rfl
  }, rfl, rfl, rfl⟩

/-- A geometric patch already contains exactly the compact buffer and smooth
cutoff needed by the intrinsic boundary-Green construction. Choosing the
paired packet from those data retains literal equality with the weak patch
trace used by the global boundary theory. -/
theorem exists_paired_boundary_green_of_patch
    (C : CountableChartCover (M := M) (I e))
    (hE : Module.finrank ℝ E = 2) (S : Set M)
    (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
    (h : RiemannianPoissonHarmonicGreen.HasBoundaryGreenDecomposition
      e C hE S f G)
    (P : FullChartFiniteBoundaryCover.Patch (I e) C) :
    ∃ D : PairedBoundaryGreen e C hE S f G P.chartIndex P.modelPoint,
      D.K = P.buffer ∧ D.psi = P.cutoff := by
  obtain ⟨u, hu⟩ := exists_poissonCarrier e C hE S f G h
  obtain ⟨D, _hu, hK, hpsi⟩ :=
    exists_paired_boundary_green_of_patch_of_carrier
      e C hE S f G u hu P
  exact ⟨D, hK, hpsi⟩

/-- The value trace stored in a paired Poisson packet is the canonical local
weak `W¹,²` trace of the very same completed intrinsic carrier.  In
particular, no arbitrary `Nonempty` witness or unrelated Green packet remains
at this interface. -/
theorem PairedBoundaryGreen.poissonGreen_valueTrace_ae
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z) :
    D.poissonGreen.valueTrace =ᵐ[volume]
      (WeakW12LocalBoundaryTrace.separatedTrace
        e (b e).addHaar (C.centres n) continuous_const
          (fun _ ↦ zero_lt_one) D.K_compact D.K_target
            D.psi D.psi_smooth z D.support_interior D.z_frontier
          (RiemannianCompatibleWeakToW12.toWeak
            (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) D.u) : ℝ → ℝ) := by
  rw [D.poissonGreen_canonical]
  exact RiemannianCompatibleWeakTraceW12Local.coordinateGreen_valueTrace_ae
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
        D.psi D.psi_smooth z D.support_interior D.z_frontier D.u

/-- The paired object retains the global regular correction fields and their
local Green construction, tied to the same Poisson carrier used by its
`poissonGreen` field. -/
theorem PairedBoundaryGreen.exists_correction_fields
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
        (fc : M → ℝ)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (SeparationQuotient.mk vp :
          WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) D.u ∧
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
      RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
        e S
          (fun p ↦ -((show Lp ℝ 2
              (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
                (fun _ : M ↦ 1) (0 + 2)) from
            RiemannianCompatibleWeakW22.laplacian
              (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) D.u) : M → ℝ) p)
          fc Gc :=
  by
    obtain ⟨vp, fc, Gc, hvp, hf, hG, _hpoisson, hlocal⟩ := D.identified
    exact ⟨vp, fc, Gc, hvp, hf, hG, hlocal⟩

/-- Equality of a raw first-order carrier with the forgotten completed
intrinsic carrier identifies its raw scalar with the canonical completed
`L²` scalar. -/
theorem scalar_ae_of_mk_eq_toWeak
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2}
    (u : X e C hE)
    (vp : WeakW12Carrier.Carrier
      (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
    (hvp : (SeparationQuotient.mk vp :
        WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
      RiemannianCompatibleWeakToW12.toWeak
        (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u) :
    (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 =ᵐ[
        MS.mu0 (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0]
      ((show Lp ℝ 2
          (MS.mu0 (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) from
        RiemannianCompatibleWeakToW12.valueToW02
          (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u) : M → ℝ) := by
  have hclass := congrArg
    (WeakW12.scalar (I e) (b e).addHaar (b e)) hvp
  change
    (WeakW12Carrier.data (I e) (b e).addHaar (b e) vp).value_mem.toLp _ =
      RiemannianCompatibleWeakToW12.valueToW02
        (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
          continuous_const (fun _ ↦ zero_lt_one) u at hclass
  rw [← hclass]
  exact (WeakW12Carrier.data (I e) (b e).addHaar (b e) vp).value_mem.coeFn_toLp.symm

/-- The representative retained by the correction decomposition has exactly
the canonical scalar `L²` reading of the paired completed Poisson carrier.
This removes a representative-choice seam before the two local Green packets
are compared. -/
theorem PairedBoundaryGreen.exists_correction_fields_with_scalar_ae
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
        (fc : M → ℝ)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 =ᵐ[
          MS.mu0 (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0]
        ((show Lp ℝ 2
            (MS.mu0 (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) from
          RiemannianCompatibleWeakToW12.valueToW02
            (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) D.u) : M → ℝ) ∧
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
      RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
        e S
          (fun p ↦ -((show Lp ℝ 2
              (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
                (fun _ : M ↦ 1) (0 + 2)) from
            RiemannianCompatibleWeakW22.laplacian
              (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
                (C.fullAtlas (I e)) D.u) : M → ℝ) p)
          fc Gc := by
  obtain ⟨vp, fc, Gc, hvp, hf, hG, hlocal⟩ := D.exists_correction_fields
  refine ⟨vp, fc, Gc, ?_, hf, hG, hlocal⟩
  exact scalar_ae_of_mk_eq_toWeak e D.u vp hvp

/-- At the same chart and boundary point as `poissonGreen`, the paired
object supplies the actual correction-side fixed-Hessian and sourced Green
packet.  The carrier and correction equations remain in the conclusion. -/
theorem PairedBoundaryGreen.exists_correction_at
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) (C.centres n)).target) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
        (fc : M → ℝ)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (SeparationQuotient.mk vp :
          WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) D.u ∧
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 ∧
      HasCorrectionAt e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        fc Gc (C.centres n) z := by
  obtain ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal⟩ := D.identified
  exact ⟨vp, fc, Gc, hvp, hf, hG, hpoisson,
    hlocal (C.centres n) z hz hzT⟩

/-- In the same centered chart as the intrinsic Poisson Green packet, its
value minus the cutoff correction is exactly the cutoff of the original
harmonic scalar almost everywhere.  The correction data in the conclusion
uses the very same `fc` and `Gc`, so this is a genuine pairing rather than two
unrelated existence statements. -/
theorem PairedBoundaryGreen.exists_local_scalar_decomposition
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z)
    (hz : z ∈ frontier (range (I e)))
    (hzT : z ∈ (extChartAt (I e) (C.centres n)).target) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
        (fc : M → ℝ)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (SeparationQuotient.mk vp :
          WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) D.u ∧
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 ∧
      HasCorrectionAt e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        fc Gc (C.centres n) z ∧
      RiemannianFullChartBoundaryDensity.coordinateValue
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n
              (K := D.K) D.psi z D.u =ᵐ[volume.restrict upperHalfPlane]
        RiemannianFullChartScalarReading.scalar e C n D.psi z
          (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 ∧
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
              D.psi D.psi_smooth z D.u).2.1 i : CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (b e).addHaar (C.centres n) continuous_const
                (fun _ ↦ zero_lt_one) D.K_compact D.K_target
                  D.psi D.psi_smooth z i vp : CoordinatePlane → ℝ)) ∧
      (fun q ↦
        RiemannianFullChartBoundaryDensity.coordinateValue
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) n
                (K := D.K) D.psi z D.u q -
          RiemannianFullChartScalarReading.scalar e C n D.psi z fc q)
        =ᵐ[volume.restrict upperHalfPlane]
          RiemannianFullChartScalarReading.scalar e C n D.psi z f := by
  obtain ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hlocal⟩ := D.identified
  have hcorr := hlocal (C.centres n) z hz hzT
  have hraw := scalar_ae_of_mk_eq_toWeak e D.u vp hvp
  have hcoord := RiemannianFullChartScalarReading.coordinateValue_ae_scalar
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
        D.psi D.psi_smooth z D.u
          (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1
            hraw.symm D.support_interior hz
  have hfirst (i : Fin 2) :=
    RiemannianFullChartScalarReading.coordinateFirst_ae_carrier
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
          D.psi D.psi_smooth z D.u vp hraw.symm D.support_range
            D.support_interior hz i
  refine ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hcorr, hcoord, hfirst, ?_⟩
  filter_upwards [hcoord] with q hq
  rw [hq]
  simp only [RiemannianFullChartScalarReading.scalar]
  have hfp := congrFun hf
    ((extChartAt (I e) (C.centres n)).symm
      ((AffineHaarWeakTransport.affine
        (RiemannianFullChartAffineWeakJet.coordinateFrame e)
        (-RiemannianFullChartAffineWeakJet.coordinateFrame e z)).symm q))
  simp only [Pi.sub_apply] at hfp
  rw [hfp]
  ring


/-- An exact-radius carrier supplies the same scalar and first-order reading
identifications as the ordinary paired decomposition while retaining the
prescribed correction radius literally in the result. -/
theorem PairedBoundaryGreen.exists_local_scalar_decomposition_at_radius
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {n : ℕ} {z : E}
    (D : PairedBoundaryGreen e C hE S f G n z)
    (radius : ℝ)
    (hfixed : IsPoissonCarrierAtRadius
      e C hE S f G D.u (C.centres n) z radius)
    (hz : z ∈ frontier (range (I e))) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0)
        (fc : M → ℝ)
        (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (SeparationQuotient.mk vp :
          WeakW12.Space (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (b e).addHaar (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) D.u ∧
      f = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 - Gc ∧
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (b e).addHaar (b e)) S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).2 ∧
      HasCorrectionAtRadius e S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (b e).addHaar (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (b e).addHaar (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) D.u) : M → ℝ) p)
        fc Gc (C.centres n) z radius ∧
      RiemannianFullChartBoundaryDensity.coordinateValue
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n
              (K := D.K) D.psi z D.u =ᵐ[volume.restrict upperHalfPlane]
        RiemannianFullChartScalarReading.scalar e C n D.psi z
          (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1 ∧
      (∀ i,
        ((RiemannianFullChartAffineWeakJet.coordinateJet
          e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
              D.psi D.psi_smooth z D.u).2.1 i : CoordinatePlane → ℝ)
          =ᵐ[volume.restrict upperHalfPlane]
            (WeakW12BoundaryCoordinates.coordinateFirstClass
              e (b e).addHaar (C.centres n) continuous_const
                (fun _ ↦ zero_lt_one) D.K_compact D.K_target
                  D.psi D.psi_smooth z i vp : CoordinatePlane → ℝ)) ∧
      (fun q ↦
        RiemannianFullChartBoundaryDensity.coordinateValue
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) n
                (K := D.K) D.psi z D.u q -
          RiemannianFullChartScalarReading.scalar e C n D.psi z fc q)
        =ᵐ[volume.restrict upperHalfPlane]
          RiemannianFullChartScalarReading.scalar e C n D.psi z f := by
  obtain ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, _hlocal, hcorr⟩ := hfixed
  have hraw := scalar_ae_of_mk_eq_toWeak e D.u vp hvp
  have hcoord := RiemannianFullChartScalarReading.coordinateValue_ae_scalar
    e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
      continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
        D.psi D.psi_smooth z D.u
          (WeakW12Carrier.raw (I e) (b e).addHaar (b e) vp).1
            hraw.symm D.support_interior hz
  have hfirst (i : Fin 2) :=
    RiemannianFullChartScalarReading.coordinateFirst_ae_carrier
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) n D.K_compact D.K_target
          D.psi D.psi_smooth z D.u vp hraw.symm D.support_range
            D.support_interior hz i
  refine ⟨vp, fc, Gc, hvp, hf, hG, hpoisson, hcorr, hcoord, hfirst, ?_⟩
  filter_upwards [hcoord] with q hq
  rw [hq]
  simp only [RiemannianFullChartScalarReading.scalar]
  have hfp := congrFun hf
    ((extChartAt (I e) (C.centres n)).symm
      ((AffineHaarWeakTransport.affine
        (RiemannianFullChartAffineWeakJet.coordinateFrame e)
        (-RiemannianFullChartAffineWeakJet.coordinateFrame e z)).symm q))
  simp only [Pi.sub_apply] at hfp
  rw [hfp]
  ring

end SteklovLean.RiemannianPoissonBoundaryGreenBridge

/-! ## Axiom audit -/

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_poissonCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_poissonCarrier

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_poisson_boundary_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_poisson_boundary_green

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_carrier

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_patch_of_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_patch_of_carrier

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_patch

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.poissonGreen_valueTrace_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.poissonGreen_valueTrace_ae

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_fields

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_fields_with_scalar_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_fields_with_scalar_ae

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_correction_at

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_local_scalar_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_local_scalar_decomposition

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.IsPoissonCarrierAtRadius.to_isPoissonCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.IsPoissonCarrierAtRadius.to_isPoissonCarrier

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.isPoissonCarrierAtRadius_of_isBoundaryGreenCarrierAtRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.isPoissonCarrierAtRadius_of_isBoundaryGreenCarrierAtRadius

/-- info: 'SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_local_scalar_decomposition_at_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen.exists_local_scalar_decomposition_at_radius
