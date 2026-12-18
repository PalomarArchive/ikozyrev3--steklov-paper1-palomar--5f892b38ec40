module

public import SteklovLean.RiemannianPoissonHarmonicGreen
public import SteklovLean.RiemannianPoissonHarmonicDifferenceGreen
public import SteklovLean.RiemannianPoissonHarmonicRellichUniformMass
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceFluxCutoffSourcedBound
public import SteklovLean.FullChartCompactBufferPlateau
public import SteklovLean.RiemannianPoissonGreenPhysicalRellich

@[expose] public section

/-!
# A finite Rellich cover subordinate to fixed harmonic regularity radii

The intrinsic boundary regularity radius is selected at every boundary
point before a harmonic datum.  Compactness then selects finitely many
small-flux patches whose complete model buffers lie inside those same
radii.  This module records the quantifier order needed by the uniform
Rellich argument.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartBoundaryPartition FiniteCircleSobolevSynthesis
open FullChartPoissonFiniteTrace FullChartAffineWeakJet
open FullChartBoundaryFinitePeetreAssembly
open RiemannianGlobalBoundaryMeasure RiemannianPhysicalSobolevSpace
open RiemannianPoissonHarmonicGreen
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
abbrev mu := (b e).addHaar

/-- Two nested smooth cutoffs selected solely from a geometric patch and a
positive fixed regularity radius.  The outer cutoff is supported in the
radius ball; the inner flux cutoff is additionally supported where the
physical chart is valid. -/
structure FixedPoissonCutoffs
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ) where
  χ : CoordinatePlane → ℝ
  O : Set CoordinatePlane
  χ_smooth : ContDiff ℝ ∞ χ
  χ_compact : HasCompactSupport χ
  χ_support :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    tsupport χ ⊆ Metric.ball (T P.modelPoint) radius
  O_open : IsOpen O
  center_mem_O :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    T P.modelPoint ∈ O
  O_subset_ball :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    O ⊆ Metric.ball (T P.modelPoint) radius
  χ_one : ∀ x ∈ O, χ x = 1
  W : Set CoordinatePlane
  W_open : IsOpen W
  center_mem_W :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    T P.modelPoint ∈ W
  W_subset_O : W ⊆ O
  W_target :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    ∀ x ∈ W ∩ upperHalfPlane,
      T.symm x ∈ (extChartAt (I e) (C.centres P.chartIndex)).target
  a : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  a_smooth : ContDiff ℝ ∞ a
  a_compact : HasCompactSupport a
  a_support : tsupport a ⊆ W
  U_open : IsOpen U
  center_mem_U :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    T P.modelPoint ∈ U
  U_subset_W : U ⊆ W
  a_one : ∀ x ∈ U, a x = 1

/-- A positive fixed radius supplies the nested cutoff geometry before any
Hessian field, source or harmonic datum is chosen. -/
theorem exists_fixedPoissonCutoffs
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ) (hradius : 0 < radius) :
    Nonempty (FixedPoissonCutoffs e C P radius) := by
  let T := AffineHaarWeakTransport.affine
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  let z₀ := T P.modelPoint
  let ball := Metric.ball z₀ radius
  obtain ⟨χ, _Dχ, hχ, hχc, hχs, hχone, _hχrange, _hDχ, _hdχ⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := z₀)) Metric.isOpen_ball
        (singleton_subset_iff.mpr (Metric.mem_ball_self hradius))
  let O := interior {x | χ x = 1} ∩ ball
  have hO : IsOpen O := isOpen_interior.inter Metric.isOpen_ball
  have hz₀O : z₀ ∈ O := ⟨mem_interior_iff_mem_nhds.mpr
    (hχone z₀ (mem_singleton z₀)), Metric.mem_ball_self hradius⟩
  have hOball : O ⊆ ball := inter_subset_right
  have hχO (x : CoordinatePlane) (hx : x ∈ O) : χ x = 1 := by
    have hxset : x ∈ {y : CoordinatePlane | χ y = 1} := interior_subset hx.1
    exact hxset
  obtain ⟨_r, _D, _K, Uc, η, _hr, _hD, _hK, _hconv, _hKT,
    hUc, _hη, _hηc, hηU, hηone, _hηrange, _hd, hchart, _hshift⟩ :=
    BoundaryEnergyCutoffRegion.exists_region e
      (C.centres P.chartIndex) P.modelPoint P.modelPoint_mem_target
        P.modelPoint_mem_frontier
  have hz₀Uc : z₀ ∈ Uc := by
    apply hηU
    apply subset_tsupport η
    exact Function.mem_support.mpr (by rw [hηone.eq_of_nhds]; norm_num)
  let W := O ∩ Uc
  have hW : IsOpen W := hO.inter hUc
  have hz₀W : z₀ ∈ W := ⟨hz₀O, hz₀Uc⟩
  obtain ⟨a, _Da, ha, hac, haW, haone, _harange, _hDa, _hda⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := z₀)) hW
        (singleton_subset_iff.mpr hz₀W)
  let U := interior {x | a x = 1} ∩ W
  have hU : IsOpen U := isOpen_interior.inter hW
  have hz₀U : z₀ ∈ U := ⟨mem_interior_iff_mem_nhds.mpr
    (haone z₀ (mem_singleton z₀)), hz₀W⟩
  have haU (x : CoordinatePlane) (hx : x ∈ U) : a x = 1 := by
    have hxset : x ∈ {y : CoordinatePlane | a y = 1} := interior_subset hx.1
    exact hxset
  exact ⟨{
    χ := χ
    O := O
    χ_smooth := hχ
    χ_compact := hχc
    χ_support := hχs
    O_open := hO
    center_mem_O := hz₀O
    O_subset_ball := hOball
    χ_one := hχO
    W := W
    W_open := hW
    center_mem_W := hz₀W
    W_subset_O := inter_subset_left
    W_target := fun x hx ↦ by
      apply hchart (T.symm x)
      · exact FullChartBoundaryPullbackApprox.uncenter_mem_range
          e P.modelPoint P.modelPoint_mem_frontier hx.2
      · change T (T.symm x) ∈ Uc
        rw [T.apply_symm_apply]
        exact hx.1.2
    a := a
    U := U
    a_smooth := ha
    a_compact := hac
    a_support := haW
    U_open := hU
    center_mem_U := hz₀U
    U_subset_W := inter_subset_right
    a_one := haU }⟩

/-- A finite fixed-radius patch family receives all nested Poisson cutoffs
simultaneously, still before any analytic fields. -/
theorem exists_fixedPoissonCutoffs_family
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (radius : Fin r → ℝ) (hradius : ∀ i, 0 < radius i) :
    Nonempty (∀ i, FixedPoissonCutoffs e C (P i) (radius i)) := by
  exact ⟨fun i ↦ Classical.choice
    (exists_fixedPoissonCutoffs e C (P i) (radius i) (hradius i))⟩

/-- Fixed Poisson cutoffs whose inner unit plateau contains the entire
centered model buffer of the patch.  This stronger form is what lets the
later compact Rellich plateau cover the original physical patch region. -/
structure CoveringPoissonCutoffs
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    extends FixedPoissonCutoffs e C P radius where
  buffer_centered_subset_U :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e P.modelPoint)
    ∀ y ∈ P.buffer, T y ∈ U

/-- If the complete compact patch buffer lies in the fixed regularity ball,
all nested Poisson cutoffs can be chosen with their inner plateau containing
that buffer, still before any analytic datum. -/
theorem exists_coveringPoissonCutoffs
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (hinside :
      let T := AffineHaarWeakTransport.affine
        (coordinateFrame e) (-coordinateFrame e P.modelPoint)
      ∀ y ∈ P.buffer,
        T y ∈ Metric.ball (T P.modelPoint) radius) :
    Nonempty (CoveringPoissonCutoffs e C P radius) := by
  let T := AffineHaarWeakTransport.affine
    (coordinateFrame e) (-coordinateFrame e P.modelPoint)
  let K : Set CoordinatePlane := T '' P.buffer
  have hK : IsCompact K := P.compact_buffer.image T.continuous
  have hKball : K ⊆ Metric.ball (T P.modelPoint) radius := by
    rintro _ ⟨y, hy, rfl⟩
    exact hinside y hy
  obtain ⟨χ, _Dχ, hχ, hχc, hχs, hχone, _hχrange, _hDχ, _hdχ⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK Metric.isOpen_ball hKball
  let O := interior {x | χ x = 1} ∩ Metric.ball (T P.modelPoint) radius
  have hO : IsOpen O := isOpen_interior.inter Metric.isOpen_ball
  have hKO : K ⊆ O := by
    intro q hq
    exact ⟨mem_interior_iff_mem_nhds.mpr (hχone q hq), hKball hq⟩
  have hχO (q : CoordinatePlane) (hq : q ∈ O) : χ q = 1 :=
    by
      have hqset : q ∈ {x | χ x = 1} := interior_subset hq.1
      exact hqset
  obtain ⟨V, hV, hbufferV, hVtarget⟩ :=
    FullChartCompactBufferPlateau.exists_ambient_open_of_compact_subset_target
      (I e) (C.centres P.chartIndex) P.compact_buffer
        P.buffer_subset_target
  let W := O ∩ T.symm ⁻¹' V
  have hW : IsOpen W := hO.inter (hV.preimage T.symm.continuous)
  have hKW : K ⊆ W := by
    rintro q ⟨y, hy, rfl⟩
    refine ⟨hKO ⟨y, hy, rfl⟩, ?_⟩
    change T.symm (T y) ∈ V
    rw [T.symm_apply_apply]
    exact hbufferV hy
  obtain ⟨a, _Da, ha, hac, haW, haone, _harange, _hDa, _hda⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hW hKW
  let U := interior {x | a x = 1} ∩ W
  have hU : IsOpen U := isOpen_interior.inter hW
  have hKU : K ⊆ U := by
    intro q hq
    exact ⟨mem_interior_iff_mem_nhds.mpr (haone q hq), hKW hq⟩
  have hmodelBuffer : P.modelPoint ∈ P.buffer := by
    apply P.model_image_core_subset_buffer
    exact ⟨P.anchor.val,
      P.region_subset_core P.anchor_mem_region, rfl⟩
  have hcenterK : T P.modelPoint ∈ K := ⟨P.modelPoint, hmodelBuffer, rfl⟩
  exact ⟨{
    toFixedPoissonCutoffs := {
      χ := χ
      O := O
      χ_smooth := hχ
      χ_compact := hχc
      χ_support := hχs
      O_open := hO
      center_mem_O := hKO hcenterK
      O_subset_ball := inter_subset_right
      χ_one := hχO
      W := W
      W_open := hW
      center_mem_W := hKW hcenterK
      W_subset_O := inter_subset_left
      W_target := fun x hx ↦ by
        apply hVtarget
        exact ⟨hx.1.2,
          FullChartBoundaryPullbackApprox.uncenter_mem_range
            e P.modelPoint P.modelPoint_mem_frontier hx.2⟩
      a := a
      U := U
      a_smooth := ha
      a_compact := hac
      a_support := haW
      U_open := hU
      center_mem_U := hKU hcenterK
      U_subset_W := inter_subset_right
      a_one := fun x hx ↦ by
        have hxset : x ∈ {y | a y = 1} := interior_subset hx.1
        exact hxset
    }
    buffer_centered_subset_U := fun y hy ↦ hKU ⟨y, hy, rfl⟩
  }⟩

/-- Finite-family version of `exists_coveringPoissonCutoffs`. -/
theorem exists_coveringPoissonCutoffs_family
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (radius : Fin r → ℝ)
    (hinside : ∀ i y, y ∈ (P i).buffer →
      let T := AffineHaarWeakTransport.affine
        (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
      T y ∈ Metric.ball (T (P i).modelPoint) (radius i)) :
    Nonempty (∀ i, CoveringPoissonCutoffs e C (P i) (radius i)) := by
  exact ⟨fun i ↦ Classical.choice
    (exists_coveringPoissonCutoffs e C (P i) (radius i)
      (fun y hy ↦ hinside i y hy))⟩

/-- The remaining cutoff geometry used by the Rellich argument, selected
from a fixed patch and its inner correction plateau before any boundary
datum or harmonic Green packet. -/
structure FixedRellichCutoff
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (F : FixedPoissonCutoffs e C P radius) where
  eta : CoordinatePlane → ℝ
  eta_smooth : ContDiff ℝ ∞ eta
  eta_compact : HasCompactSupport eta
  eta_range : ∀ q, 0 ≤ eta q ∧ eta q ≤ 1 ∧ (eta q)^2 ≤ 1
  eta_support : tsupport eta ⊆ F.U ∩ {q |
    P.cutoff ((RiemannianPoissonHarmonicDifferenceGreen.centeredMap
      e P.modelPoint).symm q) = 1}
  cutoff_eventually_one : ∀ q ∈ tsupport eta,
    P.cutoff =ᶠ[𝓝 ((RiemannianPoissonHarmonicDifferenceGreen.centeredMap
      e P.modelPoint).symm q)] fun _ ↦ 1
  U : Set CoordinatePlane
  U_open : IsOpen U
  center_mem : RiemannianPoissonHarmonicDifferenceGreen.centeredMap
    e P.modelPoint P.modelPoint ∈ U
  U_subset_correction : U ⊆ F.U
  cutoff_one : ∀ q ∈ U,
    P.cutoff ((RiemannianPoissonHarmonicDifferenceGreen.centeredMap
      e P.modelPoint).symm q) = 1
  eta_one : ∀ q ∈ U, eta q = 1
  a : CoordinatePlane → ℝ
  a_smooth : ContDiff ℝ ∞ a
  a_compact : HasCompactSupport a
  a_support : tsupport a ⊆ U
  a_one : a =ᶠ[𝓝
    (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
      e P.modelPoint P.modelPoint)] 1

/-- The first cutoff is one wherever the final Rellich cutoff is locally one.
This records the implication already built into the nested cutoff geometry,
without selecting another neighborhood or another cutoff. -/
theorem FixedRellichCutoff.eta_eventually_one_of_a_eventually_one
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (F : FixedPoissonCutoffs e C P radius)
    (L : FixedRellichCutoff e C P radius F)
    {q : CoordinatePlane} (ha : L.a =ᶠ[𝓝 q] 1) :
    L.eta =ᶠ[𝓝 q] 1 := by
  filter_upwards [ha] with x hx
  apply L.eta_one x
  apply L.a_support
  apply subset_closure
  apply Function.mem_support.mpr
  rw [hx]
  norm_num

omit [CompactSpace M] in
/-- A patch cutoff is one near its model point, so its fixed correction
plateau admits both a common coefficient cutoff and a final compact
Rellich cutoff.  All of this is chosen before analytic data. -/
theorem exists_fixedRellichCutoff
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (F : FixedPoissonCutoffs e C P radius) :
    Nonempty (FixedRellichCutoff e C P radius F) := by
  let T := RiemannianPoissonHarmonicDifferenceGreen.centeredMap
    e P.modelPoint
  have hanchorCore : P.anchor.val ∈ P.core :=
    P.region_subset_core P.anchor_mem_region
  have hcutModel : P.cutoff =ᶠ[𝓝 P.modelPoint] 1 := by
    simpa only [Patch.modelPoint] using
      P.cutoff_one_on_core P.anchor.val hanchorCore
  obtain ⟨R⟩ :=
    RiemannianPoissonCommonBoundaryGreen.exists_common_cutoff
      P.cutoff T P.modelPoint hcutModel F.U F.U_open F.center_mem_U
  obtain ⟨a, _Da, ha, hac, haR, haone, _harange, _hDa, _hda⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff
      (isCompact_singleton (x := T P.modelPoint)) R.U_open
        (singleton_subset_iff.mpr R.center_mem)
  exact ⟨{
    eta := R.eta
    eta_smooth := R.eta_smooth
    eta_compact := R.eta_compact
    eta_range := R.eta_range
    eta_support := R.eta_support
    cutoff_eventually_one := R.psi_eventually_one
    U := R.U
    U_open := R.U_open
    center_mem := R.center_mem
    U_subset_correction := R.U_subset_correction
    cutoff_one := R.psi_one
    eta_one := R.eta_one
    a := a
    a_smooth := ha
    a_compact := hac
    a_support := haR
    a_one := haone _ (mem_singleton _)
  }⟩

/-- Fixed Rellich geometry whose final unit plateau contains the centered
image of the complete compact core of the original boundary patch. -/
structure CoveringRellichCutoff
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (F : CoveringPoissonCutoffs e C P radius)
    extends FixedRellichCutoff e C P radius F.toFixedPoissonCutoffs where
  a_one_on_core : ∀ p ∈ P.core,
    a =ᶠ[𝓝 (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
      e P.modelPoint
        (extChartAt (I e) (C.centres P.chartIndex) p))] 1

omit [CompactSpace M] in
/-- The compact core can be retained through both cutoff stages.  Compactness
turns the pointwise germs of the patch cutoff into one common open plateau;
the covering Poisson cutoff supplies the other open constraint. -/
theorem exists_coveringRellichCutoff
    (C : CountableChartCover (M := M) (I e))
    (P : Patch (I e) C) (radius : ℝ)
    (F : CoveringPoissonCutoffs e C P radius) :
    Nonempty (CoveringRellichCutoff e C P radius F) := by
  let T := RiemannianPoissonHarmonicDifferenceGreen.centeredMap
    e P.modelPoint
  let chart := extChartAt (I e) (C.centres P.chartIndex)
  let K₀ : Set E := chart '' P.core
  have hK₀ : IsCompact K₀ := P.compact_core.image_of_continuousOn
    ((continuousOn_extChartAt (C.centres P.chartIndex)).mono
      P.core_subset_source)
  let K : Set CoordinatePlane := T '' K₀
  have hK : IsCompact K := hK₀.image T.continuous
  let V : Set E := {y | ∀ᶠ z in 𝓝 y, P.cutoff z = 1}
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hK₀V : K₀ ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact P.cutoff_one_on_core p hp
  let W : Set CoordinatePlane :=
    F.U ∩ T.symm ⁻¹' V
  have hW : IsOpen W := F.U_open.inter (hV.preimage T.symm.continuous)
  have hKW : K ⊆ W := by
    rintro _ ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact F.buffer_centered_subset_U _
        (P.model_image_core_subset_buffer ⟨p, hp, rfl⟩)
    · change T.symm (T (chart p)) ∈ V
      rw [T.symm_apply_apply]
      exact hK₀V ⟨p, hp, rfl⟩
  obtain ⟨eta, _Deta, heta, hetac, hetaW, hetaone,
      hetarange, _hDeta, _hdeta⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hW hKW
  let U : Set CoordinatePlane := interior {q | eta q = 1} ∩ W
  have hU : IsOpen U := isOpen_interior.inter hW
  have hKU : K ⊆ U := by
    intro q hq
    exact ⟨mem_interior_iff_mem_nhds.mpr (hetaone q hq), hKW hq⟩
  obtain ⟨a, _Da, ha, hac, haU, haone, _harange, _hDa, _hda⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hU hKU
  have hanchorCore : P.anchor.val ∈ P.core :=
    P.region_subset_core P.anchor_mem_region
  have hcenterK : T P.modelPoint ∈ K := by
    refine ⟨chart P.anchor.val, ⟨P.anchor.val, hanchorCore, rfl⟩, ?_⟩
    simp only [Patch.modelPoint, chart]
  exact ⟨{
    toFixedRellichCutoff := {
      eta := eta
      eta_smooth := heta
      eta_compact := hetac
      eta_range := hetarange
      eta_support := fun q hq ↦ by
        have hqW := hetaW hq
        exact ⟨hqW.1, hqW.2.self_of_nhds⟩
      cutoff_eventually_one := fun q hq ↦ (hetaW hq).2
      U := U
      U_open := hU
      center_mem := hKU hcenterK
      U_subset_correction := fun q hq ↦ hq.2.1
      cutoff_one := fun q hq ↦ hq.2.2.self_of_nhds
      eta_one := fun q hq ↦ by
        have hqset : q ∈ {x | eta x = 1} := interior_subset hq.1
        exact hqset
      a := a
      a_smooth := ha
      a_compact := hac
      a_support := haU
      a_one := haone _ hcenterK
    }
    a_one_on_core := fun p hp ↦
      haone _ ⟨chart p, ⟨p, hp, rfl⟩, rfl⟩
  }⟩

omit [CompactSpace M] in
/-- Finite-family version of `exists_coveringRellichCutoff`. -/
theorem exists_coveringRellichCutoff_family
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (radius : Fin r → ℝ)
    (F : ∀ i, CoveringPoissonCutoffs e C (P i) (radius i)) :
    Nonempty (∀ i, CoveringRellichCutoff e C (P i) (radius i) (F i)) := by
  exact ⟨fun i ↦ Classical.choice
    (exists_coveringRellichCutoff e C (P i) (radius i) (F i))⟩

omit [CompactSpace M] in
/-- A finite fixed-radius patch family receives all common and final Rellich
cutoffs simultaneously, still before the later harmonic data. -/
theorem exists_fixedRellichCutoff_family
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (radius : Fin r → ℝ)
    (F : ∀ i, FixedPoissonCutoffs e C (P i) (radius i)) :
    Nonempty (∀ i, FixedRellichCutoff e C (P i) (radius i) (F i)) := by
  exact ⟨fun i ↦ Classical.choice
    (exists_fixedRellichCutoff e C (P i) (radius i) (F i))⟩

omit [CompactSpace M] in
/-- The coefficient field determined by fixed Rellich geometry is `C¹` on
the half-plane independently of every later Green packet. -/
theorem FixedRellichCutoff.coefficient_regular
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {P : Patch (I e) C} {radius : ℝ}
    {F : FixedPoissonCutoffs e C P radius}
    (L : FixedRellichCutoff e C P radius F) :
    ∀ i j, ContDiffOn ℝ 1
      (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
        e C P.chartIndex P.modelPoint L.eta i j) upperHalfPlane := by
  intro i j
  exact RiemannianRobinGreenLocalization.coefficient_regular
    e (C.centres P.chartIndex) P.modelPoint F.W_open F.W_target
      L.eta L.eta_smooth
        (fun q hq ↦ F.U_subset_W (L.eta_support hq).1) i j

omit [CompactSpace M] in
/-- The sourced commutator constant for the correction packet is selected
from the fixed Poisson coefficient cutoff and the first Rellich cutoff,
before any source or Green jet is supplied. -/
theorem FixedRellichCutoff.exists_uniform_sourcedBound
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {P : Patch (I e) C} {radius : ℝ}
    {F : FixedPoissonCutoffs e C P radius}
    (L : FixedRellichCutoff e C P radius F) :
    ∃ Cₛ : ℝ, 0 ≤ Cₛ ∧
      HalfSpaceFluxCutoffSourcedBound.UniformBound
        (RiemannianRellichSourceNorm.outerCoefficient e C P F.a)
        L.eta Cₛ := by
  have hA : ∀ i j, ContDiffOn ℝ 1
      (RiemannianRellichSourceNorm.outerCoefficient e C P F.a i j)
        upperHalfPlane := by
    intro i j
    exact RiemannianRobinGreenLocalization.coefficient_regular
      e (C.centres P.chartIndex) P.modelPoint F.W_open F.W_target
        F.a F.a_smooth F.a_support i j
  exact HalfSpaceFluxCutoffSourcedBound.exists_uniformBound
    (RiemannianRellichSourceNorm.outerCoefficient e C P F.a)
      hA L.eta L.eta_smooth L.eta_compact (fun x ↦ (L.eta_range x).2.2)

omit [CompactSpace M] in
/-- The final source constant is selected from fixed coefficient and cutoff
geometry.  Any later harmonic packet retaining the same `eta` and plateau
receives a compact localization with exactly that cutoff and constant. -/
theorem FixedRellichCutoff.exists_uniform_compactLocalization
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {P : Patch (I e) C} {radius : ℝ}
    {F : FixedPoissonCutoffs e C P radius}
    (L : FixedRellichCutoff e C P radius F) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
          e C hE S f G P.chartIndex P.modelPoint}
        (data : RiemannianPoissonHarmonicDifferenceGreen.Data
          e C hE S f G P.chartIndex P.modelPoint D),
        data.R.eta = L.eta → data.R.U = L.U →
        ∃ Q : RiemannianPoissonCommonBoundaryGreen.CompactLocalization
          (HalfSpaceGreenLinear.UpperGreenW22Data.sub
            D.poissonGreen data.Qc.Q)
          (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
            e C P.chartIndex P.modelPoint data.R.eta)
          data.R.U
          (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
            e P.modelPoint P.modelPoint),
          Q.a = L.a ∧ Q.C = C₀ := by
  obtain ⟨C₀, hC₀, hlocalize⟩ :=
    RiemannianPoissonCommonBoundaryGreen.exists_uniform_compactLocalization_of_cutoff
      (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
        e C P.chartIndex P.modelPoint L.eta)
      (L.coefficient_regular e) L.a L.a_smooth L.a_compact
  refine ⟨C₀, hC₀, ?_⟩
  intro hE S f G D data heta hU
  have hsourceFree :
      RiemannianPoissonCommonBoundaryGreen.HasSourceFreeGreen
        (HalfSpaceGreenLinear.UpperGreenW22Data.sub
          D.poissonGreen data.Qc.Q)
        (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
          e C P.chartIndex P.modelPoint L.eta) data.R.U := by
    simpa only [heta] using data.sourceFree
  have haU : tsupport L.a ⊆ data.R.U := by
    intro q hq
    rw [hU]
    exact L.a_support hq
  rw [heta]
  exact hlocalize _ hsourceFree haU L.a_one

omit [CompactSpace M] in
/-- The fixed-cutoff capability retained by an exact-radius harmonic carrier
can be instantiated with the cutoffs selected from its patch geometry.  The
returned Poisson Green packet belongs to the very same correction fields
appearing in the harmonic decomposition. -/
theorem IsBoundaryGreenCarrierAtRadius.exists_fixedPoissonGreenData
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {C : CountableChartCover (M := M) (I e)}
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)))}
    {P : Patch (I e) C} {radius : ℝ}
    (h : IsBoundaryGreenCarrierAtRadius e C hE S f G u
      (C.centres P.chartIndex) P.modelPoint radius)
    (F : FixedPoissonCutoffs e C P radius) :
    ∃ (vp : WeakW12Carrier.Carrier
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0)
      (fc : M → ℝ)
      (Gc : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
      (SeparationQuotient.mk vp :
          WeakW12.Space (I e) (mu e) (b e) (fun _ : M ↦ 1) 0) =
        RiemannianCompatibleWeakToW12.toWeak
          (I e) (mu e) (b e) C (fun _ : M ↦ 1) 0 hE
            continuous_const (fun _ ↦ zero_lt_one) u ∧
      f = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).1 - fc ∧
      G = (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 - Gc ∧
      RiemannianPoissonHarmonicGreen.HasPoissonInteriorEquation e
        (Pointwise.riemannianMeasure (I e) (mu e) (b e)) S
        (fun p ↦ -((show Lp ℝ 2
            (MS.mu0 (M := M) (I e) (mu e) (b e)
              (fun _ : M ↦ 1) (0 + 2)) from
          RiemannianCompatibleWeakW22.laplacian
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)) u) : M → ℝ) p)
        (WeakW12Carrier.raw (I e) (mu e) (b e) vp).2 ∧
      let T := AffineHaarWeakTransport.affine
        (coordinateFrame e) (-coordinateFrame e P.modelPoint)
      ∃ D : RiemannianFixedZeroTracePoissonGreen.PoissonGreenConormalData
          e (C.centres P.chartIndex) P.modelPoint S
            (fun p ↦ -((show Lp ℝ 2
                (MS.mu0 (M := M) (I e) (mu e) (b e)
                  (fun _ : M ↦ 1) (0 + 2)) from
              RiemannianCompatibleWeakW22.laplacian
                (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
                  (C.fullAtlas (I e)) u) : M → ℝ) p)
            Gc
            (fun x ↦ fc ((extChartAt (I e)
              (C.centres P.chartIndex)).symm (T.symm x)))
            (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
              (I e) (b e) (C.centres P.chartIndex) Gc i (T.symm x))
            (T P.modelPoint) radius,
        D.χ = F.χ ∧ D.O = F.O ∧ D.a = F.a ∧ D.U = F.U := by
  rcases h with ⟨vp, fc, Gc, hvp, hf, hG, hPoisson, _hlocal,
    _hradius, _hfixed, _hfixedGreen, hcutoffs⟩
  refine ⟨vp, fc, Gc, hvp, hf, hG, hPoisson, ?_⟩
  dsimp only [
    RiemannianEnergyFixedBoundaryCarrierGreen.SupportsFixedPoissonCutoffs]
    at hcutoffs
  exact hcutoffs F.χ F.O F.χ_smooth F.χ_compact F.χ_support
    F.O_open F.center_mem_O F.O_subset_ball F.χ_one
    F.W F.W_open F.center_mem_W F.W_subset_O F.W_target
    F.a F.a_smooth F.a_compact F.a_support
    F.U F.U_open F.center_mem_U F.U_subset_W F.a_one

omit [CompactSpace M] in
/-- A fixed-radius harmonic carrier and the geometric cutoffs of its patch
produce the full source-free harmonic-difference packet without reselecting
the correction cutoff.  The completed carrier and all four cutoff fields are
retained by literal equality. -/
theorem IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData_with_cutoff
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (P : Patch (I e) C)
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (radius : ℝ),
      (h : IsBoundaryGreenCarrierAtRadius e C hE S f G u
        (C.centres P.chartIndex) P.modelPoint radius) →
      (F : FixedPoissonCutoffs e C P radius) →
      (L : FixedRellichCutoff e C P radius F) →
    ∃ (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
          e C hE S f G P.chartIndex P.modelPoint)
      (data : RiemannianPoissonHarmonicDifferenceGreen.Data
        e C hE S f G P.chartIndex P.modelPoint D),
      D.u = u ∧ D.K = P.buffer ∧ D.psi = P.cutoff ∧
        data.radius = radius ∧
        data.Qc.χ = F.χ ∧ data.Qc.O = F.O ∧
        data.Qc.a = F.a ∧ data.Qc.U = F.U ∧
        data.R.eta = L.eta ∧ data.R.U = L.U ∧
        data.chartRegion = F.W := by
  intro instMetric instContinuous instContDiff C hE S hS f G P u radius h F L
  have hordinary : RiemannianPoissonBoundaryGreenBridge.IsPoissonCarrier
      e C hE S f G u := by
    change IsBoundaryGreenCarrier e C hE S f G u
    exact h.to_isBoundaryGreenCarrier
  obtain ⟨D, hDu, hDK, hDpsi⟩ :=
    RiemannianPoissonBoundaryGreenBridge.exists_paired_boundary_green_of_patch_of_carrier
      e C hE S f G u hordinary P
  have hD : IsBoundaryGreenCarrierAtRadius e C hE S f G D.u
      (C.centres P.chartIndex) P.modelPoint radius := by
    rw [hDu]
    exact h
  obtain ⟨vp, fc, Gc, hvp, hvalueDecomp, hfirstDecomp, hphys,
      Qc, hQcχ, hQcO, hQca, hQcU⟩ :=
    IsBoundaryGreenCarrierAtRadius.exists_fixedPoissonGreenData e hD F
  have hraw :=
    RiemannianPoissonBoundaryGreenBridge.scalar_ae_of_mk_eq_toWeak
      e D.u vp hvp
  have hcoord :=
    RiemannianFullChartScalarReading.coordinateValue_ae_scalar
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P.chartIndex
          D.K_compact D.K_target D.psi D.psi_smooth P.modelPoint D.u
            (WeakW12Carrier.raw (I e) (mu e) (b e) vp).1
              hraw.symm D.support_interior P.modelPoint_mem_frontier
  have hfirst (i : Fin 2) :=
    RiemannianFullChartScalarReading.coordinateFirst_ae_carrier
      e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
        continuous_const (fun _ ↦ zero_lt_one) P.chartIndex
          D.K_compact D.K_target D.psi D.psi_smooth P.modelPoint D.u vp
            hraw.symm D.support_range D.support_interior
              P.modelPoint_mem_frontier i
  have hvalue :
      (fun q ↦
        RiemannianFullChartBoundaryDensity.coordinateValue
            e (b e).addHaar C (fun _ : M ↦ 1) 0 hE
              continuous_const (fun _ ↦ zero_lt_one) P.chartIndex
                (K := D.K) D.psi P.modelPoint D.u q -
          RiemannianFullChartScalarReading.scalar
            e C P.chartIndex D.psi P.modelPoint fc q)
        =ᵐ[volume.restrict upperHalfPlane]
          RiemannianFullChartScalarReading.scalar
            e C P.chartIndex D.psi P.modelPoint f := by
    filter_upwards [hcoord] with q hq
    rw [hq]
    simp only [RiemannianFullChartScalarReading.scalar]
    rw [show f _ =
        (WeakW12Carrier.raw (I e) (mu e) (b e) vp).1 _ - fc _ from by
      simpa only [Pi.sub_apply] using congrFun hvalueDecomp _]
    ring
  let R : RiemannianPoissonCommonBoundaryGreen.CommonBoundaryCutoff
      D.psi (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
        e P.modelPoint) P.modelPoint Qc.U := {
    eta := L.eta
    eta_smooth := L.eta_smooth
    eta_compact := L.eta_compact
    eta_range := L.eta_range
    eta_support := fun q hq ↦ by
      have h := L.eta_support hq
      rw [hQcU]
      exact ⟨h.1, by simpa only [hDpsi] using h.2⟩
    psi_eventually_one := fun q hq ↦ by
      simpa only [hDpsi] using L.cutoff_eventually_one q hq
    U := L.U
    U_open := L.U_open
    center_mem := L.center_mem
    U_subset_correction := fun q hq ↦ by
      rw [hQcU]
      exact L.U_subset_correction hq
    psi_one := fun q hq ↦ by
      simpa only [hDpsi] using L.cutoff_one q hq
    eta_one := L.eta_one
  }
  have hRsupport : tsupport R.eta ⊆ F.W := by
    intro q hq
    apply F.U_subset_W
    exact (L.eta_support (by simpa only [R] using hq)).1
  have hRvalid : R.U ⊆ F.W := by
    intro q hq
    apply F.U_subset_W
    exact L.U_subset_correction (by simpa only [R] using hq)
  have hchart : ∀ y ∈ range (I e),
      RiemannianPoissonHarmonicDifferenceGreen.centeredMap
        e P.modelPoint y ∈ F.W →
      y ∈ (extChartAt (I e) (C.centres P.chartIndex)).target := by
    intro y hy hyW
    have hupper := HalfSpaceEnergyLift.center_mem_upper
      e P.modelPoint P.modelPoint_mem_frontier hy
    have htarget := F.W_target
      (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
        e P.modelPoint y) ⟨hyW, hupper⟩
    simpa only [RiemannianPoissonHarmonicDifferenceGreen.centeredMap,
      Homeomorph.symm_apply_apply] using htarget
  obtain ⟨data, hradius, hχ, hO, ha, hU, hReta0, hRU0, hregion⟩ :=
    RiemannianPoissonHarmonicDifferenceGreen.exists_data_of_explicit_correction_and_cutoff
      e metric C hE S hS f G P.chartIndex P.modelPoint
        P.modelPoint_mem_frontier D vp fc Gc hvalueDecomp hfirstDecomp
          hphys hfirst hvalue radius Qc F.W R F.W_open hRsupport
            hRvalid hchart
  have hReta : data.R.eta = L.eta := by
    exact hReta0
  have hRU : data.R.U = L.U := by
    exact hRU0
  exact ⟨D, data, hDu, hDK, hDpsi, hradius, hχ.trans hQcχ, hO.trans hQcO,
    ha.trans hQca, hU.trans hQcU, hReta, hRU, hregion⟩

omit [CompactSpace M] in
/-- The fixed-cutoff harmonic packet without exposing the additionally
retained common and final Rellich cutoffs. -/
theorem IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (hE : Module.finrank ℝ E = 2) (S : Set M), IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (P : Patch (I e) C)
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e))))
      (radius : ℝ),
      IsBoundaryGreenCarrierAtRadius e C hE S f G u
          (C.centres P.chartIndex) P.modelPoint radius →
      ∀ F : FixedPoissonCutoffs e C P radius,
    ∃ (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
          e C hE S f G P.chartIndex P.modelPoint)
      (data : RiemannianPoissonHarmonicDifferenceGreen.Data
        e C hE S f G P.chartIndex P.modelPoint D),
      D.u = u ∧ D.K = P.buffer ∧ D.psi = P.cutoff ∧
        data.radius = radius ∧
        data.Qc.χ = F.χ ∧ data.Qc.O = F.O ∧
        data.Qc.a = F.a ∧ data.Qc.U = F.U := by
  intro instMetric instContinuous instContDiff C hE S hS f G P u radius h F
  obtain ⟨L⟩ := exists_fixedRellichCutoff e C P radius F
  obtain ⟨D, data, hDu, hDK, hDpsi, hradius, hχ, hO, ha, hU,
      _hReta, _hRU, _hregion⟩ :=
    IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData_with_cutoff
      e metric C hE S hS f G P u radius h F L
  exact ⟨D, data, hDu, hDK, hDpsi, hradius, hχ, hO, ha, hU⟩

omit [CompactSpace M] in
/-- For one fixed-radius patch, every coefficient cutoff, final compact
cutoff, and source constant is selected before the boundary datum.  A later
exact-radius harmonic carrier receives the corresponding harmonic Green
packet and a compact localization with those literal choices. -/
theorem FixedRellichCutoff.exists_uniform_fixedHarmonicLocalization
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (P : Patch (I e) C) (radius : ℝ)
      (F : FixedPoissonCutoffs e C P radius)
      (L : FixedRellichCutoff e C P radius F),
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}, IsCompact S →
      ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (u : UniformSpace.Completion
          (RiemannianCompatibleWeakW22.CompatibleWeakW22
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)))),
        IsBoundaryGreenCarrierAtRadius e C hE S f G u
            (C.centres P.chartIndex) P.modelPoint radius →
        ∃ (D : RiemannianPoissonBoundaryGreenBridge.PairedBoundaryGreen
              e C hE S f G P.chartIndex P.modelPoint)
          (data : RiemannianPoissonHarmonicDifferenceGreen.Data
            e C hE S f G P.chartIndex P.modelPoint D)
          (Q : RiemannianPoissonCommonBoundaryGreen.CompactLocalization
            (HalfSpaceGreenLinear.UpperGreenW22Data.sub
              D.poissonGreen data.Qc.Q)
            (RiemannianPoissonHarmonicDifferenceGreen.fluxCoefficient
              e C P.chartIndex P.modelPoint data.R.eta)
            data.R.U
            (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
              e P.modelPoint P.modelPoint)),
          D.u = u ∧ D.K = P.buffer ∧ D.psi = P.cutoff ∧
          data.radius = radius ∧
          data.Qc.χ = F.χ ∧ data.Qc.O = F.O ∧
          data.Qc.a = F.a ∧ data.Qc.U = F.U ∧
          data.R.eta = L.eta ∧ data.R.U = L.U ∧
          data.chartRegion = F.W ∧ Q.a = L.a ∧ Q.C = C₀ := by
  intro instMetric instContinuous instContDiff C P radius F L
  obtain ⟨C₀, hC₀, hlocalize⟩ :=
    L.exists_uniform_compactLocalization e
  refine ⟨C₀, hC₀, ?_⟩
  intro hE S hS f G u h
  obtain ⟨D, data, hDu, hDK, hDpsi, hradius, hχ, hO, ha, hU,
      hReta, hRU, hregion⟩ :=
    IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData_with_cutoff
      e metric C hE S hS f G P u radius h F L
  obtain ⟨Q, hQa, hQC⟩ := hlocalize data hReta hRU
  exact ⟨D, data, Q, hDu, hDK, hDpsi, hradius, hχ, hO, ha, hU,
    hReta, hRU, hregion, hQa, hQC⟩

omit [CompactSpace M] in
/-- Package the fixed harmonic localization in the existing Rellich patch
interface.  Thus every downstream estimate written for `LocalizedData`
can use a cutoff and source constant chosen before the harmonic datum. -/
theorem FixedRellichCutoff.exists_uniform_localizedData
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e))
      (P : Patch (I e) C) (err radius : ℝ)
      (F : FixedPoissonCutoffs e C P radius)
      (L : FixedRellichCutoff e C P radius F),
      (∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1) → 0 ≤ err →
      (∀ y ∈ P.buffer, ∀ i j : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
            e C P y i j -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
            e C P i j‖ ≤ err) →
      WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
        (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
          (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
            e C P) * err) ≤ 1 / 2 →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {hE : Module.finrank ℝ E = 2} {S : Set M}, IsCompact S →
      ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (u : UniformSpace.Completion
          (RiemannianCompatibleWeakW22.CompatibleWeakW22
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)))),
        IsBoundaryGreenCarrierAtRadius e C hE S f G u
            (C.centres P.chartIndex) P.modelPoint radius →
        ∃ LD : RiemannianPoissonHarmonicRellichPatch.LocalizedData
            e C hE S f G P.anchor.val,
          LD.base.P = P ∧ LD.base.err = err ∧ LD.base.paired.u = u ∧
            LD.localization.a = L.a ∧ LD.localization.C = C₀ := by
  intro instMetric instContinuous instContDiff C P err radius F L
    hcut herr hclose hsmall
  obtain ⟨C₀, hC₀, hbuild⟩ :=
    L.exists_uniform_fixedHarmonicLocalization e metric C P radius F
  refine ⟨C₀, hC₀, ?_⟩
  intro hE S hS f G u h
  obtain ⟨D, data, Q, hDu, hDK, hDpsi, _hradius, _hχ, _hO, _ha,
      _hU, _hReta, hRU, _hregion, hQa, hQC⟩ :=
    hbuild hS f G u h
  let base : RiemannianPoissonHarmonicRellichPatch.Data
      e C hE S f G P.anchor.val := {
    P := P
    err := err
    anchor := rfl
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    paired := D
    paired_buffer := hDK
    paired_cutoff := hDpsi
    harmonic := data
  }
  let LD : RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G P.anchor.val := {
    base := base
    V := data.R.U
    V_open := data.R.U_open
    center_mem := data.R.center_mem
    V_subset_harmonic := Subset.rfl
    patch_one := fun q hq ↦ by
      apply L.cutoff_one q
      rw [← hRU]
      exact hq
    localization := Q
  }
  exact ⟨LD, rfl, rfl, hDu, hQa, hQC⟩

omit [CompactSpace M] in
/-- Simultaneous finite-family form of the fixed `LocalizedData`
construction.  The complete vector of source constants is chosen before
any member of the later harmonic-data family. -/
theorem exists_uniform_localizedData_family
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (C : CountableChartCover (M := M) (I e)) {r : ℕ}
      (P : Fin r → Patch (I e) C) (err radius : Fin r → ℝ)
      (F : ∀ i, FixedPoissonCutoffs e C (P i) (radius i))
      (L : ∀ i, FixedRellichCutoff e C (P i) (radius i) (F i)),
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) →
      (∀ i, 0 ≤ err i) →
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
            e C (P i) y k l -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
            e C (P i) k l‖ ≤ err i) →
      (∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
              e C (P i)) * err i) ≤ 1 / 2) →
    ∃ C₀ : Fin r → ℝ, (∀ i, 0 ≤ C₀ i) ∧
      ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}, IsCompact S →
      ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
        (u : UniformSpace.Completion
          (RiemannianCompatibleWeakW22.CompatibleWeakW22
            (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
              (C.fullAtlas (I e)))),
        IsBoundaryGreenCarrierAtRadius e C hE S f G u
            (C.centres (P i).chartIndex) (P i).modelPoint (radius i) →
        ∃ LD : RiemannianPoissonHarmonicRellichPatch.LocalizedData
            e C hE S f G (P i).anchor.val,
          LD.base.P = P i ∧ LD.base.err = err i ∧
          LD.base.paired.u = u ∧ LD.localization.a = (L i).a ∧
          LD.localization.C = C₀ i := by
  intro instMetric instContinuous instContDiff C r P err radius F L
    hcut herr hclose hsmall
  choose C₀ hC₀ hbuild using fun i ↦
    (L i).exists_uniform_localizedData e metric C (P i) (err i)
      (radius i) (F i) (hcut i) (herr i) (hclose i) (hsmall i)
  exact ⟨C₀, hC₀, hbuild⟩

/-- A family of boundary radii selected before the source supports the
canonical energy solution of every global `L²` load.  The returned physical
representative reads the prescribed energy element itself, has its exact
gradient norm, and is regular on all retained half-balls. -/
def SupportsUniformEnergyFixedBoundaryFamily
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (chart : κ → M) (z : κ → E) (radius : κ → ℝ) : Prop :=
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let _ : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  let _ : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  ∃ Tread : ∀ K : {K : Set M // IsCompact K},
      DirichletEnergyCompletion.Space (I e) dA →L[ℝ]
        Lp ℝ 2 (dA.restrict K.val),
    (∀ K (q : DirichletEnergySeminorm.Test (I e) dA),
      Tread K (q : DirichletEnergyCompletion.Space (I e) dA) =
        EnergyTestLocalL2.reading (I e) dA K.val K.property q) ∧
  ∀ (load : M → ℝ), MemLp load 2 (dA.restrict Set.univ) →
    ∀ energy : DirichletEnergyCompletion.Space (I e) dA,
      (∀ q : DirichletEnergySeminorm.Test (I e) dA,
        inner ℝ energy (q : DirichletEnergyCompletion.Space (I e) dA) =
          ∫ p in Set.univ, load p *
            DirichletEnergySeminorm.fn (I e) dA q p ∂dA) →
      ∃ (f : M → ℝ)
        (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ),
        (∀ K : {K : Set M // IsCompact K},
          f =ᵐ[dA.restrict K.val] (Tread K energy : M → ℝ) ∧
            MemLp f 2 (dA.restrict K.val)) ∧
        WeakFirstChartSemantics.HasWeakDifferential
          (I e) (mu e) (b e) f G ∧
        (∀ q : DirichletEnergySeminorm.Test (I e) dA,
          Integrable (fun p ↦ G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p)) dA ∧
          (∫ p, G p (ContGrad.grad (I e)
            (DirichletEnergySeminorm.fn (I e) dA q) p) ∂dA) =
              ∫ p in Set.univ, load p *
                DirichletEnergySeminorm.fn (I e) dA q p ∂dA) ∧
        RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
          e Set.univ load f G ∧
        MemLp (fun p ↦ ‖G p‖) 2 dA ∧
        ‖energy‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂dA ∧
        ∀ i, RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt
          e (chart i) (z i) f G (radius i)

/-- Intrinsic fixed-boundary regularity supplies the preceding capability
with one positive radius family independent of the load and energy. -/
theorem exists_supportsUniformEnergyFixedBoundaryFamily
    {κ : Type*}
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    (chart : κ → M) (z : κ → E)
    (hz : ∀ i, z i ∈ frontier (range (I e)))
    (hzT : ∀ i, z i ∈ (extChartAt (I e) (chart i)).target) :
    ∃ radius : κ → ℝ, (∀ i, 0 < radius i) ∧
      SupportsUniformEnergyFixedBoundaryFamily
        e metric C hb chart z radius := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  obtain ⟨radius, hradius, hfamily⟩ :=
    RiemannianEnergyCarrierPoisson.exists_carrier_at_fixed_boundary_family
      e metric C hb hcomponent chart z hz hzT
  let Kload : {K : Set M // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨Tfixed, _w₀, _f₀, _G₀, _A₀, _Catlas₀, _u₀, hTfixed,
      _hread₀, _hpair₀, _hunique₀, _hphysical₀, _hboundary₀, _hdiff₀,
      _hG₀, _hnorm₀, _hcarrier₀, _hfixed₀⟩ :=
    hfamily Kload (fun _ ↦ 0) (by exact MemLp.zero) hM
  refine ⟨radius, hradius, Tfixed, hTfixed, ?_⟩
  intro load hload energy henergy
  obtain ⟨Tlocal, w, f, G, A, Catlas, u, hTlocal, hread, hpair,
      hunique, hphysical, hboundary, hdiff, hG, hnorm, _hcarrier,
      hfixed⟩ := hfamily Kload load (by simpa only [Kload] using hload) hM
  have hTop (K : {K : Set M // IsCompact K}) : Tfixed K = Tlocal K := by
    have hfun : (fun x : DirichletEnergyCompletion.Space (I e) dA ↦ Tfixed K x) =
        (fun x ↦ Tlocal K x) := by
      apply (DirichletEnergyCompletion.dense_tests (I e) dA).equalizer
        (Tfixed K).continuous (Tlocal K).continuous
      funext q
      exact (hTfixed K q).trans (hTlocal K q).symm
    exact ContinuousLinearMap.ext fun x ↦ congrFun hfun x
  have heq : energy = w := by
    apply hunique energy
    intro q
    simpa only [Kload] using henergy q
  have hlocal : RiemannianPoissonLimitGlobalGreen.HasLocalBoundaryGreen
      e Set.univ load f G := by
    intro chart' z' hz' hzT'
    obtain ⟨r', hr', hH2, htrace⟩ := hboundary chart' z' hz' hzT'
    refine ⟨r', hr', hH2, htrace, ?_⟩
    have hcenter :
        (AffineHaarWeakTransport.affine
          (FullChartAffineWeakJet.coordinateFrame e)
          (-FullChartAffineWeakJet.coordinateFrame e z')) z' = 0 := by
      simp [AffineHaarWeakTransport.affine_apply]
    have hgreen := RiemannianFixedZeroTraceConormal.exists_green_conormal
      e chart' z' hz' hzT' hcenter hr' hH2 htrace
    refine ⟨hgreen, ?_⟩
    exact RiemannianFixedZeroTracePoissonGreen.exists_poisson_green_conormal
      e metric Set.univ isCompact_univ load hload chart' z' hz' hzT' G
        hphysical (fun _ _ ↦ rfl) rfl hgreen
  refine ⟨f, G, ?_, hdiff, hphysical, hlocal, hG, ?_, hfixed⟩
  · intro K
    refine ⟨?_, (hread K).2⟩
    rw [heq, hTop K]
    exact (hread K).1
  · rw [heq]
    exact hnorm

/-- One boundary radius supports the same harmonic Green lift for every
later finite atlas, plateau and physical `H³⁄²` datum. -/
def SupportsUniformHarmonicGreenRadius
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (chart : M) (z0 : E) (radius : ℝ) : Prop :=
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let _ : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  let _ : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  let ds := boundaryMeasure e C metric hb
  let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
  ∀ {r : ℕ} (P : Fin r → Patch (I e) C)
    (Q : Partition (I e) C P) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb P Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
    ∃ (w : RobinEnergyCompletion.Space (I e) dA ds)
      (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : Lp ℝ 2 ds)
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)))),
      RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
      HasHarmonicGlobalConormal e dA ds w f G n ∧
      IsBoundaryGreenCarrierAtRadius e C hE
        (finiteBoundaryCompactRegion e C P).carrier f G u chart z0 radius ∧
      HasPhysicalPoissonTrace e metric C hb hE u
        (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v)

/-- The physical Laplacian of a compatible `W²,²` field, extended by zero
from the compact carrier of a finite patch family, is a global `L²` load. -/
theorem memLp_indicator_physical_laplacian_carrier
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    {r : ℕ} (P : Fin r → Patch (I e) C)
    (hE : Module.finrank ℝ E = 2)
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e)))) :
    let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
    let native := MS.mu0 (M := M) (I e) (mu e) (b e)
      (fun _ : M ↦ 1) (0 + 2)
    let lap := RiemannianCompatibleWeakW22.laplacian
      (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
        (C.fullAtlas (I e)) u
    let rho : M → ℝ := fun p ↦
      -((show Lp ℝ 2 native from lap) : M → ℝ) p
    MemLp ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) 2
      (dA.restrict Set.univ) := by
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  let native := MS.mu0 (M := M) (I e) (mu e) (b e)
    (fun _ : M ↦ 1) (0 + 2)
  let lap := RiemannianCompatibleWeakW22.laplacian
    (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
      (C.fullAtlas (I e)) u
  let rho : M → ℝ := fun p ↦
    -((show Lp ℝ 2 native from lap) : M → ℝ) p
  change MemLp ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) 2
    (dA.restrict Set.univ)
  have hmeasure : native = dA :=
    RiemannianCompatiblePhysicalLaplacian.unit_measure
      (I e) (mu e) (b e) (0 + 2)
  have hrho : MemLp rho 2
      (dA.restrict (finiteBoundaryCompactRegion e C P).carrier) := by
    rw [← hmeasure]
    exact (Lp.memLp (show Lp ℝ 2 native from lap)).neg.mono_measure
      Measure.restrict_le_self
  have hglobal : MemLp
      ((finiteBoundaryCompactRegion e C P).carrier.indicator rho) 2 dA :=
    (memLp_indicator_iff_restrict
      (finiteBoundaryCompactRegion e C P).isCompact_carrier.measurableSet.nullMeasurableSet).mpr hrho
  simpa only [Measure.restrict_univ] using hglobal

/-- One harmonic lift supplies the literal same carrier at every radius of
a prescribed patch family.  The same packet also retains the exact global
`L²` load required by the sourced correction Rellich estimate. -/
def SupportsJointHarmonicGreenRadii
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} (P : Fin r → Patch (I e) C) (radius : Fin r → ℝ) : Prop :=
  let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let _ : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  let _ : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  let ds := boundaryMeasure e C metric hb
  let _ : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
  ∀ {s : ℕ} (Pdata : Fin s → Patch (I e) C)
    (Q : Partition (I e) C Pdata) (R : Plateau Q)
    (hE : Module.finrank ℝ E = 2) (scale : ℝ)
    (A : Localization e C metric hb Pdata Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)),
    ∃ (w₀ w : RobinEnergyCompletion.Space (I e) dA ds)
      (f : M → ℝ)
      (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (n : Lp ℝ 2 ds)
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)))),
      w = RobinHarmonicProjection.harmonic (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w₀ ∧
      RobinEnergyCompletion.boundary (I e) dA ds w =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v ∧
      RobinHarmonicProjection.correction (I e) dA ds
          (by
            change ∀ᵐ p ∂boundaryMeasure e C metric hb,
              p ∈ (I e).boundary M
            rw [← (boundaryMeasure_spec e C metric hb).2.1]
            exact ae_restrict_mem hb.measurableSet) w = 0 ∧
      (let native := MS.mu0 (M := M) (I e) (mu e) (b e)
          (fun _ : M ↦ 1) (0 + 2)
       let lap := RiemannianCompatibleWeakW22.laplacian
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u
       let rho : M → ℝ := fun p ↦
          -((show Lp ℝ 2 native from lap) : M → ℝ) p
       RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily
         e metric dA ds C (finiteBoundaryCompactRegion e C Pdata).carrier rho
           (fun i ↦ C.centres (P i).chartIndex)
           (fun i ↦ (P i).modelPoint) radius
           (by
             change ∀ᵐ p ∂boundaryMeasure e C metric hb,
               p ∈ (I e).boundary M
             rw [← (boundaryMeasure_spec e C metric hb).2.1]
             exact ae_restrict_mem hb.measurableSet) w₀) ∧
      (let native := MS.mu0 (M := M) (I e) (mu e) (b e)
          (fun _ : M ↦ 1) (0 + 2)
       let lap := RiemannianCompatibleWeakW22.laplacian
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)) u
       let rho : M → ℝ := fun p ↦
          -((show Lp ℝ 2 native from lap) : M → ℝ) p
       MemLp ((finiteBoundaryCompactRegion e C Pdata).carrier.indicator rho) 2
         (dA.restrict Set.univ)) ∧
      HasHarmonicGlobalConormal e dA ds w f G n ∧
      IsBoundaryGreenCarrier e C hE
        (finiteBoundaryCompactRegion e C Pdata).carrier f G u ∧
      (∀ i, IsBoundaryGreenCarrierAtRadius e C hE
        (finiteBoundaryCompactRegion e C Pdata).carrier f G u
          (C.centres (P i).chartIndex) (P i).modelPoint (radius i)) ∧
      HasPhysicalPoissonTrace e metric C hb hE u
        (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v)

/-- A joint supplier yields the former one-radius interface at every index. -/
theorem SupportsJointHarmonicGreenRadii.at
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    {r : ℕ} {P : Fin r → Patch (I e) C} {radius : Fin r → ℝ}
    (H : SupportsJointHarmonicGreenRadii e metric C hb P radius)
    (i : Fin r) :
    SupportsUniformHarmonicGreenRadius e metric C hb
      (C.centres (P i).chartIndex) (P i).modelPoint (radius i) := by
  dsimp only [SupportsJointHarmonicGreenRadii,
    SupportsUniformHarmonicGreenRadius] at H ⊢
  intro s Pdata Q R hE scale A v
  obtain ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection,
    _hcorrectionData, _hload, hglobal, _hidentified, hfixed, htrace⟩ :=
    H Pdata Q R hE scale A v
  exact ⟨w, f, G, n, u, hboundary, hglobal, hfixed i, htrace⟩

/-- The fixed-boundary harmonic construction supplies a positive radius
with the uniform property above. -/
theorem exists_supportsUniformHarmonicGreenRadius
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M)
    (chart : M) (z0 : E) (hz : z0 ∈ frontier (range (I e)))
    (hzT : z0 ∈ (extChartAt (I e) chart).target) :
    ∃ radius : ℝ, 0 < radius ∧
      SupportsUniformHarmonicGreenRadius e metric C hb chart z0 radius := by
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  let ds := boundaryMeasure e C metric hb
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
  obtain ⟨radius, hradius, hall⟩ :=
    exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary
      e metric C hb hcomponent hM chart z0 hz hzT
  refine ⟨radius, hradius, ?_⟩
  intro r P Q R hE scale A v
  obtain ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection,
    hglobal, _hdecomp, _hcarrier, hfixed, htrace⟩ :=
    hall P Q R hE scale A v
  exact ⟨w, f, G, n, u, hboundary, hglobal, hfixed, htrace⟩

/-- Compactness selects one finite absorption-small Rellich cover subordinate
to radii which already support every later harmonic Green lift.  All reverse
normal-trace coefficients are selected at the same geometric stage. -/
theorem exists_finite_cover_inside_uniform_harmonic_green_radii
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C)
        (err radius C₁ : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i, 0 < radius i) ∧
      (∀ i y, y ∈ (P i).buffer →
        let T := AffineHaarWeakTransport.affine
          (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
        T y ∈ Metric.ball (T (P i).modelPoint) (radius i)) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C (P i) y k l -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C (P i) k l‖ ≤ err i) ∧
      (∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C (P i)) * err i) ≤
          1 / 2) ∧
      (∀ i, 0 ≤ C₁ i) ∧
      (∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M}
        (L : RiemannianPoissonHarmonicRellichPatch.LocalizedData
          e C hE S f G p),
        L.base.P = P i → L.base.err = err i →
        RiemannianPoissonHarmonicRellichPatch.PhysicalNormalTraceEstimate
          e L (C₁ i)) ∧
      (∀ i, SupportsUniformHarmonicGreenRadius
        e metric C hb (C.centres (P i).chartIndex) (P i).modelPoint (radius i)) ∧
      SupportsJointHarmonicGreenRadii e metric C hb P radius := by
  intro instMetric instContinuous instContDiff
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  let dA := Pointwise.riemannianMeasure (M := M) (I e) (mu e) (b e)
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure (M := M) (I e) (mu e) (b e)
  let ds := boundaryMeasure e C metric hb
  letI : IsFiniteMeasure ds := (boundaryMeasure_spec e C metric hb).1
  classical
  choose chartIndex hsource using fun p : (I e).boundary M ↦ C.cover p.val
  let center (p : (I e).boundary M) : E :=
    extChartAt (I e) (C.centres (chartIndex p)) p.val
  have hcenter_frontier (p : (I e).boundary M) :
      center p ∈ frontier (range (I e)) := by
    apply chart_boundary_image_subset (I e) (C.centres (chartIndex p))
    exact ⟨p.val, ⟨p.property, hsource p⟩, rfl⟩
  have hcenter_target (p : (I e).boundary M) :
      center p ∈ (extChartAt (I e) (C.centres (chartIndex p))).target :=
    (extChartAt (I e) (C.centres (chartIndex p))).map_source (hsource p)
  obtain ⟨boundaryRadius, hboundaryRadius, hfamily⟩ :=
    exists_harmonic_lift_global_green_with_physical_trace_at_fixed_boundary_family
      e metric C hb hcomponent hM
        (fun p : (I e).boundary M ↦ C.centres (chartIndex p))
        center hcenter_frontier hcenter_target
  obtain ⟨r, P, err, hcover, hchart, hinside, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_inside_centered_radii
      e C hb chartIndex hsource boundaryRadius hboundaryRadius
  obtain ⟨C₁, hC₁, hestimate⟩ :=
    RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physical_normal_trace_estimate
      e C P err hcut herr hclose hsmall
  let radius : Fin r → ℝ := fun i ↦ boundaryRadius (P i).anchor
  refine ⟨r, P, err, radius, C₁, hcover, ?_, ?_, hcut, herr, hclose,
    hsmall, hC₁, hestimate, ?_, ?_⟩
  · intro i
    exact hboundaryRadius (P i).anchor
  · intro i y hy
    exact hinside i y hy
  · intro i
    refine SupportsJointHarmonicGreenRadii.at e metric C hb
      (P := P) (radius := radius) ?_ i
    intro s Pdata Q R hE scale A v
    obtain ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection, _hcorrectionData,
      hglobal, _hdecomp, hidentified, hfixed, htrace⟩ :=
      hfamily Pdata Q R hE scale A v
    have hcorrectionData :=
      RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily.reindex
        e metric _hcorrectionData (fun j : Fin r ↦ (P j).anchor)
    refine ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection, ?_, ?_, hglobal,
      hidentified, ?_, htrace⟩
    · dsimp only [radius]
      have hcharts :
          (fun j : Fin r ↦ C.centres (chartIndex (P j).anchor)) =
            (fun j ↦ C.centres (P j).chartIndex) := by
        funext j
        rw [hchart j]
      have hmodels : (fun j : Fin r ↦ center (P j).anchor) =
          (fun j ↦ (P j).modelPoint) := by
        funext j
        simp only [center, Patch.modelPoint, hchart]
      rw [← hcharts, ← hmodels]
      exact hcorrectionData
    · exact memLp_indicator_physical_laplacian_carrier e C Pdata hE u
    intro j
    have hmodel : center (P j).anchor = (P j).modelPoint := by
      simp only [center, Patch.modelPoint, hchart j]
    change IsBoundaryGreenCarrierAtRadius e C hE
      (finiteBoundaryCompactRegion e C Pdata).carrier f G u
        (C.centres (P j).chartIndex) (P j).modelPoint
          (boundaryRadius (P j).anchor)
    rw [hchart j, ← hmodel]
    exact hfixed (P j).anchor
  · intro s Pdata Q R hE scale A v
    obtain ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection, _hcorrectionData,
      hglobal, _hdecomp, hidentified, hfixed, htrace⟩ :=
      hfamily Pdata Q R hE scale A v
    have hcorrectionData :=
      RiemannianPoissonLimitGlobalGreen.HasCorrectionGlobalConormalAtFamily.reindex
        e metric _hcorrectionData (fun i : Fin r ↦ (P i).anchor)
    refine ⟨w₀, w, f, G, n, u, _hw, hboundary, _hcorrection, ?_, ?_, hglobal,
      hidentified, ?_, htrace⟩
    · dsimp only [radius]
      have hcharts :
          (fun i : Fin r ↦ C.centres (chartIndex (P i).anchor)) =
            (fun i ↦ C.centres (P i).chartIndex) := by
        funext i
        rw [hchart i]
      have hmodels : (fun i : Fin r ↦ center (P i).anchor) =
          (fun i ↦ (P i).modelPoint) := by
        funext i
        simp only [center, Patch.modelPoint, hchart]
      rw [← hcharts, ← hmodels]
      exact hcorrectionData
    · exact memLp_indicator_physical_laplacian_carrier e C Pdata hE u
    intro i
    have hmodel : center (P i).anchor = (P i).modelPoint := by
      simp only [center, Patch.modelPoint, hchart i]
    change IsBoundaryGreenCarrierAtRadius e C hE
      (finiteBoundaryCompactRegion e C Pdata).carrier f G u
        (C.centres (P i).chartIndex) (P i).modelPoint
          (boundaryRadius (P i).anchor)
    rw [hchart i, ← hmodel]
    exact hfixed (P i).anchor

/-- Compactness selects a finite small-flux cover subordinate to radii that
support every global `L²` energy solution.  This is the geometry-first
counterpart of `exists_finite_cover_inside_uniform_harmonic_green_radii` for
the residual correction family. -/
theorem exists_finite_cover_inside_uniform_energy_radii
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ (r : ℕ) (P : Fin r → Patch (I e) C)
        (err radius C₁ : Fin r → ℝ),
      (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
      (∀ i, 0 < radius i) ∧
      (∀ i y, y ∈ (P i).buffer →
        let T := AffineHaarWeakTransport.affine
          (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
        T y ∈ Metric.ball (T (P i).modelPoint) (radius i)) ∧
      (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, 0 ≤ err i) ∧
      (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
        ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
            e C (P i) y k l -
          RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
            e C (P i) k l‖ ≤ err i) ∧
      (∀ i,
        WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
          (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
            (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
              e C (P i)) * err i) ≤ 1 / 2) ∧
      (∀ i, 0 ≤ C₁ i) ∧
      (∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
        {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
        {p : M}
        (L : RiemannianPoissonHarmonicRellichPatch.LocalizedData
          e C hE S f G p),
        L.base.P = P i → L.base.err = err i →
        RiemannianPoissonHarmonicRellichPatch.PhysicalNormalTraceEstimate
          e L (C₁ i)) ∧
      SupportsUniformEnergyFixedBoundaryFamily e metric C hb
        (fun i ↦ C.centres (P i).chartIndex)
        (fun i ↦ (P i).modelPoint) radius := by
  intro instMetric instContinuous instContDiff
  letI : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) := instMetric
  letI : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) := instContinuous
  letI : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) := instContDiff
  classical
  choose chartIndex hsource using fun p : (I e).boundary M ↦ C.cover p.val
  let center (p : (I e).boundary M) : E :=
    extChartAt (I e) (C.centres (chartIndex p)) p.val
  have hcenter_frontier (p : (I e).boundary M) :
      center p ∈ frontier (range (I e)) := by
    apply chart_boundary_image_subset (I e) (C.centres (chartIndex p))
    exact ⟨p.val, ⟨p.property, hsource p⟩, rfl⟩
  have hcenter_target (p : (I e).boundary M) :
      center p ∈ (extChartAt (I e) (C.centres (chartIndex p))).target :=
    (extChartAt (I e) (C.centres (chartIndex p))).map_source (hsource p)
  obtain ⟨boundaryRadius, hboundaryRadius, hfamily⟩ :=
    exists_supportsUniformEnergyFixedBoundaryFamily
      e metric C hb hcomponent hM
        (fun p : (I e).boundary M ↦ C.centres (chartIndex p))
        center hcenter_frontier hcenter_target
  obtain ⟨r, P, err, hcover, hchart, hinside, hcut, herr, hclose, hsmall⟩ :=
    RiemannianBoundarySmallFluxCover.exists_finite_small_flux_cover_bounded_inside_centered_radii
      e C hb chartIndex hsource boundaryRadius hboundaryRadius
  obtain ⟨C₁, hC₁, hestimate⟩ :=
    RiemannianPoissonHarmonicRellichUniformMass.exists_fixed_family_physical_normal_trace_estimate
      e C P err hcut herr hclose hsmall
  let radius : Fin r → ℝ := fun i ↦ boundaryRadius (P i).anchor
  refine ⟨r, P, err, radius, C₁, hcover, ?_, ?_, hcut, herr, hclose,
    hsmall, hC₁, hestimate, ?_⟩
  · intro i
    exact hboundaryRadius (P i).anchor
  · intro i y hy
    exact hinside i y hy
  · obtain ⟨Tread, hTread, hfamily⟩ := hfamily
    refine ⟨Tread, hTread, ?_⟩
    intro load hload energy henergy
    obtain ⟨f, G, hread, hdiff, hphysical, hlocal, hG, hnorm, hfixed⟩ :=
      hfamily load hload energy henergy
    refine ⟨f, G, hread, hdiff, hphysical, hlocal, hG, hnorm, ?_⟩
    intro i
    have hmodel : center (P i).anchor = (P i).modelPoint := by
      simp only [center, Patch.modelPoint, hchart i]
    change RiemannianEnergyCarrierPoisson.FixedBoundaryCarrierAt e
      (C.centres (P i).chartIndex) (P i).modelPoint f G
        (boundaryRadius (P i).anchor)
    rw [hchart i, ← hmodel]
    exact hfixed (P i).anchor

/-- All geometric choices and local Rellich constants needed by the fixed
radius argument, packaged before any boundary datum is supplied. -/
structure UniformFixedRellichCover
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M)) where
  r : ℕ
  P : Fin r → Patch (I e) C
  err : Fin r → ℝ
  radius : Fin r → ℝ
  normalConstant : Fin r → ℝ
  correctionNormalConstant : Fin r → ℝ
  sourceConstant : Fin r → ℝ
  sourcedConstant : Fin r → ℝ
  densityConstant : Fin r → ℝ
  poissonCutoffs : ∀ i, FixedPoissonCutoffs e C (P i) (radius i)
  rellichCutoffs : ∀ i,
    FixedRellichCutoff e C (P i) (radius i) (poissonCutoffs i)
  poisson_buffer_subset : ∀ i,
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    ∀ y ∈ (P i).buffer, T y ∈ (poissonCutoffs i).U
  rellich_one_on_core : ∀ i p, p ∈ (P i).core →
    (rellichCutoffs i).a =ᶠ[𝓝
      (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
        e (P i).modelPoint
          (extChartAt (I e) (C.centres (P i).chartIndex) p))] 1
  cover : ∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region
  radius_pos : ∀ i, 0 < radius i
  buffer_inside_radius : ∀ i y, y ∈ (P i).buffer →
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    T y ∈ Metric.ball (T (P i).modelPoint) (radius i)
  cutoff_range : ∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1
  error_nonneg : ∀ i, 0 ≤ err i
  coefficient_close : ∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
    ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
        e C (P i) y k l -
      RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
        e C (P i) k l‖ ≤ err i
  absorption : ∀ i,
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
          e C (P i)) * err i) ≤ 1 / 2
  normalConstant_nonneg : ∀ i, 0 ≤ normalConstant i
  normal_estimate : ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {p : M}
    (L : RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G p),
    L.base.P = P i → L.base.err = err i →
    RiemannianPoissonHarmonicRellichPatch.PhysicalNormalTraceEstimate
      e L (normalConstant i)
  correctionNormalConstant_nonneg : ∀ i, 0 ≤ correctionNormalConstant i
  correction_normal_estimate : ∀ i,
    RiemannianBoundaryGreenTransport.UniformNormalizedNormalEstimate
      e C (P i) (correctionNormalConstant i)
  sourceConstant_nonneg : ∀ i, 0 ≤ sourceConstant i
  sourcedConstant_nonneg : ∀ i, 0 ≤ sourcedConstant i
  sourced_estimate : ∀ i,
    HalfSpaceFluxCutoffSourcedBound.UniformBound
      (RiemannianRellichSourceNorm.outerCoefficient
        e C (P i) (poissonCutoffs i).a)
      (rellichCutoffs i).eta (sourcedConstant i)
  densityConstant_pos : ∀ i, 0 < densityConstant i
  density_lower : ∀ i (η : CoordinatePlane → ℝ),
    (∀ x ∈ tsupport η,
      (P i).cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C (P i)).symm x) = 1) →
    ∀ t, boundaryPoint t ∈ tsupport η →
      densityConstant i ≤ RiemannianBoundaryLength.density
        e metric (P i).modelPoint (C.centres (P i).chartIndex) t
  localized : ∀ i {hE : Module.finrank ℝ E = 2} {S : Set M},
    IsCompact S →
    ∀ (f : M → ℝ) (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ)
      (u : UniformSpace.Completion
        (RiemannianCompatibleWeakW22.CompatibleWeakW22
          (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
            (C.fullAtlas (I e)))),
      IsBoundaryGreenCarrierAtRadius e C hE S f G u
          (C.centres (P i).chartIndex) (P i).modelPoint (radius i) →
      ∃ LD : RiemannianPoissonHarmonicRellichPatch.LocalizedData
          e C hE S f G (P i).anchor.val,
        LD.base.P = P i ∧ LD.base.err = err i ∧
        LD.base.paired.u = u ∧
        LD.localization.a = (rellichCutoffs i).a ∧
        LD.localization.C = sourceConstant i
  supports_radius : ∀ i, SupportsUniformHarmonicGreenRadius
    e metric C hb (C.centres (P i).chartIndex)
      (P i).modelPoint (radius i)
  joint_support : SupportsJointHarmonicGreenRadii e metric C hb P radius

/-- The geometry and literal constants needed for the sourced Rellich
estimate of an arbitrary energy solution.  Unlike `UniformFixedRellichCover`,
this package does not carry harmonic-lift data; its radius capability is the
load-independent energy solver above. -/
structure UniformEnergyFixedRellichCover
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M)) where
  r : ℕ
  P : Fin r → Patch (I e) C
  err : Fin r → ℝ
  radius : Fin r → ℝ
  correctionNormalConstant : Fin r → ℝ
  sourcedConstant : Fin r → ℝ
  densityConstant : Fin r → ℝ
  poissonCutoffs : ∀ i, FixedPoissonCutoffs e C (P i) (radius i)
  rellichCutoffs : ∀ i,
    FixedRellichCutoff e C (P i) (radius i) (poissonCutoffs i)
  poisson_buffer_subset : ∀ i,
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e (P i).modelPoint)
    ∀ y ∈ (P i).buffer, T y ∈ (poissonCutoffs i).U
  rellich_one_on_core : ∀ i p, p ∈ (P i).core →
    (rellichCutoffs i).a =ᶠ[𝓝
      (RiemannianPoissonHarmonicDifferenceGreen.centeredMap
        e (P i).modelPoint
          (extChartAt (I e) (C.centres (P i).chartIndex) p))] 1
  cover : ∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region
  radius_pos : ∀ i, 0 < radius i
  cutoff_range : ∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1
  error_nonneg : ∀ i, 0 ≤ err i
  coefficient_close : ∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
    ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
        e C (P i) y k l -
      RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
        e C (P i) k l‖ ≤ err i
  absorption : ∀ i,
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
          e C (P i)) * err i) ≤ 1 / 2
  correctionNormalConstant_nonneg : ∀ i, 0 ≤ correctionNormalConstant i
  correction_normal_estimate : ∀ i,
    RiemannianBoundaryGreenTransport.UniformNormalizedNormalEstimate
      e C (P i) (correctionNormalConstant i)
  sourcedConstant_nonneg : ∀ i, 0 ≤ sourcedConstant i
  sourced_estimate : ∀ i,
    HalfSpaceFluxCutoffSourcedBound.UniformBound
      (RiemannianRellichSourceNorm.outerCoefficient
        e C (P i) (poissonCutoffs i).a)
      (rellichCutoffs i).eta (sourcedConstant i)
  densityConstant_pos : ∀ i, 0 < densityConstant i
  density_lower : ∀ i (η : CoordinatePlane → ℝ),
    (∀ x ∈ tsupport η,
      (P i).cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart
          e C (P i)).symm x) = 1) →
    ∀ t, boundaryPoint t ∈ tsupport η →
      densityConstant i ≤ RiemannianBoundaryLength.density
        e metric (P i).modelPoint (C.centres (P i).chartIndex) t
  energy_support : SupportsUniformEnergyFixedBoundaryFamily e metric C hb
    (fun i ↦ C.centres (P i).chartIndex)
    (fun i ↦ (P i).modelPoint) radius

/-- A localized packet produced from the retained cutoffs has a physical
unit plateau containing the complete compact core of its geometric patch. -/
theorem UniformFixedRellichCover.core_subset_physicalPlateau
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)}
    {C : CountableChartCover (M := M) (I e)}
    {hb : IsCompact ((I e).boundary M)}
    (U : UniformFixedRellichCover e metric C hb)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {i : Fin U.r}
    (LD : RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G (U.P i).anchor.val)
    (hP : LD.base.P = U.P i)
    (ha : LD.localization.a = (U.rellichCutoffs i).a) :
    (U.P i).core ⊆ LD.physicalPlateau e := by
  intro p hp
  unfold RiemannianPoissonHarmonicRellichPatch.LocalizedData.physicalPlateau
  have hsource : p ∈ (extChartAt (I e)
      (C.centres LD.base.P.chartIndex)).source := by
    rw [hP]
    exact (U.P i).core_subset_source hp
  refine ⟨hsource, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  have hone := U.rellich_one_on_core i p hp
  rw [ha, hP]
  exact hone

/-- Therefore the original finite geometric cover is already a cover by
the actual physical unit plateaux of every matching localized family. -/
theorem UniformFixedRellichCover.physicalPlateau_cover
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)}
    {C : CountableChartCover (M := M) (I e)}
    {hb : IsCompact ((I e).boundary M)}
    (U : UniformFixedRellichCover e metric C hb)
    {hE : Module.finrank ℝ E = 2} {S : Set M}
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (LD : ∀ i, RiemannianPoissonHarmonicRellichPatch.LocalizedData
      e C hE S f G (U.P i).anchor.val)
    (hP : ∀ i, (LD i).base.P = U.P i)
    (ha : ∀ i, (LD i).localization.a = (U.rellichCutoffs i).a) :
    ∀ p ∈ (I e).boundary M,
      ∃ i, p ∈ (LD i).physicalPlateau e := by
  intro p hp
  obtain ⟨i, hpi⟩ := U.cover p hp
  exact ⟨i, U.core_subset_physicalPlateau e (LD i) (hP i) (ha i)
    ((U.P i).region_subset_core hpi)⟩

/-- A common exact-radius carrier for the retained finite geometry produces
the downstream `FinitePlateauEstimatedData` directly.  In particular, the
assembly patches are the original fixed patches: no datum-dependent
shrinking or second compactness argument remains. -/
theorem UniformFixedRellichCover.exists_finitePlateauEstimatedData
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    {metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)}
    {C : CountableChartCover (M := M) (I e)}
    {hb : IsCompact ((I e).boundary M)}
    (U : UniformFixedRellichCover e metric C hb)
    {hE : Module.finrank ℝ E = 2} {S : Set M} (hS : IsCompact S)
    {f : M → ℝ} {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    (u : UniformSpace.Completion
      (RiemannianCompatibleWeakW22.CompatibleWeakW22
        (I e) (mu e) (b e) (fun _ : M ↦ 1) 0 hE
          (C.fullAtlas (I e))))
    (identified : IsBoundaryGreenCarrier e C hE S f G u)
    (hradius : ∀ i, IsBoundaryGreenCarrierAtRadius e C hE S f G u
      (C.centres (U.P i).chartIndex) (U.P i).modelPoint (U.radius i)) :
    ∃ F : RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData
      e C hE S f G,
      F.u = u ∧ ∃ hr : F.r = U.r, ∀ i : Fin F.r,
        let j := Fin.cast hr i
        (F.localized i).base.P = U.P j ∧
        (F.localized i).base.err = U.err j ∧
        (F.localized i).localization.a = (U.rellichCutoffs j).a ∧
        (F.localized i).localization.C = U.sourceConstant j ∧
        F.C₁ i = U.normalConstant j := by
  classical
  choose LD hLDP hLDerr hLDu hLDa hLDC using fun i ↦
    U.localized i hS f G u (hradius i)
  have hcore (i) : (U.P i).core ⊆ (LD i).physicalPlateau e :=
    U.core_subset_physicalPlateau e (LD i) (hLDP i) (hLDa i)
  let F : RiemannianPoissonHarmonicRellichPatch.FinitePlateauEstimatedData
      e C hE S f G := {
    u := u
    identified := identified
    r := U.r
    point := fun i ↦ (U.P i).anchor.val
    point_boundary := fun i ↦ (U.P i).anchor.property
    localized := LD
    carrier_eq := hLDu
    plateau_open := fun i ↦ (LD i).isOpen_physicalPlateau e
    cover := U.physicalPlateau_cover e LD hLDP hLDa
    plateau_one := fun i ↦ (LD i).localization_one_on_physicalPlateau e
    assemblyPatch := U.P
    assembly_anchor := fun i ↦ by
      exact congrArg (fun P : Patch (I e) C ↦ P.anchor.val) (hLDP i).symm
    assembly_chartIndex := fun i ↦ by
      exact congrArg (fun P : Patch (I e) C ↦ P.chartIndex) (hLDP i).symm
    assembly_modelPoint := fun i ↦ by
      exact congrArg (fun P : Patch (I e) C ↦ P.modelPoint) (hLDP i).symm
    assembly_cover := U.cover
    assembly_core_one := fun i q hq ↦ by
      have hplateau := hcore i hq
      have hidx : (LD i).base.P.chartIndex = (U.P i).chartIndex :=
        congrArg (fun P : Patch (I e) C ↦ P.chartIndex) (hLDP i)
      rw [← hidx]
      exact (LD i).localization_one_on_physicalPlateau e q hplateau
    assembly_core_subset_plateau := hcore
    assembly_region_subset_plateau := fun i ↦
      (U.P i).region_subset_core.trans (hcore i)
    C₁ := U.normalConstant
    C₁_nonneg := U.normalConstant_nonneg
    estimate := fun i ↦ U.normal_estimate i (LD i) (hLDP i) (hLDerr i)
  }
  refine ⟨F, rfl, rfl, ?_⟩
  intro i
  exact ⟨hLDP i, hLDerr i, hLDa i, hLDC i, rfl⟩

/-- Compactness and fixed-radius intrinsic regularity select a complete
`UniformFixedRellichCover`.  Its finite geometry and every local constant
precede all later physical `H³⁄²` data. -/
theorem exists_uniformFixedRellichCover
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    Nonempty (UniformFixedRellichCover e metric C hb) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨r, P, err, radius, C₁, hcover, hradius, hinside, hcut,
      herr, hclose, hsmall, hC₁, hnormal, hsupports, hjoint⟩ :=
    exists_finite_cover_inside_uniform_harmonic_green_radii
      e metric C hb hcomponent hM
  obtain ⟨Fcover⟩ := exists_coveringPoissonCutoffs_family
    e C P radius hinside
  let F : ∀ i, FixedPoissonCutoffs e C (P i) (radius i) :=
    fun i ↦ (Fcover i).toFixedPoissonCutoffs
  obtain ⟨Lcover⟩ := exists_coveringRellichCutoff_family
    e C P radius Fcover
  let L : ∀ i, FixedRellichCutoff e C (P i) (radius i) (F i) :=
    fun i ↦ (Lcover i).toFixedRellichCutoff
  choose Cₙ hCₙ hnormalCorrection using fun i ↦
    RiemannianBoundaryGreenTransport.exists_uniformNormalizedNormalEstimate
      e C (P i) (hcut i) (herr i) (hclose i) (hsmall i)
  obtain ⟨C₀, hC₀, hlocalized⟩ :=
    exists_uniform_localizedData_family e metric C P err radius F L
      hcut herr hclose hsmall
  choose Cₛ hCₛ hsourced using fun i ↦
    (L i).exists_uniform_sourcedBound e
  choose κ hκ hκlower using fun i ↦
    RiemannianPoissonGreenPhysicalRellich.exists_patch_density_lower_bound
      e metric C (P i)
  exact ⟨{
    r := r
    P := P
    err := err
    radius := radius
    normalConstant := C₁
    correctionNormalConstant := Cₙ
    sourceConstant := C₀
    sourcedConstant := Cₛ
    densityConstant := κ
    poissonCutoffs := F
    rellichCutoffs := L
    poisson_buffer_subset := fun i ↦ (Fcover i).buffer_centered_subset_U
    rellich_one_on_core := fun i ↦ (Lcover i).a_one_on_core
    cover := hcover
    radius_pos := hradius
    buffer_inside_radius := hinside
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    normalConstant_nonneg := hC₁
    normal_estimate := hnormal
    correctionNormalConstant_nonneg := hCₙ
    correction_normal_estimate := hnormalCorrection
    sourceConstant_nonneg := hC₀
    sourcedConstant_nonneg := hCₛ
    sourced_estimate := hsourced
    densityConstant_pos := hκ
    density_lower := hκlower
    localized := hlocalized
    supports_radius := hsupports
    joint_support := hjoint
  }⟩

/-- Compactness, intrinsic energy regularity and the fixed local estimates
select a complete sourced-Rellich geometry for arbitrary global `L²` loads.
Every field of the package is chosen before the load and its solution. -/
theorem exists_uniformEnergyFixedRellichCover
    (metric : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hb : IsCompact ((I e).boundary M))
    (hcomponent : ∀ k : M, ∃ p ∈ connectedComponent k,
      p ∈ (I e).boundary M) (hM : Nonempty M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
    Nonempty (UniformEnergyFixedRellichCover e metric C hb) := by
  intro instMetric instContinuous instContDiff
  obtain ⟨r, P, err, radius, _C₁, hcover, hradius, hinside, hcut,
      herr, hclose, hsmall, _hC₁, _hnormal, henergy⟩ :=
    exists_finite_cover_inside_uniform_energy_radii
      e metric C hb hcomponent hM
  obtain ⟨Fcover⟩ := exists_coveringPoissonCutoffs_family
    e C P radius hinside
  let F : ∀ i, FixedPoissonCutoffs e C (P i) (radius i) :=
    fun i ↦ (Fcover i).toFixedPoissonCutoffs
  obtain ⟨Lcover⟩ := exists_coveringRellichCutoff_family
    e C P radius Fcover
  let L : ∀ i, FixedRellichCutoff e C (P i) (radius i) (F i) :=
    fun i ↦ (Lcover i).toFixedRellichCutoff
  choose Cₙ hCₙ hnormalCorrection using fun i ↦
    RiemannianBoundaryGreenTransport.exists_uniformNormalizedNormalEstimate
      e C (P i) (hcut i) (herr i) (hclose i) (hsmall i)
  choose Cₛ hCₛ hsourced using fun i ↦
    (L i).exists_uniform_sourcedBound e
  choose κ hκ hκlower using fun i ↦
    RiemannianPoissonGreenPhysicalRellich.exists_patch_density_lower_bound
      e metric C (P i)
  exact ⟨{
    r := r
    P := P
    err := err
    radius := radius
    correctionNormalConstant := Cₙ
    sourcedConstant := Cₛ
    densityConstant := κ
    poissonCutoffs := F
    rellichCutoffs := L
    poisson_buffer_subset := fun i ↦ (Fcover i).buffer_centered_subset_U
    rellich_one_on_core := fun i ↦ (Lcover i).a_one_on_core
    cover := hcover
    radius_pos := hradius
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    correctionNormalConstant_nonneg := hCₙ
    correction_normal_estimate := hnormalCorrection
    sourcedConstant_nonneg := hCₛ
    sourced_estimate := hsourced
    densityConstant_pos := hκ
    density_lower := hκlower
    energy_support := henergy
  }⟩

end SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedPoissonCutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedPoissonCutoffs

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedPoissonCutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedPoissonCutoffs

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedPoissonCutoffs_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedPoissonCutoffs_family

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_coveringPoissonCutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_coveringPoissonCutoffs

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedRellichCutoff_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_fixedRellichCutoff_family

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_coveringRellichCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_coveringRellichCutoff

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_compactLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_compactLocalization

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.IsBoundaryGreenCarrierAtRadius.exists_fixedPoissonGreenData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.IsBoundaryGreenCarrierAtRadius.exists_fixedPoissonGreenData

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.IsBoundaryGreenCarrierAtRadius.exists_fixedHarmonicDifferenceData

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_fixedHarmonicLocalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_fixedHarmonicLocalization

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_localizedData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_localizedData

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniform_localizedData_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniform_localizedData_family

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsUniformHarmonicGreenRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsUniformHarmonicGreenRadius

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsUniformEnergyFixedBoundaryFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsUniformEnergyFixedBoundaryFamily

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_supportsUniformEnergyFixedBoundaryFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_supportsUniformEnergyFixedBoundaryFamily

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsJointHarmonicGreenRadii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsJointHarmonicGreenRadii

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.memLp_indicator_physical_laplacian_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.memLp_indicator_physical_laplacian_carrier

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsJointHarmonicGreenRadii.at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.SupportsJointHarmonicGreenRadii.at

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_supportsUniformHarmonicGreenRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_supportsUniformHarmonicGreenRadius

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_finite_cover_inside_uniform_harmonic_green_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_finite_cover_inside_uniform_harmonic_green_radii

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_finite_cover_inside_uniform_energy_radii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_finite_cover_inside_uniform_energy_radii

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformEnergyFixedRellichCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformEnergyFixedRellichCover

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_sourcedBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.FixedRellichCutoff.exists_uniform_sourcedBound

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover.physicalPlateau_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover.physicalPlateau_cover

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover.exists_finitePlateauEstimatedData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.UniformFixedRellichCover.exists_finitePlateauEstimatedData

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniformFixedRellichCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniformFixedRellichCover

/-- info: 'SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniformEnergyFixedRellichCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonHarmonicFixedRadiusCover.exists_uniformEnergyFixedRellichCover

end AxiomCheck
