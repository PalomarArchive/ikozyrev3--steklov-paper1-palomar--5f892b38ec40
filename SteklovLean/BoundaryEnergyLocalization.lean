module

public import SteklovLean.BoundaryEnergyCutoffRegion
public import SteklovLean.BoundaryDifferenceCutoffReading
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

noncomputable section
open Set Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
namespace SteklovLean.BoundaryEnergyLocalization
open FullChartAffineWeakJet AffineHaarWeakTransport WeakW12LocalTraceClassical
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceTangentialTranslation
open HalfSpaceDirichletDifference
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common positive allowance controls both signs of plane shifts and the true
model displacement, without an isometry assumption. -/
theorem small_step (v : E) {r δ₀ : ℝ} (hr : 0 < r) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      ‖boundaryPoint a‖ < δ₀ ∧ ‖boundaryPoint (-a)‖ < δ₀ ∧ ‖a • v‖ ≤ r/2 := by
  have hp : 0 < ‖v‖ + 1 := by positivity
  refine ⟨min δ₀ ((r/2)/(‖v‖+1)), lt_min hδ₀ (div_pos (by linarith) hp), ?_⟩
  intro a ha
  have ha₀ := lt_of_lt_of_le ha (min_le_left _ _)
  have ha₁ := lt_of_lt_of_le ha (min_le_right _ _)
  have hab : ‖a‖ ≤ ‖boundaryPoint a‖ := by
    simpa [boundaryPoint] using norm_le_pi_norm (boundaryPoint a) 1
  have hn : boundaryPoint (-a) = -boundaryPoint a := by
    ext i
    fin_cases i <;> simp [boundaryPoint]
  refine ⟨ha₀, by simpa only [hn, norm_neg] using ha₀, ?_⟩
  rw [norm_smul]
  have hh := (lt_div_iff₀ hp).mp (lt_of_le_of_lt hab ha₁)
  nlinarith [norm_nonneg a]

variable [FiniteDimensional ℝ E] [TopologicalSpace M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M] (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Pull an eventual zero identity back through a continuous coordinate map
and expose it as one explicit open zero germ. -/
theorem exists_open_zero_germ_comp
    (ρ : M → ℝ) (q : CoordinatePlane → M) (x : CoordinatePlane)
    (hq : ContinuousAt q x) (hzero : ρ =ᶠ[𝓝 (q x)] 0) :
    ∃ O : Set CoordinatePlane, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, ρ (q y) = 0 := by
  have hcomp : (fun y ↦ ρ (q y)) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    simpa [Function.comp_def] using hzero.comp_tendsto hq
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hcomp
  exact ⟨O, hO, hxO, fun y hy ↦ hOsub hy⟩

/-- A physical zero germ at the point represented by a boundary chart gives
an explicit open zero germ in the centered half-plane coordinates. -/
theorem exists_open_centered_zero_germ
    (ρ : M → ℝ) (hz : z ∈ (extChartAt I c).target)
    (hzero : ρ =ᶠ[𝓝 ((extChartAt I c).symm z)] 0) :
    ∃ O : Set CoordinatePlane, IsOpen O ∧ T z ∈ O ∧
      ∀ x ∈ O, ρ ((extChartAt I c).symm ((T).symm x)) = 0 := by
  let q : CoordinatePlane → M := fun x ↦
    (extChartAt I c).symm ((T).symm x)
  have hsymm : ContinuousAt (extChartAt I c).symm ((T).symm (T z)) := by
    simpa only [Homeomorph.symm_apply_apply] using
      (continuousAt_extChartAt_symm'' hz)
  have hq : ContinuousAt q (T z) :=
    hsymm.comp (T).symm.continuous.continuousAt
  have hzero' : ρ =ᶠ[𝓝 (q (T z))] 0 := by
    simpa only [q, Homeomorph.symm_apply_apply] using hzero
  exact exists_open_zero_germ_comp ρ q (T z) hq hzero'

/-- Shrink an already normalized energy cutoff into any prescribed open
neighbourhood of its plateau point.  Multiplication preserves all estimates
whose hypotheses are restricted to the old support, while providing the
extra support inclusion needed to localize a sourced equation to a region
where its load vanishes. -/
theorem exists_refined_cutoff_in
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x) ^ 2 ≤ 1)
    (p : CoordinatePlane) (hηone : η =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ))
    (O : Set CoordinatePlane) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (η' : CoordinatePlane → ℝ) (D : ℝ),
      ContDiff ℝ ∞ η' ∧ HasCompactSupport η' ∧
      tsupport η' ⊆ tsupport η ∩ O ∧
      η' =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) ∧
      (∀ x, 0 ≤ η' x ∧ η' x ≤ 1 ∧ (η' x) ^ 2 ≤ 1) ∧
      0 < D ∧
      ∀ x, (∑ i : Fin 2,
        (fderiv ℝ η' x (coordinateAxis i)) ^ 2) ≤ D := by
  obtain ⟨κ, _Dκ, hκ, hκc, hκO, hκone, hκrange, _hDκ, _hκderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := p))
      hO (singleton_subset_iff.mpr hpO)
  let η' : CoordinatePlane → ℝ := fun x ↦ η x * κ x
  have hη' : ContDiff ℝ ∞ η' := hη.mul hκ
  have hη'c : HasCompactSupport η' :=
    hηc.mul_right
  have hη's : tsupport η' ⊆ tsupport η ∩ O := by
    intro x hx
    exact ⟨tsupport_mul_subset_left hx,
      hκO (tsupport_mul_subset_right hx)⟩
  have hη'one : η' =ᶠ[𝓝 p] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hηone, hκone p (mem_singleton p)] with x hηx hκx
    simp [η', hηx, hκx]
  have hη'range : ∀ x, 0 ≤ η' x ∧ η' x ≤ 1 ∧ (η' x) ^ 2 ≤ 1 := by
    intro x
    have hηx := hηrange x
    have hκx := hκrange x
    dsimp only [η']
    constructor
    · exact mul_nonneg hηx.1 hκx.1
    constructor <;> nlinarith [mul_nonneg hηx.1 hκx.1,
      mul_nonneg (sub_nonneg.mpr hηx.2.1) hκx.1,
      mul_nonneg hηx.1 (sub_nonneg.mpr hκx.2.1)]
  obtain ⟨D, hD, hderiv⟩ := HalfSpaceEnergyCutoff.derivative_bound η'
    (hη'.of_le (by norm_num)) hη'c
  exact ⟨η', D, hη', hη'c, hη's, hη'one, hη'range, hD, hderiv⟩

/-- Jointly select the energy cutoff, convex original coefficient region and scalar
localization. Their endpoint and first-reading agreements hold for the same steps. -/
theorem exists_localization (hz : z ∈ (extChartAt I c).target)
    (hzb : z ∈ frontier (range I)) :
    ∃ (δ D : ℝ) (K B : Set E) (U : Set CoordinatePlane)
      (η : CoordinatePlane → ℝ) (ψ : E → ℝ),
      0 < δ ∧ 0 < D ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ (extChartAt I c).target ∧
      IsOpen U ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (η =ᶠ[𝓝 (T z)] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      (∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) ∧
      (∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) ∧
      IsCompact B ∧ B ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ∩ range I ⊆ B ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane,
        ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ψ ((T).symm x) = 1 ∧
        ∀ i : Fin 2, fderiv ℝ ψ ((T).symm x) (halfSpaceBasis e i) = 0) ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
        ψ ((T).symm x) = 1 ∧ ψ ((T).symm (tangentShift a x)) = 1) ∧
      ∀ (f : M → ℝ) (h : Fin 2 → E → ℝ),
        let V := scalar e c ψ z f
        let q := fun x ↦ (extChartAt I c).symm ((T).symm x)
        let J := fun i x ↦ ψ ((T).symm x) * h i ((T).symm x) +
          fderiv ℝ ψ ((T).symm x) (halfSpaceBasis e i) * f (q x)
        ∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
          (T).symm x ∈ K ∧ (T).symm (tangentShift a x) ∈ K ∧
          V x = f (q x) ∧ (∀ i, J i x = h i ((T).symm x)) ∧
          difference V a x = difference (fun y ↦ f (q y)) a x ∧
          ∀ i, difference (J i) a x = difference (fun y ↦ h i ((T).symm y)) a x := by
  obtain ⟨r, D, K, U, η, hr, hD, hK, hconv, hKT, hU, hη, hc, hs, hone, hnorm, hd,
    hchart, hend⟩ := BoundaryEnergyCutoffRegion.exists_region e c z hz hzb
  obtain ⟨δ₀, hδ₀, B, ψ, hB, hBT, hψ, hψc, hsψ, hlocal,
    hplateau₀, hread⟩ :=
    BoundaryDifferenceCutoffReading.exists_reading e c z hzb hc hU
      (fun _ hx ↦ hs hx.1) hchart
  obtain ⟨δ, hδ, hsmall⟩ := small_step (halfSpaceBasis e 1) hr hδ₀
  have hunit : ∀ x ∈ tsupport η ∩ upperHalfPlane, ψ ((T).symm x) = 1 ∧
      ∀ i : Fin 2, fderiv ℝ ψ ((T).symm x) (halfSpaceBasis e i) = 0 := by
    intro x hx
    have hz0 : ‖boundaryPoint (0 : ℝ)‖ < δ₀ := by
      have he : boundaryPoint (0 : ℝ) = 0 := by
        ext i
        fin_cases i <;> simp [boundaryPoint]
      simpa only [he, norm_zero] using hδ₀
    have hh := hread (fun _ ↦ 1) (fun _ _ ↦ 0) x hx 0 hz0
    constructor
    · simpa only [scalar, mul_one] using hh.1
    · intro i
      simpa only [mul_zero, mul_one, zero_add] using hh.2.1 i
  refine ⟨δ, D, K, B, U, η, ψ, hδ, hD, hK, hconv, hKT, hU, hη, hc, hs,
    hone, hnorm, hd, hchart, hB, hBT, hψ, hψc, hsψ, hlocal, hunit, ?_, ?_⟩
  · intro x hx a ha
    exact hplateau₀ x hx a (hsmall a ha).1
  intro f h V q J x hx a ha
  have hstep := hsmall a ha
  have he := hend x hx a hstep.2.2
  exact ⟨he.1, he.2, hread f h x hx a hstep.1⟩

/-- The open part of the original chart neighborhood on which the scalar
localization is literally one. -/
def plateauOpen (U : Set CoordinatePlane) (ψ : E → ℝ) : Set CoordinatePlane :=
  U ∩ (T).symm ⁻¹' interior {y | ψ y = 1}

theorem isOpen_plateauOpen {U : Set CoordinatePlane} {ψ : E → ℝ}
    (hU : IsOpen U) : IsOpen (plateauOpen e z U ψ) :=
  hU.inter (isOpen_interior.preimage (T).symm.continuous)

/-- Pointwise local plateau certificates on the energy support place that
support in one common open plateau. -/
theorem support_subset_plateauOpen {η : CoordinatePlane → ℝ}
    {U : Set CoordinatePlane} {ψ : E → ℝ}
    (hs : tsupport η ⊆ U)
    (hlocal : ∀ x ∈ tsupport η ∩ upperHalfPlane,
      ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1) :
    tsupport η ∩ upperHalfPlane ⊆ plateauOpen e z U ψ := by
  intro x hx
  refine ⟨hs hx.1, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact hlocal x hx

theorem plateauOpen_chart {U : Set CoordinatePlane} {ψ : E → ℝ}
    (hchart : ∀ y ∈ range I, T y ∈ U →
      y ∈ (extChartAt I c).target) :
    ∀ y ∈ range I, T y ∈ plateauOpen e z U ψ →
      y ∈ (extChartAt I c).target := by
  intro y hy hW
  exact hchart y hy hW.1

theorem plateauOpen_one {U : Set CoordinatePlane} {ψ : E → ℝ}
    {x : CoordinatePlane} (hx : x ∈ plateauOpen e z U ψ) :
    ψ ((T).symm x) = 1 := by
  exact show (T).symm x ∈ {y | ψ y = 1} from interior_subset hx.2

end SteklovLean.BoundaryEnergyLocalization

/-- info: 'SteklovLean.BoundaryEnergyLocalization.small_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyLocalization.small_step

/-- info: 'SteklovLean.BoundaryEnergyLocalization.exists_open_zero_germ_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyLocalization.exists_open_zero_germ_comp

/-- info: 'SteklovLean.BoundaryEnergyLocalization.exists_open_centered_zero_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyLocalization.exists_open_centered_zero_germ

/-- info: 'SteklovLean.BoundaryEnergyLocalization.exists_refined_cutoff_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyLocalization.exists_refined_cutoff_in

/-- info: 'SteklovLean.BoundaryEnergyLocalization.exists_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryEnergyLocalization.exists_localization
