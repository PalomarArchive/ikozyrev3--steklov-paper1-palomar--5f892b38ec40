module

public import SteklovLean.FraserSargentImageDifferentialTransport

@[expose] public section

/-! # The actual induced free-boundary tensor on the Fraser--Sargent image

The conormal is computed from inclusion's own Gram matrix. Its ambient
velocity is identified with the genuine source conormal, including its sign.
-/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Bundle Manifold Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.FraserSargentImageFreeBoundary
open FraserSargentImageManifold FraserSargentProperEmbedding FraserSargentLocalThickening
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionChartConormal
variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]
local notation "h" => homeomorph k l s T
local notation "F" => inclusionC2Immersion k l s T
local notation "F₀" => exteriorC2Immersion k l s T (Nat.ne_of_gt Fact.out)
  (Nat.ne_of_gt Fact.out) Fact.out

/-- The centered tangent axes of the actual image have unchanged model coordinates. -/
theorem axis_center {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : M) (i : Fin 2) :
    (axis (I := (𝓡∂ 2)) b y i y : EuclideanSpace ℝ (Fin 2)) = b i :=
  FraserSargentImageDifferentialTransport.axis_center b y i

/-- The full centered inclusion Gram matrix equals the genuine source Gram matrix. -/
theorem metricCoeff_center_eq (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : Surface k l s T) (i j : Fin 2) :
    metricCoeff F b y i j y = metricCoeff F₀ b ((h).symm y) i j ((h).symm y) := by
  unfold metricCoeff
  change pullbackInner F y (axis b y i y) (axis b y j y) =
    pullbackInner F₀ ((h).symm y) (axis b ((h).symm y) i ((h).symm y))
      (axis b ((h).symm y) j ((h).symm y))
  rw [axis_center, axis_center, axis_center, axis_center]
  exact pullbackInner_inclusion k l s T y (b i) (b j)

/-- Actual metric correction, energy and normalization give the same conormal coordinates. -/
theorem conormal_center_eq (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : Surface k l s T) :
    (conormal F b y y : EuclideanSpace ℝ (Fin 2)) =
      (conormal F₀ b ((h).symm y) ((h).symm y) : EuclideanSpace ℝ (Fin 2)) := by
  unfold conormal normalScale normalEnergy rawConormal correction
  simp only [metricCoeff_center_eq, axis_center]


/-- The actual ambient conormal velocities agree, without an input conormal identity. -/
theorem ambientDifferential_conormal_eq
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (y : Surface k l s T) :
    ambientDifferential F y (conormal F b y y) =
      ambientDifferential F₀ ((h).symm y) (conormal F₀ b ((h).symm y) ((h).symm y)) := by
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, AmbientN 4) Subtype.val y _ = _
  rw [mfderiv_inclusion, conormal_center_eq]
  rfl

/-- The intrinsic metric Gram entries are precisely inclusion's induced coefficients. -/
theorem chartGram_center_eq_metricCoeff
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : Surface k l s T) (i j : Fin 2) :
    letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
      ⟨(metric k l s T).toRiemannianMetric⟩
    SteklovLean.chartGram (𝓡∂ 2) b y y i j = metricCoeff F b y i j y := by
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  rw [RiemannianChartConormal.gram_inner (𝓡∂ 2) b y y
    (mem_chart_source (EuclideanHalfSpace 2) y) i j]
  rfl

/-- The canonical intrinsic unit conormal used by the actual physical normal trace
is inclusion's true geometric unit conormal. -/
theorem riemannian_conormal_eq
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (y : Surface k l s T) :
    letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
      ⟨(metric k l s T).toRiemannianMetric⟩
    RiemannianChartConormal.conormal (𝓡∂ 2) b y y = conormal F b y y := by
  letI : RiemannianBundle (fun y : Surface k l s T => TangentSpace (𝓡∂ 2) y) :=
    ⟨(metric k l s T).toRiemannianMetric⟩
  unfold RiemannianChartConormal.conormal RiemannianChartConormal.normalScale
    RiemannianChartConormal.normalEnergy RiemannianChartConormal.rawConormal
    RiemannianChartConormal.correction
  simp only [chartGram_center_eq_metricCoeff]
  rfl

end SteklovLean.FraserSargentImageFreeBoundary

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.axis_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.axis_center

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.metricCoeff_center_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.metricCoeff_center_eq

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.conormal_center_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.conormal_center_eq

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.ambientDifferential_conormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.ambientDifferential_conormal_eq

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.chartGram_center_eq_metricCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.chartGram_center_eq_metricCoeff

/-- info: 'SteklovLean.FraserSargentImageFreeBoundary.riemannian_conormal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageFreeBoundary.riemannian_conormal_eq
