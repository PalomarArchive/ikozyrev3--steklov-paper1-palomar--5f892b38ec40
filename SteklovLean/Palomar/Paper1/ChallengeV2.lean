module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Nat.Basic

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Paper 1, Theorem main_body: a self-contained statement

Only Mathlib is imported. All analytic assertions occur in the conclusion.
The scalar field and the physical boundary L² space are real.
See docs/conformal/PALOMAR_SEMANTIC_AUDIT.md for conventions and bridges.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace Palomar.Paper1

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Coeff := EuclideanSpace ℝ (Fin 3)
abbrev DataSpace := Coeff × Coeff
abbrev I := 𝓡∂ 2

def planeBasis (i : Fin 2) : Plane := EuclideanSpace.single i 1

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- The induced metric in a genuine interior chart, with no supplied solver. -/
def chartMetric (F : M → Ambient) (p : M) (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ inner ℝ
    (fderiv ℝ (F ∘ (extChartAt I p).symm) x (planeBasis i))
    (fderiv ℝ (F ∘ (extChartAt I p).symm) x (planeBasis j))

/-- Coordinate divergence formula for Δg, used only at interior points. -/
def laplacianAt (F : M → Ambient) (u : M → ℝ) (p : M) : ℝ :=
  let a := (extChartAt I p) p
  let flux := fun (x : Plane) (i : Fin 2) ↦
    Real.sqrt (chartMetric F p x).det *
      ∑ j, (chartMetric F p x)⁻¹ i j *
        fderiv ℝ (u ∘ (extChartAt I p).symm) x (planeBasis j)
  (∑ i, fderiv ℝ (fun x ↦ flux x i) a (planeBasis i)) /
    Real.sqrt (chartMetric F p a).det

def Harmonic (F : M → Ambient) (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ p ∉ I.boundary M, laplacianAt F u p = 0

/-- The end is an open subset of the original surface. -/
structure GraphEnd (F : M → Ambient) where
  radius : ℝ
  radius_pos : 0 < radius
  height : Plane → ℝ
  smooth : ContDiffOn ℝ ∞ height {x | radius < ‖x‖}
  slope_bound : ∃ C : ℝ, ∀ x, radius < ‖x‖ → ‖fderiv ℝ height x‖ ≤ C
  frame : Ambient ≃ᵃⁱ[ℝ] Ambient
  source : Set M
  source_open : IsOpen source
  chart : {x : Plane // radius < ‖x‖} ≃ₜ source
  graph_eq : ∀ x, frame (F (chart x)) =
    (fun i : Fin 3 ↦ if h : i.val < 2 then (x : Plane) ⟨i.val, h⟩ else height x)
  A : ℝ
  B : ℝ
  C : Plane
  remainder_bound : ∀ k : ℕ, ∃ D : ℝ, ∃ R : ℝ, ∀ x : Plane, R < ‖x‖ →
    ‖iteratedFDeriv ℝ k
      (fun y : Plane ↦ height y - A * Real.log ‖y‖ - B - inner ℝ C y / ‖y‖ ^ 2) x‖ ≤
      D / ‖x‖ ^ (k + 2)

/-- The geometric hypotheses of main_body. There are no analytic conclusions
or chosen harmonic/Poisson operators among these fields. -/
structure Surface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] where
  position : M → Ambient
  smooth : ContMDiff I 𝓘(ℝ, Ambient) ∞ position
  immersion : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, Ambient) position p)
  embedding : Topology.IsEmbedding position
  proper : IsProperMap position
  exterior : ∀ p, 1 ≤ ‖position p‖
  boundary_eq : ∀ p, p ∈ I.boundary M ↔ ‖position p‖ = 1
  minimal : ∀ i : Fin 3, Harmonic position (fun p ↦ position p i)
  free_boundary : ∀ p ∈ I.boundary M,
    ∃ v : TangentSpace I p, mfderiv I 𝓘(ℝ, Ambient) position p v = -position p
  boundary_compact : IsCompact (I.boundary M)
  component_boundary : ∀ p : M, ∃ b ∈ connectedComponent p, b ∈ I.boundary M
  graphEnd : GraphEnd position
  core : Set M
  core_compact : IsCompact core
  boundary_core : I.boundary M ⊆ core
  end_complement : graphEnd.source = coreᶜ

variable (S : Surface M)

abbrev Boundary := {p : M // p ∈ I.boundary M}

def boundaryPosition : Boundary (M := M) → Ambient := fun p ↦ S.position p

/-- Physical length is characterized by the arclength formula on every
smooth regular parametrization of the actual embedded boundary. -/
def IsLength [MeasurableSpace (Boundary (M := M))]
    (ν : Measure (Boundary (M := M))) : Prop :=
  ∀ γ : OpenPartialHomeomorph ℝ (Boundary (M := M)),
    ContDiffOn ℝ ∞ (boundaryPosition S ∘ γ) γ.source →
    (∀ t ∈ γ.source, deriv (boundaryPosition S ∘ γ) t ≠ 0) →
    ν.restrict γ.target = Measure.map γ
      ((volume.restrict γ.source).withDensity
        (fun t ↦ ENNReal.ofReal ‖deriv (boundaryPosition S ∘ γ) t‖))

/-- A genuine conformal coordinate on the unique end. This is existential
output of the geometric theorem, never a hypothesis on the surface. -/
structure Puncture where
  radius : ℝ
  radius_pos : 0 < radius
  chart : OpenPartialHomeomorph M ℂ
  target_eq : chart.target = Metric.ball 0 radius \ {0}
  smooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ chart.symm chart.target
  away_boundary : Disjoint chart.source (I.boundary M)
  core : Set M
  core_compact : IsCompact core
  complement : chart.source = coreᶜ
  infinity : ∀ p : M, ∃ δ : ℝ, 0 < δ ∧ δ < radius ∧
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ chart.source → δ ≤ ‖chart q‖
  truncations : ∀ δ : ℝ, 0 < δ → δ < radius →
    IsCompact (core ∪ {p ∈ chart.source | δ ≤ ‖chart p‖})
  factor : M → ℝ
  factor_pos : ∀ p ∈ chart.source, 0 < factor p
  factor_smooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ factor chart.source
  conformal : ∀ p ∈ chart.source, ∀ v w : TangentSpace I p,
    inner ℝ (show Ambient from mfderiv I 𝓘(ℝ, Ambient) S.position p v)
        (show Ambient from mfderiv I 𝓘(ℝ, Ambient) S.position p w) =
      factor p * inner ℝ (show ℂ from mfderiv I 𝓘(ℝ, ℂ) chart p v)
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) chart p w)

variable (P : Puncture S)

def principal (c : Coeff) (z : ℂ) : ℝ :=
  -c 0 * Real.log ‖z‖ + c 1 * (z⁻¹).re + c 2 * (z⁻¹).im

def Admissible (u : M → ℝ) : Prop :=
  Harmonic S.position u ∧ ∃ c : Coeff, ∃ B : ℝ,
    ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < P.radius / 2 →
      |u (P.chart.symm z) - principal c z| ≤ B

/-- The regular jet convention is d₀=v(0), d₁=∂x v(0), d₂=−∂y v(0).
The minus sign is the imaginary part of 2∂ζ v. -/
def HasData (u : M → ℝ) (q : DataSpace) : Prop :=
  ∃ v : ℂ → ℝ, ContDiffOn ℝ ∞ v (Metric.ball 0 P.radius) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) P.radius,
      fderiv ℝ (fun z ↦ fderiv ℝ v z (1 : ℂ)) z (1 : ℂ) +
        fderiv ℝ (fun z ↦ fderiv ℝ v z Complex.I) z Complex.I = 0) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < P.radius →
      u (P.chart.symm z) = principal q.1 z + v z) ∧
    q.2 0 = v 0 ∧ q.2 1 = fderiv ℝ v 0 (1 : ℂ) ∧
      q.2 2 = -fderiv ℝ v 0 Complex.I

def kernelData : Set DataSpace :=
  {q | ∃ u : M → ℝ, Admissible S P u ∧
    (∀ p : Boundary (M := M), u p = 0) ∧ HasData S P u q}

def omega (x y : DataSpace) : ℝ :=
  2 * Real.pi * (inner ℝ x.1 y.2 - inner ℝ x.2 y.1)

def Normalization (L : Submodule ℝ DataSpace) : Prop :=
  (∀ x ∈ L, ∀ y ∈ L, omega x y = 0) ∧ Module.finrank ℝ L = 3 ∧
    ∀ q : DataSpace, ∃! xy : DataSpace × DataSpace,
      xy.1 ∈ kernelData S P ∧ xy.2 ∈ L ∧ q = xy.1 + xy.2

/-- Physical outward derivative; the tangent vector is fixed by dF(ν)=−F. -/
def HasNormal (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) : Prop :=
  ∃ v : TangentSpace I (p : M),
    mfderiv I 𝓘(ℝ, Ambient) S.position p v = -S.position p ∧
      mfderiv I 𝓘(ℝ, ℝ) u p v = a

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (ν : Measure (Boundary (M := M)))

abbrev BoundaryL2 := Lp ℝ 2 ν

def Trace (u : M → ℝ) (f : BoundaryL2 (M := M) ν) : Prop :=
  ∀ᵐ p ∂ν, f p = u p

def SmoothBoundary (f : Boundary (M := M) → ℝ) : Prop :=
  ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ ∀ p, f p = u p

def Extension (L : Submodule ℝ DataSpace) (f : Boundary (M := M) → ℝ)
    (u : M → ℝ) : Prop :=
  Admissible S P u ∧ (∀ p : Boundary (M := M), u p = f p) ∧ ∃ q ∈ L, HasData S P u q

def smoothGraph (L : Submodule ℝ DataSpace) : Set (BoundaryL2 (M := M) ν × BoundaryL2 (M := M) ν) :=
  {fg | ∃ u : M → ℝ, Admissible S P u ∧ Trace ν u fg.1 ∧
    (∃ q ∈ L, HasData S P u q) ∧ ∀ᵐ p ∂ν, HasNormal S u p (fg.2 p)}

/-- The realization is the closure of the literal smooth normalized graph,
not an unrelated self-adjoint operator supplied as an input. -/
def Realizes (L : Submodule ℝ DataSpace)
    (A : BoundaryL2 (M := M) ν →ₗ.[ℝ] BoundaryL2 (M := M) ν) : Prop :=
  (∀ f, SmoothBoundary f → ∃! u, Extension S P L f u) ∧
    (A.graph : Set (BoundaryL2 (M := M) ν × BoundaryL2 (M := M) ν)) =
      closure (smoothGraph S P ν L)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def IsEigenvector (A : H →ₗ.[ℝ] H) (t : ℝ) (f : H) : Prop :=
  f ≠ 0 ∧ ∃ hf : f ∈ A.domain, A ⟨f, hf⟩ = t • f

def eigenspace (A : H →ₗ.[ℝ] H) (t : ℝ) : Submodule ℝ A.domain :=
  LinearMap.ker (A.toFun - t • A.domain.subtype)

structure Resolvent (A : H →ₗ.[ℝ] H) (t : ℝ) where
  inverse : H →L[ℝ] H
  mem : ∀ f, inverse f ∈ A.domain
  right : ∀ f, A ⟨inverse f, mem f⟩ - t • inverse f = f
  left : ∀ f : A.domain, inverse (A f - t • (f : H)) = f

def realSpectrum (A : H →ₗ.[ℝ] H) : Set ℝ :=
  {t | ¬ Nonempty (Resolvent A t)}

/-- Complete eigenbasis, exact multiplicities, bounded below and tending to
+∞; the spectrum is the complement of the bounded-inverse resolvent set. -/
def Spectral (A : H →ₗ.[ℝ] H) : Prop :=
  IsSelfAdjoint A ∧
    (∃ t : ℝ, ∃ R : Resolvent A t, IsCompactOperator (R.inverse : H → H)) ∧
    ∃ σ : ℕ → ℝ, ∃ b : HilbertBasis ℕ ℝ H,
      Monotone σ ∧ Tendsto σ atTop atTop ∧ BddBelow (range σ) ∧
      range σ = realSpectrum A ∧
      (∀ n, IsEigenvector A (σ n) (b n)) ∧
      (∀ t : ℝ, Finite {n : ℕ // σ n = t} ∧
        Nat.card {n : ℕ // σ n = t} = Module.finrank ℝ (eigenspace A t))

def Nonplanar : Prop :=
  ¬ ∃ a : Ambient, a ≠ 0 ∧ ∀ p : M, inner ℝ a (S.position p) = 0

/-- Coordinate compatibility concerns the actual coordinate traces. -/
def Compatible (A : BoundaryL2 (M := M) ν →ₗ.[ℝ] BoundaryL2 (M := M) ν) : Prop :=
  ∀ i : Fin 3, ∃ f : BoundaryL2 (M := M) ν,
    Trace ν (fun p ↦ S.position p i) f ∧ IsEigenvector A (-1) f

/-- Both parts of main_body, for every valid puncture coordinate.
Uniqueness ranges over all compatible normalizations, without a spectral
restriction on the candidates. -/
def Conclusion : Prop :=
  (∀ L, Normalization S P L → ∃ A, Realizes S P ν L A ∧ Spectral A) ∧
    (Nonplanar S →
      (∃! L : Submodule ℝ DataSpace,
        Normalization S P L ∧ ∃ A, Realizes S P ν L A ∧ Compatible S ν A) ∧
      (∀ L, Normalization S P L → ∀ A, Realizes S P ν L A → Compatible S ν A →
        {t ∈ realSpectrum A | t < 0} = {-1} ∧
          Module.finrank ℝ (eigenspace A (-1)) = 3))

/-- The challenge proposition. The measure and conformal coordinates are
constructed outputs; the input is solely the embedded exterior geometry. -/
def Statement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
    (S : Surface M),
    letI : MeasurableSpace (Boundary (M := M)) := borel _
    ∃ ν : Measure (Boundary (M := M)), IsFiniteMeasure ν ∧ IsLength S ν ∧
      Nonempty (Puncture S) ∧ ∀ P : Puncture S, Conclusion S P ν

/-- The full geometric main theorem; this is the sole author-authorized
Challenge placeholder. The Solution must prove this exact proposition. -/
theorem main_body : Palomar.Paper1.Statement := by
  sorry

end Palomar.Paper1

/-! Draft V2. The entire V1 declaration block above is retained verbatim. -/
namespace Palomar.Paper1.V2

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

abbrev Tensor := ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ

def metricInChart (g : Tensor (M := M)) (p : M) (x : Plane)
    (i j : Fin 2) : ℝ :=
  g ((extChartAt I p).symm x)
    (mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (Set.range I) x (planeBasis i))
    (mfderivWithin 𝓘(ℝ, Plane) I (extChartAt I p).symm (Set.range I) x (planeBasis j))

/-- Positive symmetric tensor, smooth up to the boundary in every actual chart. -/
structure Metric where
  tensor : Tensor (M := M)
  symmetric : ∀ p v w, tensor p v w = tensor p w v
  positive : ∀ p v, v ≠ 0 → 0 < tensor p v v
  smooth : ∀ p i j, ContDiffOn ℝ ∞
    (fun x ↦ metricInChart tensor p x i j) (extChartAt I p).target

def laplace (g : Metric (M := M)) (u : M → ℝ) (p : M) : ℝ :=
  let a := (extChartAt I p) p
  let mat : Plane → Matrix (Fin 2) (Fin 2) ℝ := fun x i j ↦ metricInChart g.tensor p x i j
  let flux := fun (x : Plane) (i : Fin 2) ↦
    Real.sqrt (Matrix.det (mat x)) * ∑ j, (mat x)⁻¹ i j *
      fderiv ℝ (u ∘ (extChartAt I p).symm) x (planeBasis j)
  (∑ i, fderiv ℝ (fun x ↦ flux x i) a (planeBasis i)) / Real.sqrt (Matrix.det (mat a))

def IsHarmonic (g : Metric (M := M)) (u : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ, ℝ) ∞ u ∧ ∀ p ∉ I.boundary M, laplace g u p = 0

/-- Definition intrinsic_end in puncture coordinates; all mixed derivatives controlled. -/
structure RegularEnd (g : Metric (M := M)) where
  t₀ : ℝ
  chart : OpenPartialHomeomorph M ℂ
  target : chart.target = Metric.ball 0 (Real.exp (-t₀)) \ {0}
  smooth : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ chart.symm chart.target
  away_boundary : Disjoint chart.source (I.boundary M)
  infinity : ∀ p : M, ∃ δ : ℝ, 0 < δ ∧ δ < Real.exp (-t₀) ∧
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ chart.source → δ ≤ ‖chart q‖
  factor : ℂ → ℝ
  factor_pos : ∀ z ∈ chart.target, 0 < factor z
  factor_smooth : ContDiffOn ℝ ∞ factor chart.target
  conformal : ∀ p ∈ chart.source, ∀ v w : TangentSpace I p,
    g.tensor p v w = factor (chart p) *
      inner ℝ (show ℂ from mfderiv I 𝓘(ℝ, ℂ) chart p v)
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) chart p w)
  multiplicity : ℕ
  multiplicity_pos : 0 < multiplicity
  leading : ℝ
  leading_pos : 0 < leading
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  error : ℝ → ℝ → ℝ
  error_smooth : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ error x.1 x.2) {x | t₀ < x.1}
  expansion : ∀ t : ℝ, t₀ < t → ∀ θ : ℝ,
    factor (Complex.exp (-((t : ℂ) + Complex.I * (θ : ℂ)))) * Real.exp (-2*t) =
      leading * Real.exp (2*(multiplicity : ℝ)*t) * (1 + error t θ)
  error_bounds : ∀ i j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t₀ < t → ∀ θ,
    |iteratedDeriv i (fun s ↦ iteratedDeriv j (error s) θ) t| ≤ C * Real.exp (-epsilon*t)

/-- Only intrinsic geometric inputs; no harmonic solvers or spectral assertions. -/
structure Geometry (L : ℕ) where
  metric : Metric (M := M)
  ends : Fin L → RegularEnd metric
  ends_pos : 0 < L
  disjoint : Pairwise (fun i j ↦ Disjoint (ends i).chart.source (ends j).chart.source)
  core : Set M
  core_compact : IsCompact core
  boundary_core : I.boundary M ⊆ core
  complement : coreᶜ = ⋃ j, (ends j).chart.source
  truncations : ∀ δ : ℝ, 0 < δ →
    (∀ j, δ < Real.exp (-(ends j).t₀)) →
    IsCompact (core ∪ ⋃ j, {p ∈ (ends j).chart.source | δ ≤ ‖(ends j).chart p‖})
  component_boundary : ∀ p : M, ∃ b ∈ connectedComponent p, b ∈ I.boundary M

variable {L : ℕ} (G : Geometry (M := M) L) (order : Fin L → ℕ)

abbrev Modes := Σ j : Fin L, Fin (2 * order j + 1)
abbrev Coefficients := EuclideanSpace ℝ (Modes order)
abbrev Data := Coefficients order × Coefficients order

def modeCount : ℕ := ∑ j, (2 * order j + 1)

def principalPart (c : Coefficients order) (j : Fin L) (z : ℂ) : ℝ :=
  -c ⟨j, 0⟩ * Real.log ‖z‖ + ∑ m : Fin (order j),
    (c ⟨j, ⟨2*m.val+1, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left m.isLt (by decide)) 1⟩⟩ * (z⁻¹ ^ (m.val+1)).re +
    c ⟨j, ⟨2*m.val+2, Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_succ 2 m.val).symm) (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt m.isLt)))⟩⟩ * (z⁻¹ ^ (m.val+1)).im)

def Admissible (u : M → ℝ) : Prop :=
  IsHarmonic G.metric u ∧ ∃ c : Coefficients order, ∀ j, ∃ B : ℝ, ∀ z : ℂ,
    0 < ‖z‖ → ‖z‖ < Real.exp (-(G.ends j).t₀)/2 →
      |u ((G.ends j).chart.symm z) - principalPart order c j z| ≤ B

def complexPartial (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ v z 1 : ℂ) - Complex.I * (fderiv ℝ v z Complex.I : ℂ)

def regularJet (m : ℕ) (v : ℂ → ℝ) : ℂ :=
  (@iteratedDeriv ℂ _ ℂ _ RCLike.innerProductSpace.toNormedSpace m (complexPartial v) 0) /
    (m.factorial : ℂ)

/-- Canonical jet formula 2/(j-1)! ∂ζ^j, with the same imaginary sign as V1. -/
def HasData (u : M → ℝ) (q : Data order) : Prop :=
  ∀ j, ∃ v : ℂ → ℝ,
    ContDiffOn ℝ ∞ v (Metric.ball 0 (Real.exp (-(G.ends j).t₀))) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-(G.ends j).t₀)),
      fderiv ℝ (fun z ↦ fderiv ℝ v z (1 : ℂ)) z (1 : ℂ) +
        fderiv ℝ (fun z ↦ fderiv ℝ v z Complex.I) z Complex.I = 0) ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < Real.exp (-(G.ends j).t₀) →
      u ((G.ends j).chart.symm z) = principalPart order q.1 j z + v z) ∧
    q.2 ⟨j, 0⟩ = v 0 ∧ ∀ m : Fin (order j),
      q.2 ⟨j, ⟨2*m.val+1, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left m.isLt (by decide)) 1⟩⟩ = (regularJet m.val v).re ∧
      q.2 ⟨j, ⟨2*m.val+2, Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.mul_succ 2 m.val).symm) (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt m.isLt)))⟩⟩ = (regularJet m.val v).im

def kernelData : Set (Data order) :=
  {q | ∃ u : M → ℝ, Admissible G order u ∧
    (∀ p : Boundary (M := M), u p = 0) ∧ HasData G order u q}

def omega (x y : Data order) : ℝ :=
  2 * Real.pi * (inner ℝ x.1 y.2 - inner ℝ x.2 y.1)

def IsLagrangian (W : Submodule ℝ (Data order)) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, omega order x y = 0) ∧ Module.finrank ℝ W = modeCount order

def Normalization (W : Submodule ℝ (Data order)) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, omega order x y = 0) ∧
    Module.finrank ℝ W = modeCount order ∧
    ∀ q : Data order, ∃! xy : Data order × Data order,
      xy.1 ∈ kernelData G order ∧ xy.2 ∈ W ∧ q = xy.1 + xy.2

/-- The unique unit outward normal, specified by the actual boundary chart. -/
def IsConormal (p : Boundary (M := M)) (v : TangentSpace I (p : M)) : Prop :=
  G.metric.tensor p v v = 1 ∧
    (∀ w : TangentSpace I (p : M),
      (show Plane from mfderiv I 𝓘(ℝ, Plane) (extChartAt I (p : M)) p w) 0 = 0 →
        G.metric.tensor p v w = 0) ∧
    (show Plane from mfderiv I 𝓘(ℝ, Plane) (extChartAt I (p : M)) p v) 0 < 0

def HasNormal (u : M → ℝ) (p : Boundary (M := M)) (a : ℝ) : Prop :=
  ∃ v : TangentSpace I (p : M), IsConormal G p v ∧ mfderiv I 𝓘(ℝ, ℝ) u p v = a

def velocity (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) (t : ℝ) :
    TangentSpace I (γ t : M) :=
  mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ (γ t : M)) t (1 : ℝ)

def RegularCurve (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ ↦ (γ t : M)) γ.source ∧
    ∀ t ∈ γ.source, velocity γ t ≠ 0

def speed (γ : OpenPartialHomeomorph ℝ (Boundary (M := M))) (t : ℝ) : ℝ :=
  Real.sqrt (G.metric.tensor (γ t) (velocity γ t) (velocity γ t))

variable [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]
  (ν : Measure (Boundary (M := M)))

def IsLength : Prop :=
  ∀ γ : OpenPartialHomeomorph ℝ (Boundary (M := M)), RegularCurve γ →
    ν.restrict γ.target = Measure.map γ ((volume.restrict γ.source).withDensity
      (fun t ↦ ENNReal.ofReal (speed G γ t)))

/-- Chartwise weak H¹; the weak derivative is local to each chart, so no
orientation of the boundary is chosen. -/
def IsH1 (f : BoundaryL2 (M := M) ν) : Prop :=
  ∀ γ : OpenPartialHomeomorph ℝ (Boundary (M := M)), RegularCurve γ →
    ∃ h : ℝ → ℝ,
      (∀ K : Set ℝ, IsCompact K → K ⊆ γ.source → MemLp h 2 (volume.restrict K)) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ γ.source →
        (∫ t in γ.source, f (γ t) * deriv φ t) = -(∫ t in γ.source, h t * φ t)

def Extension (W : Submodule ℝ (Data order)) (f : Boundary (M := M) → ℝ)
    (u : M → ℝ) : Prop :=
  Admissible G order u ∧ (∀ p : Boundary (M := M), u p = f p) ∧
    ∃ q ∈ W, HasData G order u q

def smoothGraph (W : Submodule ℝ (Data order)) :
    Set (BoundaryL2 (M := M) ν × BoundaryL2 (M := M) ν) :=
  {fg | ∃ u : M → ℝ, Admissible G order u ∧ Trace ν u fg.1 ∧
    (∃ q ∈ W, HasData G order u q) ∧ ∀ᵐ p ∂ν, HasNormal G u p (fg.2 p)}

def Realizes (W : Submodule ℝ (Data order))
    (A : BoundaryL2 (M := M) ν →ₗ.[ℝ] BoundaryL2 (M := M) ν) : Prop :=
  (∀ f, SmoothBoundary f → ∃! u, Extension G order W f u) ∧
    (A.graph : Set (BoundaryL2 (M := M) ν × BoundaryL2 (M := M) ν)) =
      closure (smoothGraph G order ν W)

def IntrinsicConclusion : Prop :=
  (∃ W, Normalization G order W) ∧ ∀ W, Normalization G order W →
    ∃ A, Realizes G order ν W A ∧ Spectral A ∧ ∀ f, f ∈ A.domain ↔ IsH1 ν f

/-- Extrinsic hypotheses in arbitrary dimension; the metric is the actual pullback. -/
structure Exterior (n : ℕ) where
  position : M → EuclideanSpace ℝ (Fin n)
  smooth : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ position
  immersion : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) position p)
  proper : IsProperMap position
  induced : ∀ p v w, G.metric.tensor p v w =
    inner ℝ (show EuclideanSpace ℝ (Fin n) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) position p v)
      (show EuclideanSpace ℝ (Fin n) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) position p w)
  exterior : ∀ p, 1 ≤ ‖position p‖
  boundary_eq : ∀ p, p ∈ I.boundary M ↔ ‖position p‖ = 1
  minimal : ∀ i : Fin n, IsHarmonic G.metric (fun p ↦ position p i)
  free_boundary : ∀ p : Boundary (M := M), ∃ v : TangentSpace I (p : M),
    IsConormal G p v ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) position p v = -position p

variable {n : ℕ} (S : Exterior G n)

def X : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {a | Admissible G order (fun p ↦ inner ℝ a (S.position p))}

def X₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {a | a ∈ X G order S ∧ ∀ p, inner ℝ a (S.position p) = 0}

def coordinateRank : ℕ := Module.finrank ℝ (X G order S) - Module.finrank ℝ (X₀ G order S)

def coordinateData : Set (Data order) :=
  {q | ∃ a ∈ X G order S, HasData G order (fun p ↦ inner ℝ a (S.position p)) q}

def Compatible (A : BoundaryL2 (M := M) ν →ₗ.[ℝ] BoundaryL2 (M := M) ν) : Prop :=
  ∀ a ∈ X G order S, ∃ f : BoundaryL2 (M := M) ν,
    Trace ν (fun p ↦ inner ℝ a (S.position p)) f ∧
      ∃ hf : f ∈ A.domain, A ⟨f, hf⟩ = -f

def Symmetric (B : Coefficients order →ₗ[ℝ] Coefficients order) : Prop :=
  ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)

def MatrixRelation (Q B : Coefficients order →ₗ[ℝ] Coefficients order)
    (W : Submodule ℝ (Data order)) : Prop :=
  ∀ q, q ∈ W ↔ q.1 = (-(2 * Real.pi)) • B (q.2 - Q q.1)

def CoordinateConclusion : Prop :=
  (↑(X G order S) : Set _) = {a | Admissible G order (fun p ↦ inner ℝ a (S.position p))} ∧
  (↑(X₀ G order S) : Set _) = {a | a ∈ X G order S ∧ ∀ p, inner ℝ a (S.position p) = 0} ∧
  ∃ V : Submodule ℝ (Data order), (V : Set _) = coordinateData G order S ∧
    Module.finrank ℝ V = coordinateRank G order S ∧
    (∀ x ∈ V, ∀ y ∈ V, omega order x y = 0) ∧
    (V : Set _) ∩ kernelData G order = {0} ∧
    coordinateRank G order S ≤ modeCount order ∧ coordinateRank G order S ≤ n ∧
    (IsLagrangian order V ↔ coordinateRank G order S = modeCount order) ∧
    (modeCount order > n → ¬ IsLagrangian order V) ∧
    (∀ W, Normalization G order W → (V ≤ W ↔
      ∃ A, Realizes G order ν W A ∧ Compatible G order ν S A)) ∧
    ∃ Q : Coefficients order →ₗ[ℝ] Coefficients order, Symmetric order Q ∧
      kernelData G order = {q | q.2 = Q q.1} ∧
      ∃ family : AffineSubspace ℝ (Coefficients order →ₗ[ℝ] Coefficients order),
        (family : Set (Coefficients order →ₗ[ℝ] Coefficients order)).Nonempty ∧
        Module.finrank ℝ family.direction =
          (modeCount order - coordinateRank G order S) *
            (modeCount order - coordinateRank G order S + 1) / 2 ∧
        (∀ B, B ∈ family ↔ Symmetric order B ∧ ∃ W, Normalization G order W ∧
          V ≤ W ∧ MatrixRelation order Q B W) ∧
        (∀ W, (Normalization G order W ∧ V ≤ W) ↔
          ∃! B, B ∈ family ∧ MatrixRelation order Q B W) ∧
        (∀ W, Normalization G order W → V ≤ W → ∀ A, Realizes G order ν W A →
          (∀ a ∈ X G order S, ∃ f : BoundaryL2 (M := M) ν,
            Trace ν (fun p ↦ inner ℝ a (S.position p)) f ∧
              ∃ hf : f ∈ A.domain, A ⟨f, hf⟩ = -f) ∧
          coordinateRank G order S ≤ Module.finrank ℝ (eigenspace A (-1))) ∧
        (coordinateRank G order S = modeCount order →
          (∃! W : Submodule ℝ (Data order), Normalization G order W ∧
            ∃ A, Realizes G order ν W A ∧ Compatible G order ν S A) ∧
          ∀ W, Normalization G order W → ∀ A, Realizes G order ν W A →
            Compatible G order ν S A →
            {t ∈ realSpectrum A | t < 0} = {-1} ∧
              Module.finrank ℝ (eigenspace A (-1)) = modeCount order)

/-- Intrinsic discreteness plus all coordinate clauses, not the ΨDO/counting clauses. -/
def CodimensionStatement : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
    (L : ℕ) (G : Geometry (M := M) L) (order : Fin L → ℕ), (∀ j, 1 ≤ order j) →
    letI : MeasurableSpace (Boundary (M := M)) := borel _
    ∃ ν : Measure (Boundary (M := M)), IsFiniteMeasure ν ∧ IsLength G ν ∧
      IntrinsicConclusion G order ν ∧ ∀ n : ℕ, ∀ S : Exterior G n,
        CoordinateConclusion G order ν S

/-- The exact EFS₂,₁ image; the angle is periodic but the image is a subtype. -/
def efsScale (T : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.sinh T ^ 2 + Real.cosh (2*T) ^ 2)

def efsPosition (T t θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![efsScale T * 2 * Real.sinh t * Real.cos θ,
    efsScale T * 2 * Real.sinh t * Real.sin θ,
    efsScale T * Real.cosh (2*t) * Real.cos (2*θ),
    efsScale T * Real.cosh (2*t) * Real.sin (2*θ)]

abbrev EFSImage (T : ℝ) := {y : EuclideanSpace ℝ (Fin 4) //
  ∃ t : ℝ, T ≤ t ∧ ∃ θ : ℝ, y = efsPosition T t θ}

/-- Nonemptiness of the literal geometric hypothesis class, with N=3 and k=2. -/
def FraserSargentStatement : Prop :=
  ∃ T : ℝ, 0 < T ∧ 2 * Real.tanh T * Real.tanh (2*T) = 1 ∧
    Nonempty (EFSImage T) ∧
    ∃ charts : ChartedSpace (EuclideanHalfSpace 2) (EFSImage T),
      letI := charts
      ∃ smooth : IsManifold I ∞ (EFSImage T),
        letI := smooth
        ∃ G : Geometry (M := EFSImage T) 1, ∃ S : Exterior G 4,
          (∀ p, S.position p = p.val) ∧
          (G.ends 0).multiplicity = 2 ∧ modeCount (fun _ : Fin 1 ↦ 1) = 3 ∧
          (↑(X G (fun _ ↦ 1) S) : Set _) = {a : EuclideanSpace ℝ (Fin 4) | a 2 = 0 ∧ a 3 = 0} ∧
          coordinateRank G (fun _ ↦ 1) S = 2

end Palomar.Paper1.V2

namespace Palomar.Paper1
/-- Draft target 2: full codim_coord_eigen and the stated intrinsic spectral part. -/
theorem codimension : V2.CodimensionStatement := by
  sorry

/-- Draft target 3: a concrete EFS₂,₁ satisfies the hypotheses of target 2. -/
theorem fraser_sargent : V2.FraserSargentStatement := by
  sorry
end Palomar.Paper1
