module

public import SteklovLean.HigherCodimensionConformalExteriorFBMS
public import SteklovLean.ConformalArticleAsymptoticExtraction

@[expose] public section

/-!
# Admissible ambient directions in arbitrary codimension

This file encodes the spaces `X` and `X₀` used in
`thm:codim_coord_eigen` directly from the literal harmonic space of the
conformal article.  No growth conclusion is assumed: a direction belongs to
`X` exactly when its actual function `ell_a = <a,F>` belongs to the chosen
varying-order harmonic space.

The construction is independent of the later spectral realization.  It
provides the linear coordinate family on `X`, identifies `X₀` with its
kernel, proves the rank-nullity formula defining `k`, and proves `k ≤ n`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.HigherCodimensionAdmissibleCoordinates

open ConformalArticleAsymptoticExtraction
open ConformalVariableOrderAsymptoticData
open HigherCodimensionConformalCoordinateHarmonic
open HigherCodimensionImmersionCoordinates

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {M J : Type*}
  [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The actual family `a ↦ ell_a = <a,F>` as a linear map into scalar
functions on the immersed surface. -/
def ambientLinearCoordinates (F : C2Immersion n (M := M) (𝓡∂ 2)) :
    AmbientN n →ₗ[ℝ] (M → ℝ) where
  toFun := linearCoordinate F
  map_add' a b := by
    funext q
    simp only [linearCoordinate_apply, Pi.add_apply]
    exact inner_add_left a b (F.toFun q)
  map_smul' r a := by
    funext q
    simp only [linearCoordinate_apply, Pi.smul_apply, smul_eq_mul]
    exact real_inner_smul_left a (F.toFun q) r

@[simp] theorem ambientLinearCoordinates_apply
    (F : C2Immersion n (M := M) (𝓡∂ 2)) (a : AmbientN n) :
    ambientLinearCoordinates F a = linearCoordinate F a :=
  rfl

/-- The paper's admissible direction space
`X = {a : R^n | ell_a ∈ H}` at the selected end orders. -/
def AdmissibleDirections
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ (AmbientN n) :=
  (HarmonicSpace order G).comap (ambientLinearCoordinates F)

@[simp] theorem mem_admissibleDirections_iff
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (a : AmbientN n) :
    a ∈ AdmissibleDirections F order G ↔
      linearCoordinate F a ∈ HarmonicSpace order G :=
  Iff.rfl

/-- The actual admissible coordinate function, with its membership proof in
the literal article harmonic space. -/
def coordinate
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    AdmissibleDirections F order G →ₗ[ℝ] HarmonicSpace order G :=
  ((ambientLinearCoordinates F).domRestrict
      (AdmissibleDirections F order G)).codRestrict
    (HarmonicSpace order G) fun a ↦ a.property

@[simp] theorem coordinate_coe
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (a : AdmissibleDirections F order G) :
    (coordinate F order G a : M → ℝ) = linearCoordinate F a.1 :=
  rfl

/-- The paper's `X₀`: admissible directions whose ambient linear coordinate
vanishes identically. -/
def VanishingDirections
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ (AdmissibleDirections F order G) :=
  LinearMap.ker (coordinate F order G)

@[simp] theorem mem_vanishingDirections_iff
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (a : AdmissibleDirections F order G) :
    a ∈ VanishingDirections F order G ↔ linearCoordinate F a.1 = 0 := by
  change coordinate F order G a = 0 ↔ _
  constructor <;> intro h
  · exact congrArg Subtype.val h
  · exact Subtype.ext h

/-- The actual vector space of distinct admissible coordinate functions. -/
def CoordinateFunctionSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) : Submodule ℝ (HarmonicSpace order G) :=
  LinearMap.range (coordinate F order G)

/-- Rank-nullity gives exactly the integer called `k` in the article. -/
theorem finrank_coordinateFunctionSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    Module.finrank ℝ (CoordinateFunctionSpace F order G) =
      Module.finrank ℝ (AdmissibleDirections F order G) -
        Module.finrank ℝ (VanishingDirections F order G) := by
  have h := LinearMap.finrank_range_add_finrank_ker (coordinate F order G)
  change Module.finrank ℝ (CoordinateFunctionSpace F order G) +
      Module.finrank ℝ (VanishingDirections F order G) =
        Module.finrank ℝ (AdmissibleDirections F order G) at h
  omega

/-- There can be at most `n` independent ambient linear coordinate
functions, regardless of the selected end orders. -/
theorem finrank_coordinateFunctionSpace_le_ambient
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    Module.finrank ℝ (CoordinateFunctionSpace F order G) ≤ n := by
  calc
    Module.finrank ℝ (CoordinateFunctionSpace F order G) ≤
        Module.finrank ℝ (AdmissibleDirections F order G) :=
      (coordinate F order G).finrank_range_le
    _ ≤ Module.finrank ℝ (AmbientN n) :=
      Submodule.finrank_le (AdmissibleDirections F order G)
    _ = n := by simp [AmbientN]

/-- Asymptotic data of all admissible ambient coordinates.  This is the
literal subspace denoted `V = {q(ell_a) : a ∈ X}` in the theorem. -/
def CoordinateDataSpace
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    Submodule ℝ (Data J order) :=
  LinearMap.range ((asymptoticDataMap order G).comp (coordinate F order G))

theorem mem_coordinateDataSpace_iff
    (F : C2Immersion n (M := M) (𝓡∂ 2))
    (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R)
    (z : Data J order) :
    z ∈ CoordinateDataSpace F order G ↔
      ∃ a : AdmissibleDirections F order G,
        asymptoticDataMap order G (coordinate F order G a) = z :=
  Iff.rfl

end SteklovLean.HigherCodimensionAdmissibleCoordinates

/-! Axiom audit. -/

/-- info: 'SteklovLean.HigherCodimensionAdmissibleCoordinates.finrank_coordinateFunctionSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionAdmissibleCoordinates.finrank_coordinateFunctionSpace

/-- info: 'SteklovLean.HigherCodimensionAdmissibleCoordinates.finrank_coordinateFunctionSpace_le_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionAdmissibleCoordinates.finrank_coordinateFunctionSpace_le_ambient
