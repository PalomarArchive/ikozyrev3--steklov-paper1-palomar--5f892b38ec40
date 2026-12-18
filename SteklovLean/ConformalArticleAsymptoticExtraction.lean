module

public import SteklovLean.ConformalArticleHarmonicStructure
public import SteklovLean.ConformalRegularCoefficientExtraction

@[expose] public section

/-!
# Full asymptotic-data extraction on the literal article space

This module joins the canonical principal-coefficient map with the Taylor
coefficient extractor for the removable regular part.  The resulting map
`u ↦ (c(u), d(u))` is defined on the literal smooth harmonic space of the
conformal article and is real linear.  Independence of the removable
extension is proved rather than included as a choice.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle InnerProductSpace Manifold Metric Set
open scoped ContDiff Manifold

namespace SteklovLean.ConformalArticleAsymptoticExtraction

open ConformalArticleHarmonicStructure
open ConformalGlobalAdmissibleSpace
open ConformalRegularCoefficientExtraction
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity
open FinitePunctureStandingGeometry
open HigherOrderPuncturePrincipalParts

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype J]

/-- The genuine geometric inputs already constructed for the conformal
compactification, bundled only to keep the extraction API readable. -/
structure Geometry (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) where
  standing : StandingEndGeometry p R
  chart_smooth : ∀ l,
    ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source
  chart_inverse_smooth : ∀ l,
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target
  metric : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q)
  factor : J → ℂ → ℝ
  conformal : IsConformalPunctureMetric p metric factor
  factor_smooth : ∀ l,
    ContDiffOn ℝ ∞ (factor l) (ball (0 : ℂ) (R l) \ {0})
  factor_pos : ∀ l z, z ∈ ball (0 : ℂ) (R l) \ {0} → 0 < factor l z

/-- The literal harmonic space `H` for a fixed genuine compactification. -/
abbrev HarmonicSpace (order : J → ℕ) {p : J → OpenPartialHomeomorph M ℂ}
    {R : J → ℝ} (G : Geometry p R) :=
  paperHarmonicSpace (𝓡∂ 2) order R p (metricAtOne G.metric)

/-- The already canonical principal coefficient map `c`. -/
def principalCoefficientMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ] Coefficients J order :=
  harmonicCoefficientMap order R G.standing.radius_pos p
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne G.metric))

/-- A simultaneous family of harmonic removable extensions of the regular
parts of one literal article function. -/
structure RegularPartFamily (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) where
  toFun : J → ℂ → ℝ
  harmonic : ∀ l, HarmonicOnNhd (toFun l) (ball 0 (R l))
  agrees : ∀ l, (ball 0 (R l) \ {0}).EqOn (toFun l)
    (chartReadings p u.1 l - principalPart (order l)
      (principalCoefficientMap order G u l))

/-- The physical geometric construction supplies a simultaneous regular-part
family for every element of the literal `H`. -/
theorem regularPartFamily_nonempty (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) :
    Nonempty (RegularPartFamily order G u) := by
  have hex (l : J) : ∃ v : ℂ → ℝ,
      HarmonicOnNhd v (ball 0 (R l)) ∧
      (ball 0 (R l) \ {0}).EqOn v
        (chartReadings p u.1 l - principalPart (order l)
          (principalCoefficientMap order G u l)) := by
    exact exists_regularPart_extension order p R G.standing G.chart_smooth
      G.chart_inverse_smooth G.metric G.factor G.conformal G.factor_smooth
      G.factor_pos u l
  choose v hv heq using hex
  exact ⟨⟨v, hv, heq⟩⟩

namespace RegularPartFamily

/-- Read the article's Taylor block from every removable regular part. -/
def coefficients {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u : HarmonicSpace order G}
    (V : RegularPartFamily order G u) : Coefficients J order :=
  fun l ↦ regularCoefficients (order l) (V.toFun l)

/-- Any two physical removable-extension families give the same regular
coefficient vector. -/
theorem coefficients_eq {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u : HarmonicSpace order G}
    (V W : RegularPartFamily order G u) :
    V.coefficients = W.coefficients := by
  funext l
  exact regularCoefficients_eq_of_harmonic_extensions (order l)
    (G.standing.radius_pos l) (V.harmonic l) (W.harmonic l)
    (V.agrees l) (W.agrees l)

/-- Pointwise sums of regular parts are the regular parts of the sum. -/
def add {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u w : HarmonicSpace order G}
    (V : RegularPartFamily order G u)
    (W : RegularPartFamily order G w) :
    RegularPartFamily order G (u + w) where
  toFun := V.toFun + W.toFun
  harmonic l := (V.harmonic l).add (W.harmonic l)
  agrees l z hz := by
    have hV := V.agrees l hz
    have hW := W.agrees l hz
    change V.toFun l z + W.toFun l z = _
    rw [show principalCoefficientMap order G (u + w) l =
        principalCoefficientMap order G u l +
          principalCoefficientMap order G w l by
      exact congrFun (map_add (principalCoefficientMap order G) u w) l]
    rw [principalPart_add]
    change V.toFun l z + W.toFun l z =
      (u.1 ((p l).symm z) + w.1 ((p l).symm z)) -
        (principalPart (order l) (principalCoefficientMap order G u l) z +
          principalPart (order l) (principalCoefficientMap order G w l) z)
    change V.toFun l z = u.1 ((p l).symm z) -
      principalPart (order l) (principalCoefficientMap order G u l) z at hV
    change W.toFun l z = w.1 ((p l).symm z) -
      principalPart (order l) (principalCoefficientMap order G w l) z at hW
    rw [hV, hW]
    ring

/-- Scalar multiples of regular parts are the regular parts of the scalar
multiple. -/
def smul {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u : HarmonicSpace order G}
    (a : ℝ) (V : RegularPartFamily order G u) :
    RegularPartFamily order G (a • u) where
  toFun := a • V.toFun
  harmonic l := (V.harmonic l).const_smul
  agrees l z hz := by
    have hV := V.agrees l hz
    change a * V.toFun l z = _
    rw [show principalCoefficientMap order G (a • u) l =
        a • principalCoefficientMap order G u l by
      exact congrFun (map_smul (principalCoefficientMap order G) a u) l]
    rw [principalPart_smul]
    change a * V.toFun l z = a * u.1 ((p l).symm z) -
      a * principalPart (order l)
        (principalCoefficientMap order G u l) z
    change V.toFun l z = u.1 ((p l).symm z) -
      principalPart (order l) (principalCoefficientMap order G u l) z at hV
    rw [hV]
    ring

theorem coefficients_add {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u w : HarmonicSpace order G}
    (V : RegularPartFamily order G u)
    (W : RegularPartFamily order G w) :
    (V.add W).coefficients = V.coefficients + W.coefficients := by
  funext l
  exact regularCoefficients_add (order l) (G.standing.radius_pos l)
    (V.harmonic l) (W.harmonic l)

theorem coefficients_smul {order : J → ℕ}
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    {G : Geometry p R} {u : HarmonicSpace order G}
    (a : ℝ) (V : RegularPartFamily order G u) :
    (V.smul a).coefficients = a • V.coefficients := by
  funext l
  exact regularCoefficients_smul (order l) (G.standing.radius_pos l)
    (V.harmonic l) a

end RegularPartFamily

/-- A fixed representative chosen from the proved nonempty family.  Its
coefficient vector is choice-independent by `RegularPartFamily.coefficients_eq`. -/
def chosenRegularPartFamily (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) :
    RegularPartFamily order G u :=
  Classical.choice (regularPartFamily_nonempty order G u)

/-- The article's regular coefficient map `d`, now defined on the literal
global harmonic space. -/
def regularCoefficientMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ] Coefficients J order where
  toFun u := (chosenRegularPartFamily order G u).coefficients
  map_add' u w := by
    calc
      (chosenRegularPartFamily order G (u + w)).coefficients =
          ((chosenRegularPartFamily order G u).add
            (chosenRegularPartFamily order G w)).coefficients :=
        RegularPartFamily.coefficients_eq _ _
      _ = (chosenRegularPartFamily order G u).coefficients +
          (chosenRegularPartFamily order G w).coefficients :=
        RegularPartFamily.coefficients_add _ _
  map_smul' a u := by
    calc
      (chosenRegularPartFamily order G (a • u)).coefficients =
          ((chosenRegularPartFamily order G u).smul a).coefficients :=
        RegularPartFamily.coefficients_eq _ _
      _ = a • (chosenRegularPartFamily order G u).coefficients :=
        RegularPartFamily.coefficients_smul _ _

/-- The full physical asymptotic-data extraction `q(u) = (c(u), d(u))`. -/
def asymptoticDataMap (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) :
    HarmonicSpace order G →ₗ[ℝ] Data J order where
  toFun u := (principalCoefficientMap order G u,
    regularCoefficientMap order G u)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem asymptoticDataMap_fst (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) :
    (asymptoticDataMap order G u).1 = principalCoefficientMap order G u := rfl

@[simp] theorem asymptoticDataMap_snd (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G) :
    (asymptoticDataMap order G u).2 = regularCoefficientMap order G u := rfl

/-- Every supplied physical regular extension computes the canonical `d`
block, so the definition is independent of all choices. -/
theorem regularCoefficientMap_eq_of_family (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (V : RegularPartFamily order G u) :
    regularCoefficientMap order G u = V.coefficients :=
  RegularPartFamily.coefficients_eq _ _

@[simp] theorem regularCoefficientMap_zero_of_family (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (V : RegularPartFamily order G u) (l : J) :
    regularCoefficientMap order G u l 0 = V.toFun l 0 := by
  rw [regularCoefficientMap_eq_of_family order G u V]
  exact regularCoefficients_zero (order l) (V.toFun l)

@[simp] theorem regularCoefficientMap_real_of_family (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (V : RegularPartFamily order G u) (l : J) (j : Fin (order l)) :
    regularCoefficientMap order G u l (realIndex j) =
      (regularJet j.1 (V.toFun l)).re := by
  rw [regularCoefficientMap_eq_of_family order G u V]
  exact regularCoefficients_real j (V.toFun l)

@[simp] theorem regularCoefficientMap_imaginary_of_family (order : J → ℕ)
    {p : J → OpenPartialHomeomorph M ℂ} {R : J → ℝ}
    (G : Geometry p R) (u : HarmonicSpace order G)
    (V : RegularPartFamily order G u) (l : J) (j : Fin (order l)) :
    regularCoefficientMap order G u l (imaginaryIndex j) =
      (regularJet j.1 (V.toFun l)).im := by
  rw [regularCoefficientMap_eq_of_family order G u V]
  exact regularCoefficients_imaginary j (V.toFun l)

end SteklovLean.ConformalArticleAsymptoticExtraction

section AxiomCheck

/-- info: 'SteklovLean.ConformalArticleAsymptoticExtraction.regularPartFamily_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleAsymptoticExtraction.regularPartFamily_nonempty

/-- info: 'SteklovLean.ConformalArticleAsymptoticExtraction.regularCoefficientMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleAsymptoticExtraction.regularCoefficientMap

/-- info: 'SteklovLean.ConformalArticleAsymptoticExtraction.asymptoticDataMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleAsymptoticExtraction.asymptoticDataMap

/-- info: 'SteklovLean.ConformalArticleAsymptoticExtraction.regularCoefficientMap_eq_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalArticleAsymptoticExtraction.regularCoefficientMap_eq_of_family

end AxiomCheck
