module

public import SteklovLean.RegularEndSectionNullSets
public import SteklovLean.CompatibleWeakRepresentativeGradient

@[expose] public section

/-! # Original physical cut flux is independent of the weak representative a.e.
Equality in the original compatible completion determines values and covectors
on almost every physical section. Consequently its actual cut flux and every
radial weighted integral are independent of the representative. Equality at
all individual radii or an ordinary limit at infinity is not asserted.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold ENNReal
namespace SteklovLean.RegularEndSectionRepresentative
open ImmersionCoordinates ImmersionPullbackMetric RegularEndCompactCore
open RegularEndFramedConstruction RegularEndRadialProduct RegularEndRadialCoarea
open RegularEndRadialFlux RegularEndSectionNullSets
open InvariantWeakW22 LeviCompatibleWeakW22 BoundaryInteriorAtlas FullChartAffineWeakJet

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ (WithLp 2 (ℝ × ℝ)) H) [ChartedSpace H M] [IsManifold I ∞ M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] WithLp 2 (ℝ × ℝ))
  (μ : Measure (WithLp 2 (ℝ × ℝ))) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) I) (F : C2Immersion (M := M) I)
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2)
  (hrho : Measurable rho) (hpos : ∀ p, 0 < rho p)

local notation "b" => halfSpaceBasis e
local notation "W" => CompatibleWeakW22 I b F (C.fullAtlas I) μ rho δ hE
local notation "X" => UniformSpace.Completion W

include hrho hpos

/-- Equal completed classes have equal original scalar and covector readings on almost every cut. -/
theorem raw_eq_on_ae_cut (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u v : W, (u : X) = v →
      ∀ᵐ t ∂radialMeasure (framedDatum D hRS).R, ∀ᵐ p ∂cutMeasure D hRS t,
        (InvariantWeakW22T.raw I μ b u.1).fn p = (InvariantWeakW22T.raw I μ b v.1).fn p ∧
        (InvariantWeakW22T.raw I μ b u.1).gradient p =
          (InvariantWeakW22T.raw I μ b v.1).gradient p := by
  intro g instMetric instContinuous u v h
  apply ae_cut_of_ae_physical e μ D hRS
  have hf := (withDensity_absolutelyContinuous'
    (Pointwise.measurable_wt hrho (2 * δ)).aemeasurable
    (Eventually.of_forall fun p ↦ (Pointwise.wt_pos (hpos p) (2 * δ)).ne')).ae_le
    (CompatibleWeakRepresentativeGradient.scalar_eq_ae_of_coe_eq I μ b C F rho δ hE u v h)
  have hg := CompatibleWeakRepresentativeGradient.gradient_eq_ae_of_coe_eq
    I μ b C F rho δ hE hrho hpos u v h
  filter_upwards [hf, hg] with p hp hq
  exact ⟨hp, hq⟩

/-- The genuine unweighted cut flux agrees for almost every radius when both completed classes agree. -/
theorem cut_flux_eq_ae (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u v r s : W, (u : X) = r → (v : X) = s →
      let fu := (InvariantWeakW22T.raw I μ b u.1).fn
      let du := (InvariantWeakW22T.raw I μ b u.1).gradient
      let fv := (InvariantWeakW22T.raw I μ b v.1).fn
      let dv := (InvariantWeakW22T.raw I μ b v.1).gradient
      let fr := (InvariantWeakW22T.raw I μ b r.1).fn
      let dr := (InvariantWeakW22T.raw I μ b r.1).gradient
      let fs := (InvariantWeakW22T.raw I μ b s.1).fn
      let ds := (InvariantWeakW22T.raw I μ b s.1).gradient
      cutFlux D hRS fu fv du dv =ᵐ[radialMeasure (framedDatum D hRS).R]
        cutFlux D hRS fr fs dr ds := by
  intro g instMetric instContinuous u v r s hur hvs fu du fv dv fr dr fs ds
  have hu := raw_eq_on_ae_cut I e μ C F rho δ hE hrho hpos D hRS u r hur
  have hv := raw_eq_on_ae_cut I e μ C F rho δ hE hrho hpos D hRS v s hvs
  filter_upwards [hu, hv] with t hut hvt
  apply integral_congr_ae
  filter_upwards [hut, hvt] with p hup hvp
  dsimp only [fluxDensity]
  change fv p * du p _ - fu p * dv p _ = fs p * dr p _ - fr p * ds p _
  change fu p = fr p ∧ du p = dr p at hup
  change fv p = fs p ∧ dv p = ds p at hvp
  rw [hup.1, hup.2, hvp.1, hvp.2]

/-- Every radial weighted integral of the actual flux depends only on the completed pair.
No integrability or nonzero-weight assumption is needed for this equality of total integrals. -/
theorem weighted_cut_flux_integral_eq (D : ExteriorRegularGraphEnd F) {S : ℝ} (hRS : D.R < S)
    (a : RadialDomain (framedDatum D hRS).R → ℝ) :
    let g := pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (WithLp 2 (ℝ × ℝ)) (fun p : M ↦ TangentSpace I p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ∀ u v r s : W, (u : X) = r → (v : X) = s →
      let fu := (InvariantWeakW22T.raw I μ b u.1).fn
      let du := (InvariantWeakW22T.raw I μ b u.1).gradient
      let fv := (InvariantWeakW22T.raw I μ b v.1).fn
      let dv := (InvariantWeakW22T.raw I μ b v.1).gradient
      let fr := (InvariantWeakW22T.raw I μ b r.1).fn
      let dr := (InvariantWeakW22T.raw I μ b r.1).gradient
      let fs := (InvariantWeakW22T.raw I μ b s.1).fn
      let ds := (InvariantWeakW22T.raw I μ b s.1).gradient
      (∫ t, a t * cutFlux D hRS fu fv du dv t ∂radialMeasure (framedDatum D hRS).R) =
        ∫ t, a t * cutFlux D hRS fr fs dr ds t ∂radialMeasure (framedDatum D hRS).R := by
  intro g instMetric instContinuous u v r s hur hvs fu du fv dv fr dr fs ds
  apply integral_congr_ae
  exact (cut_flux_eq_ae I e μ C F rho δ hE hrho hpos D hRS u v r s hur hvs).mono
    fun t ht ↦ congrArg (a t * ·) ht

end SteklovLean.RegularEndSectionRepresentative

/-- info: 'SteklovLean.RegularEndSectionRepresentative.raw_eq_on_ae_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionRepresentative.raw_eq_on_ae_cut

/-- info: 'SteklovLean.RegularEndSectionRepresentative.cut_flux_eq_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionRepresentative.cut_flux_eq_ae

/-- info: 'SteklovLean.RegularEndSectionRepresentative.weighted_cut_flux_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndSectionRepresentative.weighted_cut_flux_integral_eq
