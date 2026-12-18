module
public import SteklovLean.Palomar.Paper1.BridgeV2.PhysicalOperators
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalPhysicalInteractionMap ConformalHarmonicSelection
open ConformalPhysicalLagrangianNormalization ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
  (D : CorrectedModes order (analyticGeometry G)) (M₀ : V2.Coefficients order →ₗ[ℝ] V2.Coefficients order)

abbrev publicNormalization := ConformalLagrangianDictionary.normalization (publicInteractionMap G order D) M₀

theorem matrix_extension_iff (f : smoothBoundaryData (M := M)) (u : publicHarmonicSpace G order) :
    V2.Extension G order (publicNormalization G order D M₀) f.val u.val ↔
      boundaryTrace order (endRadii G) (endCharts G)
        (analyticGeometry G).metric u = f ∧
      euclideanDataMap order (analyticGeometry G) u ∈
        ConformalLagrangianDictionary.normalization
          (euclideanInteractionMap order (analyticGeometry G) D) M₀ := by
  constructor
  · rintro ⟨hu, hb, q, hq, hd⟩
    refine ⟨Subtype.ext (funext hb), ?_⟩
    exact (hasData_iff_publicDataMap G order u q).mp hd ▸ hq
  · rintro ⟨hb, hd⟩
    refine ⟨(admissible_iff_publicHarmonicSpace G order u.val).mpr u.property,
      fun p ↦ congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hb,
      publicDataMap G order u, hd,
      hasData_publicDataMap G order u⟩

variable (horder : ∀ j, 1 ≤ order j)
include horder

theorem unique_matrix_extension : ∀ f : Boundary (M := M) → ℝ,
    SmoothBoundary (M := M) f → ∃! u : M → ℝ,
      V2.Extension G order (publicNormalization G order D M₀) f u := by
  intro f hf
  let fb : smoothBoundaryData (M := M) := ⟨f, (Palomar.Paper1.Bridge.smoothBoundary_iff f).mp hf⟩
  have hu := (unique_extension_iff_isCompl order (analyticGeometry G)
    horder G.component_boundary D
    (ConformalLagrangianDictionary.normalization
      (euclideanInteractionMap order (analyticGeometry G) D) M₀)).mpr
        (ConformalLagrangianDictionary.normalization_isCompl _ _)
  obtain ⟨u, huf, huniq⟩ := hu fb
  refine ⟨u.val, (matrix_extension_iff G order D M₀ fb u).mpr huf, ?_⟩
  intro v hv
  let vh : publicHarmonicSpace G order := ⟨v, (admissible_iff_publicHarmonicSpace G order v).mp hv.1⟩
  exact congrArg Subtype.val (huniq vh ((matrix_extension_iff G order D M₀ fb vh).mp hv))

theorem extension_normal_eq_smoothAction (f : smoothBoundaryData (M := M))
    (u : publicHarmonicSpace G order)
    (hu : V2.Extension G order (publicNormalization G order D M₀) f.val u.val) :
    normalTrace order (endRadii G) (endCharts G)
      (analyticGeometry G).metric u = librarySmoothAction G order D M₀ f := by
  obtain ⟨hb, hd⟩ := (matrix_extension_iff G order D M₀ f u).mp hu
  exact normalized_extension_normal_eq_smoothAction order (analyticGeometry G)
    horder G.component_boundary D M₀ f u hb hd

end Palomar.Paper1.BridgeV2
