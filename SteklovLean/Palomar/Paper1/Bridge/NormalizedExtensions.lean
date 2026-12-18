module

public import SteklovLean.Palomar.Paper1.Bridge.PhysicalOperators

@[expose] public section

/-! B6.19: actual normalized extensions are exactly the existing physical selections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalPhysicalInteractionMap ConformalHarmonicSelection
open ConformalPhysicalLagrangianNormalization ConformalSmoothBoundaryData
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)
  (D : CorrectedModes (fun _ : Unit ↦ 1) (punctureGeometry S P)) (M₀ : Coeff →ₗ[ℝ] Coeff)

abbrev publicNormalization := ConformalLagrangianDictionary.normalization (publicInteractionMap S P D) M₀

theorem extension_iff (f : smoothBoundaryData (M := M)) (u : publicHarmonicSpace S P) :
    Extension S P (publicNormalization S P D M₀) f.val u.val ↔
      boundaryTrace (fun _ : Unit ↦ 1) (fun _ ↦ P.radius) (fun _ ↦ P.chart)
        (punctureGeometry S P).metric u = f ∧
      euclideanDataMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u ∈
        ConformalLagrangianDictionary.normalization
          (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D) (libraryParameter M₀) := by
  constructor
  · rintro ⟨hu, hb, q, hq, hd⟩
    refine ⟨Subtype.ext (funext hb), ?_⟩
    apply (data_mem_normalization_iff S P D M₀ u).mpr
    exact (hasData_iff_publicDataMap S P u q).mp hd ▸ hq
  · rintro ⟨hb, hd⟩
    refine ⟨(admissible_iff_publicHarmonicSpace S P u.val).mpr u.property,
      fun p ↦ congrArg (fun f : smoothBoundaryData (M := M) ↦ f.val p) hb,
      publicDataMap S P u, (data_mem_normalization_iff S P D M₀ u).mp hd,
      hasData_publicDataMap S P u⟩

theorem unique_normalized_extension : ∀ f : Boundary (M := M) → ℝ,
    SmoothBoundary (M := M) f → ∃! u : M → ℝ,
      Extension S P (publicNormalization S P D M₀) f u := by
  intro f hf
  let fb : smoothBoundaryData (M := M) := ⟨f, (smoothBoundary_iff f).mp hf⟩
  have hu := (unique_extension_iff_isCompl (fun _ : Unit ↦ 1) (punctureGeometry S P)
    (fun _ ↦ by norm_num) S.component_boundary D
    (ConformalLagrangianDictionary.normalization
      (euclideanInteractionMap (fun _ : Unit ↦ 1) (punctureGeometry S P) D) (libraryParameter M₀))).mpr
        (ConformalLagrangianDictionary.normalization_isCompl _ _)
  obtain ⟨u, huf, huniq⟩ := hu fb
  refine ⟨u.val, (extension_iff S P D M₀ fb u).mpr huf, ?_⟩
  intro v hv
  let vh : publicHarmonicSpace S P := ⟨v, (admissible_iff_publicHarmonicSpace S P v).mp hv.1⟩
  exact congrArg Subtype.val (huniq vh ((extension_iff S P D M₀ fb vh).mp hv))

theorem extension_normal_eq_smoothAction (f : smoothBoundaryData (M := M))
    (u : publicHarmonicSpace S P)
    (hu : Extension S P (publicNormalization S P D M₀) f.val u.val) :
    normalTrace (fun _ : Unit ↦ 1) (fun _ ↦ P.radius) (fun _ ↦ P.chart)
      (punctureGeometry S P).metric u = librarySmoothAction S P D M₀ f := by
  obtain ⟨hb, hd⟩ := (extension_iff S P D M₀ f u).mp hu
  exact normalized_extension_normal_eq_smoothAction (fun _ : Unit ↦ 1) (punctureGeometry S P)
    (fun _ ↦ by norm_num) S.component_boundary D (libraryParameter M₀) f u hb hd

end Palomar.Paper1.Bridge
