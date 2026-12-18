module

public import SteklovLean.Palomar.Paper1.Bridge.ComplexRegularPart

@[expose] public section

/-! B4.11: the actual linear asymptotic-data extraction in the public carrier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric InnerProductSpace
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.Bridge
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalLagrangianNormalization
open ConformalVariableOrderAsymptoticData ConformalRegularCoefficientExtraction
open ConformalGlobalAdmissibleSpace ConformalVariableOrderPunctureAdmissibility
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M) (P : Puncture S)

abbrev publicHarmonicSpace := HarmonicSpace (fun _ : Unit ↦ 1) (punctureGeometry S P)

theorem admissible_iff_publicHarmonicSpace (u : M → ℝ) :
    Admissible S P u ↔ u ∈ publicHarmonicSpace S P := by
  change Admissible S P u ↔ u ∈ ConformalSmoothHarmonicSpace.paperHarmonicSpace I
    (fun _ : Unit ↦ 1) (fun _ ↦ P.radius) (fun _ ↦ P.chart)
      (FinitePunctureConformalHarmonicity.metricAtOne (punctureGeometry S P).metric)
  rw [punctureGeometry_metric]
  exact admissible_iff_paperHarmonicSpace S P u

def publicDataMap : publicHarmonicSpace S P →ₗ[ℝ] DataSpace :=
  (coefficientIsometry.toLinearEquiv.toLinearMap.comp
    (euclideanPrincipalMap (fun _ : Unit ↦ 1) (punctureGeometry S P))).prod
  (coefficientIsometry.toLinearEquiv.toLinearMap.comp
    (euclideanRegularMap (fun _ : Unit ↦ 1) (punctureGeometry S P)))

@[simp] theorem publicDataMap_fst (u : publicHarmonicSpace S P) (i : Fin 3) :
    (publicDataMap S P u).1 i =
      principalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u () i := rfl

@[simp] theorem publicDataMap_snd (u : publicHarmonicSpace S P) (i : Fin 3) :
    (publicDataMap S P u).2 i =
      regularCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u () i := rfl

theorem hasData_publicDataMap (u : publicHarmonicSpace S P) :
    HasData S P u (publicDataMap S P u) := by
  let V := chosenRegularPartFamily (fun _ : Unit ↦ 1) (punctureGeometry S P) u
  have hv := (harmonicOn_ball_iff (V.toFun ()) P.radius).mp (V.harmonic ())
  refine ⟨V.toFun (), hv.1, hv.2, ?_, ?_, ?_, ?_⟩
  · intro z hz hzR
    have h := V.agrees () ⟨by simpa only [mem_ball, dist_zero_right] using hzR,
      by simpa using norm_pos_iff.mp hz⟩
    change V.toFun () z = u.val (P.chart.symm z) -
      HigherOrderPuncturePrincipalParts.principalPart 1
        (principalCoefficientMap (fun _ : Unit ↦ 1) (punctureGeometry S P) u ()) z at h
    rw [principal_one] at h
    change u.val (P.chart.symm z) = principal (publicDataMap S P u).1 z + V.toFun () z
    have hc : (WithLp.toLp 2 (principalCoefficientMap (fun _ : Unit ↦ 1)
        (punctureGeometry S P) u ())) = (publicDataMap S P u).1 := by ext i; rfl
    rw [hc] at h
    linarith
  · exact regularCoefficients_zero 1 (V.toFun ())
  · exact regularCoefficients_one_one (V.toFun ())
  · exact regularCoefficients_one_two (V.toFun ())

end Palomar.Paper1.Bridge
