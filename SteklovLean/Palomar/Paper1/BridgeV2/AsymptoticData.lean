module
public import SteklovLean.Palomar.Paper1.BridgeV2.Growth
public import SteklovLean.Palomar.Paper1.Bridge.ComplexRegularPart
public import SteklovLean.ConformalPhysicalLagrangianNormalization
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric InnerProductSpace
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean ConformalArticleAsymptoticExtraction ConformalPhysicalLagrangianNormalization
open ConformalVariableOrderAsymptoticData ConformalRegularCoefficientExtraction
open ConformalGlobalAdmissibleSpace ConformalVariableOrderPunctureAdmissibility
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L) (order : Fin L → ℕ)
abbrev publicHarmonicSpace := HarmonicSpace order (analyticGeometry G)
theorem admissible_iff_publicHarmonicSpace (u : M → ℝ) :
    V2.Admissible G order u ↔ u ∈ publicHarmonicSpace G order :=
  admissible_iff_paperHarmonicSpace G order u
def publicDataMap : publicHarmonicSpace G order →ₗ[ℝ] V2.Data order :=
  (euclideanPrincipalMap order (analyticGeometry G)).prod
    (euclideanRegularMap order (analyticGeometry G))
@[simp] theorem publicDataMap_fst (u : publicHarmonicSpace G order) (j : Fin L)
    (i : Fin (2*order j+1)) :
    (publicDataMap G order u).1 ⟨j,i⟩ =
      principalCoefficientMap order (analyticGeometry G) u j i := rfl
@[simp] theorem publicDataMap_snd (u : publicHarmonicSpace G order) (j : Fin L)
    (i : Fin (2*order j+1)) :
    (publicDataMap G order u).2 ⟨j,i⟩ =
      regularCoefficientMap order (analyticGeometry G) u j i := rfl

theorem hasData_publicDataMap (u : publicHarmonicSpace G order) :
    V2.HasData G order u (publicDataMap G order u) := by
  let V := chosenRegularPartFamily order (analyticGeometry G) u
  intro j
  have hv := (Palomar.Paper1.Bridge.harmonicOn_ball_iff (V.toFun j) (endRadii G j)).mp (V.harmonic j)
  refine ⟨V.toFun j,hv.1,hv.2,?_,?_,?_⟩
  · intro z hz hzR
    have h := V.agrees j ⟨by simpa only [mem_ball,dist_zero_right] using hzR,
      by simpa using norm_pos_iff.mp hz⟩
    change V.toFun j z = u.val ((G.ends j).chart.symm z) -
      HigherOrderPuncturePrincipalParts.principalPart (order j)
        (principalCoefficientMap order (analyticGeometry G) u j) z at h
    rw [principal_eq]
    change u.val ((G.ends j).chart.symm z) =
      HigherOrderPuncturePrincipalParts.principalPart (order j)
        (principalCoefficientMap order (analyticGeometry G) u j) z + V.toFun j z
    linarith
  · exact regularCoefficients_zero (order j) (V.toFun j)
  · intro m
    exact ⟨regularCoefficients_real m (V.toFun j),regularCoefficients_imaginary m (V.toFun j)⟩
end Palomar.Paper1.BridgeV2
