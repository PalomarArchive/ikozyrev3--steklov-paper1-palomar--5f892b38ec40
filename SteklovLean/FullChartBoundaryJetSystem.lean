module

public import SteklovLean.FullChartCompactBoundaryCompatibility
public import SteklovLean.FullChartFiniteBoundaryJets

@[expose] public section

/-!
# A constructed family of uniquely determined original fractional jets

Each jet records the existing geometric value, both first derivatives and
metric conormal through their exact Fourier or real L² readings. These
readings uniquely determine all three operators. Compact physical boundary
geometry constructs a finite family on a common scale with a summed bound.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.FullChartBoundaryJetSystem

open LeviCompatibleWeakW22 ImmersionCoordinates BoundaryInteriorAtlas
open FullChartFiniteBoundaryCover FullChartFiniteBoundaryOverlap FullChartBoundaryTransition
open FullChartCompactBoundaryCompatibility FullChartConormalTrace
open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale BoundaryRealL2
open BoundaryLineFourierReading BoundaryLinePeriodization BoundaryTangentialDerivative

/-- An original H³/² Fourier reading has exactly the genuine periodized
line L² synthesis after the two installed Sobolev inclusions. -/
theorem value_synthesis_of_fourier {scale : ℝ} (hs : 0 < scale) (f : B32 Unit) (v : LineL2)
    (hf : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) f = lineFourier hs v) :
    i12 (j32 f) () = periodize hs v := by
  have he : conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (j32 f) =
      conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    rw [conjugateSymmetricFiniteHsInclusion_apply_coeff,
      conjugateSymmetricFiniteHsInclusion_apply_coeff, j32_apply_coeff]
  change ((boundaryFourierRealEquiv (κ := Unit)).symm
    (conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (j32 f))) () = _
  rw [he, hf, synthesis_lineFourier]
  rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
  (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)

/-- An original geometric fractional jet in one constructed patch. Its
readings fix the operators; existence is proved below from the geometry. -/
structure Jet (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C) (scale : ℝ) (hs : 0 < scale) where
  value : Domain e μ C F rho δ hE →L[ℝ] B32 Unit
  first : Fin 2 → Domain e μ C F rho δ hE →L[ℝ] B12 Unit
  conormal : Domain e μ C F rho δ hE →L[ℝ] B12 Unit
  value_read : ∀ x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 3 / 2) (value x) =
    lineFourier hs (valueTrace e μ C F rho δ hE hrho hpos P x)
  first_read : ∀ k x, conjugateSymmetricFiniteHsInclusion (by norm_num : (0 : ℝ) ≤ 1 / 2) (first k x) =
    lineFourier hs (firstTrace e μ C F rho δ hE hrho hpos P k x)
  conormal_read : ∀ x, (i12 (conormal x) () : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
    fun θ ↦ conormalLine e μ C F rho δ hE hrho hpos P x (parameter scale θ)
  tangential : first 1 = (tangentialDerivative scale).comp value

namespace Jet

variable {e μ C F rho δ hE hrho hpos}
  {P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C} {scale : ℝ} {hs : 0 < scale}
  (J : Jet e μ C F rho δ hE hrho hpos P scale hs)

/-- Exact periodization of the existing value trace. -/
theorem value_synthesis (x : Domain e μ C F rho δ hE) :
    i12 (j32 (J.value x)) () = periodize hs (valueTrace e μ C F rho δ hE hrho hpos P x) :=
  value_synthesis_of_fourier hs _ _ (J.value_read x)

/-- Exact periodization of each existing first trace. -/
theorem first_synthesis (k : Fin 2) (x : Domain e μ C F rho δ hE) :
    i12 (J.first k x) () = periodize hs (firstTrace e μ C F rho δ hE hrho hpos P k x) :=
  synthesis_eq_periodize hs _ _ (J.first_read k x)

/-- All operators are uniquely determined on the original completion by
their exact readings; choices in their analytic constructions disappear. -/
theorem operators_unique (J' : Jet e μ C F rho δ hE hrho hpos P scale hs) :
    J.value = J'.value ∧ J.first = J'.first ∧ J.conormal = J'.conormal := by
  refine ⟨ContinuousLinearMap.ext (fun x ↦
    conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 3 / 2)
      ((J.value_read x).trans (J'.value_read x).symm)), ?_, ?_⟩
  · funext k
    exact ContinuousLinearMap.ext (fun x ↦
      conjugateSymmetricFiniteHsInclusion_injective (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ((J.first_read k x).trans (J'.first_read k x).symm))
  · exact ContinuousLinearMap.ext (fun x ↦ eq_of_synthesis_ae _ _
      ((J.conormal_read x).trans (J'.conormal_read x).symm))

end Jet

/-- The jet construction works on any prescribed finite family of genuine patches.  A covering
hypothesis is retained only for downstream partition and global reconstruction. -/
theorem exists_jets_of_cover {r : ℕ}
    (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
    (hcover : ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M,
      ∃ i : Fin r, p ∈ (P i).region) :
    ∃ (scale : ℝ) (hs : 0 < scale),
      ∃ J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hs,
        (∃ B : ℝ, 0 ≤ B ∧ ∀ x : Domain e μ C F rho δ hE,
          (∑ i : Fin r, (‖(J i).value x‖ ^ 2 + ∑ k : Fin 2, ‖(J i).first k x‖ ^ 2 +
            ‖(J i).conormal x‖ ^ 2)) ≤ B * ‖x‖ ^ 2) ∧
        ∀ i j : Fin r,
          (∀ t ∈ parameters e C (P i) (P j), |t| < scale * Real.pi / 2) ∧
          transition e (P i).modelPoint (P j).modelPoint (C.centres (P i).chartIndex)
            (C.centres (P j).chartIndex) '' parameters e C (P i) (P j) ⊆
              Ioo (-scale * Real.pi) (scale * Real.pi) := by
  have _ := hcover
  obtain ⟨scale, hs, T, G, N, hG, Hread, ⟨B, hB, hbound⟩, Htrans⟩ :=
    FullChartFiniteBoundaryJets.exists_common_scale_operators
      e μ C F rho δ hE hrho hpos P
  let J (i : Fin r) : Jet e μ C F rho δ hE hrho hpos (P i) scale hs := {
    value := T i
    first := G i
    conormal := N i
    value_read := fun x ↦ (Hread i x).1
    first_read := fun k x ↦ (Hread i x).2.1 k
    conormal_read := fun x ↦ (Hread i x).2.2
    tangential := hG i }
  exact ⟨scale, hs, J, ⟨B, hB, hbound⟩,
    fun i j ↦ ⟨(Htrans i j).1, (Htrans i j).2.1⟩⟩

/-- Compact physical boundary geometry constructs the whole finite jet
family, with genuine cover, one scale, one summed norm bound and all
compact overlap windows. No jet or output estimate is an input. -/
theorem exists_finite_jets
    (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M)) :
    ∃ r : ℕ, ∃ P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C,
      (∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M, ∃ i : Fin r, p ∈ (P i).region) ∧
      ∃ (scale : ℝ) (hs : 0 < scale),
        ∃ J : (i : Fin r) → Jet e μ C F rho δ hE hrho hpos (P i) scale hs,
          (∃ B : ℝ, 0 ≤ B ∧ ∀ x : Domain e μ C F rho δ hE,
            (∑ i : Fin r, (‖(J i).value x‖ ^ 2 + ∑ k : Fin 2, ‖(J i).first k x‖ ^ 2 +
              ‖(J i).conormal x‖ ^ 2)) ≤ B * ‖x‖ ^ 2) ∧
          ∀ i j : Fin r,
            (∀ t ∈ parameters e C (P i) (P j), |t| < scale * Real.pi / 2) ∧
            transition e (P i).modelPoint (P j).modelPoint (C.centres (P i).chartIndex)
              (C.centres (P j).chartIndex) '' parameters e C (P i) (P j) ⊆
                Ioo (-scale * Real.pi) (scale * Real.pi) := by
  obtain ⟨r, P, hcover, scale, hs, T, G, N, hG, Hread, ⟨B, hB, hbound⟩, Htrans⟩ :=
    FullChartFiniteBoundaryJets.exists_finite_boundary_operators e μ C F rho δ hE hrho hpos hboundary
  let J (i : Fin r) : Jet e μ C F rho δ hE hrho hpos (P i) scale hs := {
    value := T i
    first := G i
    conormal := N i
    value_read := fun x ↦ (Hread i x).1
    first_read := fun k x ↦ (Hread i x).2.1 k
    conormal_read := fun x ↦ (Hread i x).2.2
    tangential := hG i }
  exact ⟨r, P, hcover, scale, hs, J, ⟨B, hB, hbound⟩,
    fun i j ↦ ⟨(Htrans i j).1, (Htrans i j).2.1⟩⟩

end SteklovLean.FullChartBoundaryJetSystem

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryJetSystem.value_synthesis_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.value_synthesis_of_fourier


/-- info: 'SteklovLean.FullChartBoundaryJetSystem.Jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.Jet


/-- info: 'SteklovLean.FullChartBoundaryJetSystem.Jet.value_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.Jet.value_synthesis


/-- info: 'SteklovLean.FullChartBoundaryJetSystem.Jet.first_synthesis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.Jet.first_synthesis


/-- info: 'SteklovLean.FullChartBoundaryJetSystem.Jet.operators_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.Jet.operators_unique


/-- info: 'SteklovLean.FullChartBoundaryJetSystem.exists_finite_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.exists_finite_jets

/-- info: 'SteklovLean.FullChartBoundaryJetSystem.exists_jets_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJetSystem.exists_jets_of_cover

end AxiomCheck
