module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Fixed real-linear complex/plane coordinates for boundaryless filled charts. -/
noncomputable section
open Manifold
open scoped ContDiff
namespace SteklovLean.ComplexPlaneChart
def complexToPlane : ℂ → ℝ × ℝ := Complex.equivRealProdCLM

def complexPlaneChart : OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem complexPlaneChart_source : complexPlaneChart.source = Set.univ := rfl
@[simp] theorem complexPlaneChart_target : complexPlaneChart.target = Set.univ := rfl

theorem contMDiff_complexToPlane :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ complexToPlane :=
  Complex.equivRealProdCLM.contDiff.contMDiff

theorem contMDiffOn_complexPlaneChart_symm :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ complexPlaneChart.symm complexPlaneChart.target :=
  Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn
end SteklovLean.ComplexPlaneChart
