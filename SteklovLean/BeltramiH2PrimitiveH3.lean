module

public import SteklovLean.BeltramiH2Bessel
public import SteklovLean.BeltramiLocalH1Potential

@[expose] public section

/-! H2 solver gives TRUE local H3 regularity of its SAME constructed primitive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter FourierTransform TemperedDistribution
open scoped SchwartzMap LineDeriv Laplacian
namespace SteklovLean.BeltramiH2PrimitiveH3
open BeltramiL2Resolvent BeltramiH2Coordinates BeltramiH2Bessel BeltramiH2ProductDerivative
open BeltramiTemperedPrimitive BeltramiDistributionCompatibility

theorem exists_decode (h : PlaneL2) (hs : MemSobolev 2 2 (Lp.toTemperedDistribution h)) :
    ∃ g : PlaneL2, decode g = h := by
  obtain ⟨u,hu⟩ := hs
  let g := (Lp.fourierTransformₗᵢ ℂ ℂ) u
  have hd : besselPotential ℂ ℂ 2 (Lp.toTemperedDistribution (decode g)) = Lp.toTemperedDistribution u := by
    rw [bessel_decode]
    change Lp.toTemperedDistribution ((Lp.fourierTransformₗᵢ ℂ ℂ).symm
      ((Lp.fourierTransformₗᵢ ℂ ℂ) u)) = _
    rw [(Lp.fourierTransformₗᵢ ℂ ℂ).symm_apply_apply]
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  exact ⟨g,hinj (bessel_injective (hd.trans hu.symm))⟩

theorem multiplied_H2 (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ))
    (h : PlaneL2) (hs : MemSobolev 2 2 (Lp.toTemperedDistribution h)) :
    MemSobolev 2 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (Lp.toTemperedDistribution h)) := by
  obtain ⟨g,he⟩ := exists_decode h hs
  rw [←he,←multiplier_distribution χ (χ.memLp ⊤ volume) χ.hasTemperateGrowth]
  exact product_memSobolev χ hc g

theorem fields_H2 (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume) :
    MemSobolev 2 2 (Lp.toTemperedDistribution (xField h)) ∧
      MemSobolev 2 2 (Lp.toTemperedDistribution (yField h)) := by
  let g := hh.toLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h)
  have he : decode g=h := decode_encode h hh
  have h0 : MemSobolev 2 2 (Lp.toTemperedDistribution h) := by rw [←he]; exact decode_memSobolev g
  have hB : MemSobolev 2 2 (Lp.toTemperedDistribution (beurling h)) := by
    rw [←he,beurling_decode]
    exact decode_memSobolev _
  constructor
  · change MemSobolev 2 2 ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2) (h+beurling h))
    rw [map_add]
    exact h0.add hB
  · change MemSobolev 2 2 ((Lp.toTemperedDistributionCLM ℂ (volume : Measure ℂ) 2)
      (Complex.I • (beurling h-h)))
    rw [map_smul,map_sub]
    exact (hB.sub h0).smul Complex.I

/-- True first-derivative Sobolev readings give a one-order elliptic gain. -/
theorem gain {s : ℝ} (T : 𝓢'(ℂ,ℂ)) (h0 : MemSobolev (s-1) 2 T)
    (hX : MemSobolev s 2 (∂_{(1:ℂ)} T)) (hY : MemSobolev s 2 (∂_{Complex.I} T)) :
    MemSobolev (s+1) 2 T := by
  have hD : MemSobolev (s-1) 2 (Δ T) := by
    rw [TemperedDistribution.laplacian_eq_sum Complex.orthonormalBasisOneI,Fin.sum_univ_two]
    simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one] using!
      (hX.lineDerivOp (m := (1:ℂ))).add (hY.lineDerivOp (m := Complex.I))
  have he := Elliptic.memSobolev_of_laplacian h0 hD
  have hi : (2:ℝ)+(s-1)=s+1 := by ring
  rwa [hi] at he

theorem compact_derivative (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ)) (v : ℂ) :
    HasCompactSupport ((∂_{v} χ : 𝓢(ℂ,ℂ)) : ℂ → ℂ) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset v χ)

theorem localized_H2 (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ)) :
    MemSobolev 2 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
  obtain ⟨hX,hY⟩ := fields_H2 h hh
  have hx : MemSobolev 1 2 (∂_{(1:ℂ)} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
    rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM 1 hc χ.smooth',(partials_primitive h).1]
    exact (BeltramiLocalH1Potential.localized_H1 h (∂_{(1:ℂ)} χ) (compact_derivative χ hc 1)).add
      ((multiplied_H2 χ hc (xField h) hX).mono (by norm_num))
  have hy : MemSobolev 1 2 (∂_{Complex.I} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
    rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM Complex.I hc χ.smooth',(partials_primitive h).2]
    exact (BeltramiLocalH1Potential.localized_H1 h (∂_{Complex.I} χ) (compact_derivative χ hc Complex.I)).add
      ((multiplied_H2 χ hc (yField h) hY).mono (by norm_num))
  have h0 : MemSobolev ((1:ℝ)-1) 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
    simpa using BeltramiLocalH1Potential.localized_H0 h χ
  simpa only [show (1:ℝ)+1=2 by norm_num] using gain _ h0 hx hy

/-- H2 of the SAME actual solver supplies actual H3 of every genuine compact
localization of its SAME constructed primitive. No primitive regularity input. -/
theorem localized_H3 (h : PlaneL2)
    (hh : MemLp (BeurlingWeightedL2.frequency BeltramiH2PointwiseControl.weight h) 2 volume)
    (χ : 𝓢(ℂ,ℂ)) (hc : HasCompactSupport (χ : ℂ → ℂ)) :
    MemSobolev 3 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
  obtain ⟨hX,hY⟩ := fields_H2 h hh
  have hx : MemSobolev 2 2 (∂_{(1:ℂ)} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
    rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM 1 hc χ.smooth',(partials_primitive h).1]
    exact (localized_H2 h hh (∂_{(1:ℂ)} χ) (compact_derivative χ hc 1)).add
      (multiplied_H2 χ hc (xField h) hX)
  have hy : MemSobolev 2 2 (∂_{Complex.I} (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h))) := by
    rw [ModelLocalizationLeibniz.lineDerivOp_smulLeftCLM Complex.I hc χ.smooth',(partials_primitive h).2]
    exact (localized_H2 h hh (∂_{Complex.I} χ) (compact_derivative χ hc Complex.I)).add
      (multiplied_H2 χ hc (yField h) hY)
  have h0 : MemSobolev ((2:ℝ)-1) 2 (smulLeftCLM ℂ (χ : ℂ → ℂ) (primitive h)) := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using BeltramiLocalH1Potential.localized_H1 h χ hc
  simpa only [show (2:ℝ)+1=3 by norm_num] using gain _ h0 hx hy
end SteklovLean.BeltramiH2PrimitiveH3
/-- info: 'SteklovLean.BeltramiH2PrimitiveH3.exists_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PrimitiveH3.exists_decode
/-- info: 'SteklovLean.BeltramiH2PrimitiveH3.fields_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PrimitiveH3.fields_H2
/-- info: 'SteklovLean.BeltramiH2PrimitiveH3.localized_H2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PrimitiveH3.localized_H2
/-- info: 'SteklovLean.BeltramiH2PrimitiveH3.localized_H3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BeltramiH2PrimitiveH3.localized_H3
