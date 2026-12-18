module

public import SteklovLean.HalfSpaceUpperGreenGlobalWeakState
public import SteklovLean.HalfSpacePairNormalGainTransport
public import SteklovLean.VariableEllipticClassicalPointwise
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.LocalVariableEllipticDifferentiatedEquation

@[expose] public section

/-!
# Retaining an upper-half-plane equation after finite reflection

Finite reflection turns a one-sided Green jet into a whole-plane weak `H²`
state.  On a relative cutoff plateau the reflected state has exactly the
unlocalized physical gradient.  This file uses that identity to attach the
original local divergence equation to the reflected state, with its genuine
zero load retained for the differentiated-equation bootstrap.
-/

noncomputable section

open Filter MeasureTheory Module Set
open scoped ContDiff Topology

namespace SteklovLean.HalfSpaceUpperGreenRetainedEquation

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalWeakFiniteJet
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpacePairNormalGainTransport
open VariableEllipticWeakDivergence
open VariableEllipticWeakJetState
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticSourceCancellation
open VariableEllipticDifferentiatedWeakEquation

set_option autoImplicit false

@[simp] theorem pairToArrow_symm_coordinateAxis (i : Fin 2) :
    pairToArrow.symm (coordinateAxis i) = Basis.finTwoProd ℝ i := by
  apply pairToArrow.injective
  simp

/-- Pull a whole-plane state in function coordinates back to the ordinary
pair coordinates used by the variable-coefficient recursion. -/
def pairState
    (state : GlobalWeakH2State volume coordinateAxis) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) where
  value := state.value ∘ pairToArrow
  gradient := fun i ↦ state.gradient i ∘ pairToArrow
  hessian := fun i j ↦ state.hessian i j ∘ pairToArrow
  value_memLp := state.value_memLp.comp_measurePreserving
    measurePreserving_pairToArrow
  gradient_memLp := fun i ↦
    (state.gradient_memLp i).comp_measurePreserving
      measurePreserving_pairToArrow
  hessian_memLp := fun i j ↦
    (state.hessian_memLp i j).comp_measurePreserving
      measurePreserving_pairToArrow
  first := fun i ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm,
      pairToArrow_symm_coordinateAxis] using
      SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv
        pairToArrow.symm (volume_preserving_finTwoArrow ℝ).map_eq
          (state.first i)
  second := fun i j ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm,
      pairToArrow_symm_coordinateAxis] using
      SteklovLean.WeakDerivChangeOfVariables.HasWeakLineDerivAt.comp_continuousLinearEquiv
        pairToArrow.symm (volume_preserving_finTwoArrow ℝ).map_eq
          (state.second i j)

/-- Pull a coefficient matrix in function coordinates back to pair
coordinates.  No Jacobian factor occurs for the canonical coordinate
identification. -/
def pairCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    Fin 2 → Fin 2 → PairPlane → ℝ :=
  fun i j x ↦ a i j (pairToArrow x)

/-- The canonical coordinate equivalence sends a pair-basis derivative of
the pulled-back coefficient to the corresponding coordinate-axis
derivative. -/
theorem fderiv_pairCoefficient
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ) (i j k : Fin 2)
    (x : PairPlane) (ha : DifferentiableAt ℝ (a i j) (pairToArrow x)) :
    fderiv ℝ (pairCoefficient a i j) x (Basis.finTwoProd ℝ k) =
      fderiv ℝ (a i j) (pairToArrow x) (coordinateAxis k) := by
  change fderiv ℝ ((a i j) ∘ pairToArrow) x
      (Basis.finTwoProd ℝ k) = _
  rw [fderiv_comp x ha pairToArrow.differentiableAt]
  rw [pairToArrow.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (a i j) (pairToArrow x))
    (pairToArrow (Basis.finTwoProd ℝ k)) = _
  rw [pairToArrow_finTwoProd]

/-- The same transport formula at second order.  Only local `C²`
regularity on the open physical domain is used. -/
theorem fderiv_coefficientDirectionalDerivative_pairCoefficient
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (i j k l : Fin 2) (x : PairPlane) (hx : pairToArrow x ∈ U) :
    fderiv ℝ
        (coefficientDirectionalDerivative (Basis.finTwoProd ℝ k)
          (pairCoefficient a) i j) x (Basis.finTwoProd ℝ l) =
      fderiv ℝ
        (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j) (pairToArrow x) (coordinateAxis l) := by
  have hpre : pairToArrow ⁻¹' U ∈ 𝓝 x :=
    (pairToArrow.continuous.isOpen_preimage _ hU).mem_nhds hx
  have heq : coefficientDirectionalDerivative (Basis.finTwoProd ℝ k)
      (pairCoefficient a) i j =ᶠ[𝓝 x]
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) ∘ pairToArrow := by
    filter_upwards [hpre] with y hy
    exact fderiv_pairCoefficient a i j k y
      (((ha i j).contDiffAt (hU.mem_nhds hy)).differentiableAt
        (by norm_num))
  rw [heq.fderiv_eq]
  have hb : ContDiffOn ℝ 1
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) U :=
    ((ha i j).fderiv_of_isOpen hU (by norm_num)).clm_apply
      contDiffOn_const
  have hbd : DifferentiableAt ℝ
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) (pairToArrow x) :=
    (hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  change fderiv ℝ
      ((LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) ∘ pairToArrow) x (Basis.finTwoProd ℝ l) = _
  rw [fderiv_comp x hbd pairToArrow.differentiableAt]
  rw [pairToArrow.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) (pairToArrow x))
    (pairToArrow (Basis.finTwoProd ℝ l)) = _
  rw [pairToArrow_finTwoProd]

/-- Third-order version of the canonical pair/function coordinate chain
rule.  It transports the derivative of the scalar second directional
coefficient derivative which occurs in the first derivative of a
differentiated equation source. -/
theorem fderiv_fderiv_coefficientDirectionalDerivative_pairCoefficient
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 3 (a i j) U)
    (i j k l q : Fin 2) (x : PairPlane) (hx : pairToArrow x ∈ U) :
    fderiv ℝ (fun y ↦ fderiv ℝ
        (coefficientDirectionalDerivative (Basis.finTwoProd ℝ k)
          (pairCoefficient a) i j) y (Basis.finTwoProd ℝ l))
      x (Basis.finTwoProd ℝ q) =
    fderiv ℝ (fun y ↦ fderiv ℝ
        (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j) y (coordinateAxis l))
      (pairToArrow x) (coordinateAxis q) := by
  have hpre : pairToArrow ⁻¹' U ∈ 𝓝 x :=
    (pairToArrow.continuous.isOpen_preimage _ hU).mem_nhds hx
  have heq : (fun y ↦ fderiv ℝ
      (coefficientDirectionalDerivative (Basis.finTwoProd ℝ k)
        (pairCoefficient a) i j) y (Basis.finTwoProd ℝ l)) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ
        (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
          k a i j) y (coordinateAxis l)) ∘ pairToArrow := by
    filter_upwards [hpre] with y hy
    exact fderiv_coefficientDirectionalDerivative_pairCoefficient hU a
      (fun i j ↦ (ha i j).of_le (by norm_num)) i j k l y hy
  rw [heq.fderiv_eq]
  have hb : ContDiffOn ℝ 2
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) U :=
    ((ha i j).fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hc : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) y (coordinateAxis l)) U :=
    (hb.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hcd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) y (coordinateAxis l)) (pairToArrow x) :=
    (hc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  rw [fderiv_comp x hcd pairToArrow.differentiableAt]
  rw [pairToArrow.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (fun y ↦ fderiv ℝ
      (LocalVariableEllipticDifferentiatedEquation.coefficientDerivative
        k a i j) y (coordinateAxis l)) (pairToArrow x))
      (pairToArrow (Basis.finTwoProd ℝ q)) = _
  rw [pairToArrow_finTwoProd]

/-- The differentiated source expression is invariant under the canonical
identification of pair coordinates with function coordinates.  This is the
exact second-order chain-rule seam needed to feed a physical local source
into the pair-coordinate weak-jet recursion. -/
theorem differentiatedSource_pairCoefficient_zero
    {U : Set CoordinatePlane} (hU : IsOpen U)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 2 (a i j) U)
    (G : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (k : Fin 2) (x : PairPlane) (hx : pairToArrow x ∈ U) :
    differentiatedSource (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ k)
        (pairCoefficient a) (fun j y ↦ G j (pairToArrow y))
        (fun j i y ↦ H j i (pairToArrow y)) 0 x =
      LocalVariableEllipticDifferentiatedEquation.source k a G H
        (pairToArrow x) := by
  simp only [differentiatedSource, VariableEllipticWeakDivergence.source,
    coefficientDirectionalDerivative,
    LocalVariableEllipticDifferentiatedEquation.source,
    LocalVariableEllipticDifferentiatedEquation.coefficientDerivative,
    Pi.zero_apply, zero_sub, neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_pairCoefficient a i j k x
    (((ha i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))]
  rw [fderiv_coefficientDirectionalDerivative_pairCoefficient
    hU a ha i j k i x hx]

/-- The canonical pair/function coordinate identification transports a
homogeneous local divergence equation exactly. -/
theorem equationOn_pair
    {U : Set CoordinatePlane}
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (G : Fin 2 → CoordinatePlane → ℝ)
    (hequation : EquationOn (μ := volume) coordinateAxis a G 0 U) :
    EquationOn (μ := volume) (Basis.finTwoProd ℝ) (pairCoefficient a)
      (fun j x ↦ G j (pairToArrow x)) 0 (pairToArrow.symm '' U) := by
  have hgradient : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 1 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a G i x * fderiv ℝ phi x (coordinateAxis i)) volume ∧
      (∫ x, ∑ i, flux a G i x *
        fderiv ℝ phi x (coordinateAxis i)) = 0 := by
    intro phi hphi hphic hphiU
    have H := hequation phi hphi hphic hphiU
    exact ⟨H.1, by simpa using H.2.2⟩
  have htransport := LinearWeakHarmonicTransport.gradient_identity
    volume volume pairToArrow.symm hgradient
  intro phi hphi hphic hphiU
  have H := htransport phi hphi hphic hphiU
  have heval : (fun x ↦ ∑ i,
      flux (pairCoefficient a) (fun j x ↦ G j (pairToArrow x)) i x *
        fderiv ℝ phi x ((Basis.finTwoProd ℝ) i)) =
      (fun x ↦ ∑ i, flux a G i (pairToArrow x) *
        fderiv ℝ phi x
          (pairToArrow.symm (coordinateAxis i))) := by
    funext x
    simp only [pairCoefficient, flux, pairToArrow_symm_coordinateAxis]
  refine ⟨heval ▸ H.1, by simp, ?_⟩
  rw [heval]
  simpa using H.2

/-- A physical homogeneous equation for one node of a local upper Green jet
becomes a retained zero-source equation for its seam-preserving reflected
`H²` state.  The equation domain may approach the seam, but lies on the
physical side; the cutoff is required to be locally one at every point of
that domain. -/
def localEquationFirstJetZero
    {depth : ℕ} {V : Set CoordinatePlane}
    {U : Set PairPlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (hUupper : pairToArrow '' U ⊆ upperHalfPlane)
    (hplateau : ∀ x ∈ U,
      chi =ᶠ[nhds (pairToArrow x)] fun _ ↦ (1 : ℝ))
    (hequation : EquationOn (μ := volume) (Basis.finTwoProd ℝ) a
      (fun j x ↦ jet (j :: directions) (pairToArrow x)) 0 U) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) a
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) U := by
  let arrowState := ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
    directions hlen
  let state := pairState arrowState
  have hgradient : ∀ j, ∀ᵐ x ∂volume, x ∈ U →
      (fun j x ↦ jet (j :: directions) (pairToArrow x)) j x =
        state.gradient j x := by
    intro j
    exact Filter.Eventually.of_forall fun x hx ↦
      (ofLocalUpperWeakFiniteJet_eq_on_plateau data chi hchi hchic
        hchiV directions hlen (hUupper ⟨x, hx, rfl⟩)
          (hplateau x hx)).2.1 j |>.symm
  have hstateEquation : EquationOn (μ := volume) (Basis.finTwoProd ℝ) a
      state.gradient 0 U :=
    VariableEllipticClassicalPointwise.EquationOn.congr_gradient_ae_on
      hequation hgradient
  exact SmoothDirectionalLoadJet.localEquationFirstJet
    (Basis.finTwoProd ℝ) a state (fun _ : PairPlane ↦ 0)
      contDiff_const HasCompactSupport.zero (by
      intro phi hphi hphic hphiU
      exact hstateEquation phi (hphi.of_le (by norm_num)) hphic hphiU)

/-- The canonical first source layer of the retained homogeneous equation is
literally zero.  Keeping this as an API theorem avoids unfolding the reflected
state and the transported physical equation at later recursion cells. -/
theorem localEquationFirstJetZero_sourceDerivative
    {depth : ℕ} {V : Set CoordinatePlane}
    {U : Set PairPlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → PairPlane → ℝ)
    (hUupper : pairToArrow '' U ⊆ upperHalfPlane)
    (hplateau : ∀ x ∈ U,
      chi =ᶠ[nhds (pairToArrow x)] fun _ ↦ (1 : ℝ))
    (hequation : EquationOn (μ := volume) (Basis.finTwoProd ℝ) a
      (fun j x ↦ jet (j :: directions) (pairToArrow x)) 0 U)
    (k : Fin 2) :
    (localEquationFirstJetZero data chi hchi hchic hchiV directions hlen
      a hUupper hplateau hequation).sourceDerivative k = 0 := by
  simp [localEquationFirstJetZero,
    SmoothDirectionalLoadJet.localEquationFirstJet,
    SmoothDirectionalLoadJet.jet]
  funext x
  rfl

/-- Coordinate-facing form of `localEquationFirstJetZero`.  It consumes the
physical equation in the same `Fin 2 → ℝ` coordinates as the one-sided Green
jet and performs the canonical transport to the pair-coordinate recursion
internally. -/
def localEquationFirstJetZeroOfCoordinateEquation
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ upperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (hequation : EquationOn (μ := volume) coordinateAxis a
      (fun j x ↦ jet (j :: directions) x) 0 U) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) (pairCoefficient a)
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) (pairToArrow.symm '' U) := by
  apply localEquationFirstJetZero data chi hchi hchic hchiV directions
    hlen (pairCoefficient a)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hUupper hx
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hplateau x hx
  · exact equationOn_pair a (fun j x ↦ jet (j :: directions) x) hequation

/-- A compact-test `C²` identity is enough to retain the zero-source
equation.  Integrability is reconstructed from the reflected state's global
`L²` gradient and continuity of the physical coefficient on the actual test
domain; no global extension of the one-sided coefficient is required. -/
def localEquationFirstJetZeroOfCoordinateIdentity
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ upperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x, ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
        fderiv ℝ phi x (coordinateAxis i)) = 0) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) (pairCoefficient a)
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) (pairToArrow.symm '' U) := by
  let arrowState := ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
    directions hlen
  let state := pairState arrowState
  have hcoordinate : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume ∧
      (∫ x, ∑ i, flux a arrowState.gradient i x *
        fderiv ℝ phi x (coordinateAxis i)) = 0 := by
    intro phi hphi hphic hphiU
    have hmul (i j : Fin 2) : MemLp
        (fun x ↦ a i j x * arrowState.gradient j x) 2
        (volume.restrict (tsupport phi)) :=
      WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
        ((arrowState.gradient_memLp j).restrict (tsupport phi)) hphic
        ((ha i j).mono hphiU)
    have hflux (i : Fin 2) : MemLp (flux a arrowState.gradient i) 2
        (volume.restrict (tsupport phi)) := by
      apply ((hmul i 0).add (hmul i 1)).ae_eq
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.add_apply, flux, Fin.sum_univ_two]
    have hder (i : Fin 2) : MemLp
        (fun x ↦ fderiv ℝ phi x (coordinateAxis i)) 2 volume :=
      ((hphi.continuous_fderiv (by norm_num)).clm_apply continuous_const)
        |>.memLp_of_hasCompactSupport
          (hphic.fderiv_apply (𝕜 := ℝ) (coordinateAxis i))
    have hterm (i : Fin 2) : Integrable (fun x ↦
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume := by
      apply (integrableOn_iff_integrable_of_support_subset
        (s := tsupport phi) ?_).mp
      · exact (hflux i).integrable_mul ((hder i).restrict (tsupport phi))
      · intro x hx
        by_contra hn
        have hd : fderiv ℝ phi x (coordinateAxis i) = 0 := by
          by_contra hne
          exact hn ((tsupport_fderiv_apply_subset ℝ (coordinateAxis i))
            (subset_tsupport _ hne))
        exact hx (by simp [hd])
    have hintegrable : Integrable (fun x ↦ ∑ i,
        flux a arrowState.gradient i x *
          fderiv ℝ phi x (coordinateAxis i)) volume := by
      apply integrable_finsetSum Finset.univ
      intro i _
      exact hterm i
    refine ⟨hintegrable, ?_⟩
    rw [← hequation phi hphi hphic hphiU]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport phi
      · have H := ofLocalUpperWeakFiniteJet_eq_on_plateau data chi hchi
          hchic hchiV directions hlen (hUupper (hphiU hx))
            (hplateau x (hphiU hx))
        have hg (j : Fin 2) : arrowState.gradient j x =
            jet (j :: directions) x := by
          simpa only [arrowState] using H.2.1 j
        simp only [flux, Fin.sum_univ_two, hg]
      · have hd : fderiv ℝ phi x = 0 :=
          fderiv_of_notMem_tsupport ℝ hx
        simp only [Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
  have hpair := LinearWeakHarmonicTransport.gradient_identity_of_order
    volume volume pairToArrow.symm (n := (2 : WithTop ℕ∞)) (by norm_num)
      hcoordinate
  exact SmoothDirectionalLoadJet.localEquationFirstJet
    (Basis.finTwoProd ℝ) (pairCoefficient a) state
      (fun _ : PairPlane ↦ 0) contDiff_const HasCompactSupport.zero (by
        intro phi hphi hphic hphiU
        have H := hpair phi hphi hphic hphiU
        have heval : (fun x ↦ ∑ i,
            flux (pairCoefficient a) state.gradient i x *
              fderiv ℝ phi x ((Basis.finTwoProd ℝ) i)) =
            (fun x ↦ ∑ i, flux a arrowState.gradient i (pairToArrow x) *
              fderiv ℝ phi x
                (pairToArrow.symm (coordinateAxis i))) := by
          funext x
          simp only [state, pairState, pairCoefficient, flux,
            pairToArrow_symm_coordinateAxis, Function.comp_apply]
        refine ⟨heval ▸ H.1, by simp, ?_⟩
        rw [heval]
        simpa using H.2)

/-- One-sided form of the retained-equation bridge.  A physical identity
integrated over the closed upper half-plane becomes the whole-plane compact
test identity because every admitted test is supported in the open physical
side. -/
def localEquationFirstJetZeroOfUpperIdentity
    {depth : ℕ} {V U : Set CoordinatePlane}
    {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : LocalUpperWeakFiniteJet depth V jet)
    (chi : CoordinatePlane → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchic : HasCompactSupport chi)
    (hchiV : tsupport chi ∩ openUpperHalfPlane ⊆ V)
    (directions : List (Fin 2))
    (hlen : directions.length + 2 ≤ depth)
    (a : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hUupper : U ⊆ openUpperHalfPlane)
    (hplateau : ∀ x ∈ U, chi =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (hequation : ∀ phi : CoordinatePlane → ℝ, ContDiff ℝ 2 phi →
      HasCompactSupport phi → tsupport phi ⊆ U →
      (∫ x in upperHalfPlane,
        ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
          fderiv ℝ phi x (coordinateAxis i)) = 0) :
    LocalEquationFirstJet (Basis.finTwoProd ℝ) (pairCoefficient a)
      (pairState (ofLocalUpperWeakFiniteJet data chi hchi hchic hchiV
        directions hlen)) (pairToArrow.symm '' U) := by
  apply localEquationFirstJetZeroOfCoordinateIdentity data chi hchi hchic
    hchiV directions hlen a
    (fun x hx ↦ HalfSpaceWithinApprox.open_upper_subset (hUupper hx))
      hplateau ha
  intro phi hphi hphic hphiU
  let F : CoordinatePlane → ℝ := fun x ↦
    ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
      fderiv ℝ phi x (coordinateAxis i)
  have hzero : ∀ x ∉ upperHalfPlane, F x = 0 := by
    intro x hx
    have hxt : x ∉ tsupport phi := fun hxt ↦
      hx (HalfSpaceWithinApprox.open_upper_subset (hUupper (hphiU hxt)))
    have hd : fderiv ℝ phi x = 0 := fderiv_of_notMem_tsupport ℝ hxt
    simp only [F, Fin.sum_univ_two, hd, zero_apply, mul_zero, add_zero]
  calc
    (∫ x, ∑ i, flux a (fun j x ↦ jet (j :: directions) x) i x *
        fderiv ℝ phi x (coordinateAxis i)) =
        ∫ x in upperHalfPlane, F x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        hzero).symm
    _ = 0 := hequation phi hphi hphic hphiU

end SteklovLean.HalfSpaceUpperGreenRetainedEquation

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_pairCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_pairCoefficient

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_coefficientDirectionalDerivative_pairCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_coefficientDirectionalDerivative_pairCoefficient

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.differentiatedSource_pairCoefficient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.differentiatedSource_pairCoefficient_zero

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_fderiv_coefficientDirectionalDerivative_pairCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.fderiv_fderiv_coefficientDirectionalDerivative_pairCoefficient

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZero

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZero_sourceDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZero_sourceDerivative

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.equationOn_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.equationOn_pair

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfCoordinateEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfCoordinateEquation

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfCoordinateIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfCoordinateIdentity

/-- info: 'SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfUpperIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceUpperGreenRetainedEquation.localEquationFirstJetZeroOfUpperIdentity

end AxiomCheck
