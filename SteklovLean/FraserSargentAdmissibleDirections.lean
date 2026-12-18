module

public import SteklovLean.FraserSargentCoordinateOrderCutoffs

@[expose] public section

/-! # Exact admissible ambient directions for Fraser–Sargent surfaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace SteklovLean.FraserSargentAdmissibleDirections
open FraserSargentHarmonicCoordinates FraserSargentPrincipalParts FraserSargentEndChart
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts FraserSargentLocalThickening
open HigherOrderPuncturePrincipalParts ConformalGlobalAdmissibleSpace
open ConformalPrincipalOrderExtension ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity HigherCodimensionConformalCoordinateHarmonic

/-- Literal ambient linear combination of the four actual coordinates. -/
def direction (k l : ℕ) (s T : ℝ) (a : Fin 4 → ℝ) : HalfCylinder T → ℝ :=
  a 0 • coordinate k l s T 0 + a 1 • coordinate k l s T 1 +
    a 2 • coordinate k l s T 2 + a 3 • coordinate k l s T 3

theorem direction_eq_linearCoordinate (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (a : Fin 4 → ℝ) :
    direction k l s T a =
      linearCoordinate (exteriorC2Immersion k l s T hk hl hs) (WithLp.toLp 2 a) := by
  funext q
  simp [direction, coordinate, linearCoordinate_apply, exteriorC2Immersion_toFun,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

def directionCoefficients (k l M : ℕ) (s : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hkM : k ≤ M) (hlM : l ≤ M) (a : Fin 4 → ℝ) : Fin (2*M+1) → ℝ :=
  a 0 • coordinateCoefficients k l M s hk hl hkM hlM 0 +
    a 1 • coordinateCoefficients k l M s hk hl hkM hlM 1 +
    a 2 • coordinateCoefficients k l M s hk hl hkM hlM 2 +
    a 3 • coordinateCoefficients k l M s hk hl hkM hlM 3

theorem direction_hasCoefficients (k l M : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : T ≤ t₀) (hkM : k ≤ M) (hlM : l ≤ M)
    (a : Fin 4 → ℝ) :
    ConformalVariableOrderPunctureAdmissibility.HasCoefficients
      (fun _ : Unit => M) (fun _ => Real.exp (-t₀))
      (fun _ z => direction k l s T a ((chart T t₀ hT).symm z))
      (fun _ => directionCoefficients k l M s hk hl hkM hlM a) := by
  have hc (i : Fin 4) := physical_hasCoefficients k l M s T t₀ hT hk hl hkM hlM i
  have h0 := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.smul
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) (a 0) (hc 0)
  have h1 := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.smul
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) (a 1) (hc 1)
  have h2 := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.smul
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) (a 2) (hc 2)
  have h3 := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.smul
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) (a 3) (hc 3)
  have h := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.add
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) h0 h1
  have h := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.add
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) h h2
  have h := ConformalVariableOrderPunctureAdmissibility.HasCoefficients.add
    (fun _ : Unit => M) (fun _ => Real.exp (-t₀)) h h3
  exact h

/-- Distinct frequencies prevent either pair from contributing to the
other pair's principal coefficients. -/
theorem directionCoefficients_low (k l M : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hkM : k ≤ M) (hlM : l ≤ M)
    (a : Fin 4 → ℝ) (i : Fin 2) :
    directionCoefficients k l M s hk hl hkM hlM a
      (if i = 0 then realIndex ⟨l-1, by omega⟩ else imaginaryIndex ⟨l-1, by omega⟩) =
      a (i.castAdd 2) * (s*(k : ℝ)/2) := by
  have hne : (⟨l-1, by omega⟩ : Fin M) ≠ ⟨k-1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    change l-1 = k-1 at hv
    omega
  fin_cases i <;>
    simp [directionCoefficients, coordinateCoefficients, modeCoefficients_realIndex,
      modeCoefficients_imaginaryIndex, hne]

theorem directionCoefficients_high (k l M : ℕ) (s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hkM : k ≤ M) (hlM : l ≤ M)
    (a : Fin 4 → ℝ) (i : Fin 2) :
    directionCoefficients k l M s hk hl hkM hlM a
      (if i = 0 then realIndex ⟨k-1, by omega⟩ else imaginaryIndex ⟨k-1, by omega⟩) =
      a (Fin.natAdd 2 i) * (s*(l : ℝ)/2) := by
  have hne : (⟨k-1, by omega⟩ : Fin M) ≠ ⟨l-1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    change k-1 = l-1 at hv
    omega
  fin_cases i <;>
    simp [directionCoefficients, coordinateCoefficients, modeCoefficients_realIndex,
      modeCoefficients_imaginaryIndex, hne]

/-- A lower-order representation forces every higher coefficient of any
other bounded-remainder representation to vanish. -/
theorem coefficient_above_eq_zero (N d : ℕ) (R : ℝ) (hR : 0 < R) (u : ℂ → ℝ)
    (b : Fin (2*(N+d)+1) → ℝ)
    (hb : ∃ B : ℝ, ∀ z ∈ ball (0 : ℂ) R \ {0}, |u z - principalPart (N+d) b z| ≤ B)
    (hc : ∃ c : Fin (2*N+1) → ℝ, ∃ C : ℝ,
      ∀ z ∈ ball (0 : ℂ) R \ {0}, |u z - principalPart N c z| ≤ C)
    (i : Fin (2*(N+d)+1)) (hi : 2*N+1 ≤ i.val) : b i = 0 := by
  by_contra h
  exact no_lower_order N d R hR u b hb i hi h hc



theorem low_zero_of_mem (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : Fin 4 → ℝ)
    (hu : direction k l s T a ∈ globalAdmissibleSubmodule
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT))
    (hNl : N < l) (i : Fin 2) : a (i.castAdd 2) = 0 := by
  obtain ⟨c, hc⟩ := (mem_globalAdmissibleSubmodule_iff _ _ _ _).mp hu
  have hb := direction_hasCoefficients k l (N+(k+l)) s T t₀ hk hl hT
    (by omega) (by omega) a ()
  let j : Fin (2*(N+(k+l))+1) :=
    if i = 0 then realIndex ⟨l-1, by omega⟩ else imaginaryIndex ⟨l-1, by omega⟩
  have hj : 2*N+1 ≤ j.val := by
    dsimp only [j]
    split_ifs <;> dsimp [realIndex, imaginaryIndex] <;> omega
  have heq := coefficient_above_eq_zero N (k+l) (Real.exp (-t₀)) (Real.exp_pos _)
    (fun z => direction k l s T a ((chart T t₀ hT).symm z))
    (directionCoefficients k l (N+(k+l)) s hk hl (by omega) (by omega) a)
    hb ⟨c (), hc ()⟩ j hj
  rw [directionCoefficients_low k l (N+(k+l)) s hk hl hkl] at heq
  exact (mul_eq_zero.mp heq).resolve_right
    (div_ne_zero (mul_ne_zero hs (Nat.cast_ne_zero.mpr hk.ne')) (by norm_num))

theorem high_zero_of_mem (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : Fin 4 → ℝ)
    (hu : direction k l s T a ∈ globalAdmissibleSubmodule
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT))
    (hNk : N < k) (i : Fin 2) : a (Fin.natAdd 2 i) = 0 := by
  obtain ⟨c, hc⟩ := (mem_globalAdmissibleSubmodule_iff _ _ _ _).mp hu
  have hb := direction_hasCoefficients k l (N+(k+l)) s T t₀ hk hl hT
    (by omega) (by omega) a ()
  let j : Fin (2*(N+(k+l))+1) :=
    if i = 0 then realIndex ⟨k-1, by omega⟩ else imaginaryIndex ⟨k-1, by omega⟩
  have hj : 2*N+1 ≤ j.val := by
    dsimp only [j]
    split_ifs <;> dsimp [realIndex, imaginaryIndex] <;> omega
  have heq := coefficient_above_eq_zero N (k+l) (Real.exp (-t₀)) (Real.exp_pos _)
    (fun z => direction k l s T a ((chart T t₀ hT).symm z))
    (directionCoefficients k l (N+(k+l)) s hk hl (by omega) (by omega) a)
    hb ⟨c (), hc ()⟩ j hj
  rw [directionCoefficients_high k l (N+(k+l)) s hk hl hkl] at heq
  exact (mul_eq_zero.mp heq).resolve_right
    (div_ne_zero (mul_ne_zero hs (Nat.cast_ne_zero.mpr hl.ne')) (by norm_num))

/-- Complete component criterion, for every order, not just individual axes. -/
theorem direction_mem_global_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : Fin 4 → ℝ) :
    direction k l s T a ∈ globalAdmissibleSubmodule
      (fun _ : Unit => N) (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT) ↔
      (N < l → a 0 = 0 ∧ a 1 = 0) ∧ (N < k → a 2 = 0 ∧ a 3 = 0) := by
  constructor
  · intro hu
    exact ⟨fun h => ⟨low_zero_of_mem k l N s T t₀ hk hl hkl hs hT a hu h 0,
      low_zero_of_mem k l N s T t₀ hk hl hkl hs hT a hu h 1⟩,
      fun h => ⟨high_zero_of_mem k l N s T t₀ hk hl hkl hs hT a hu h 0,
      high_zero_of_mem k l N s T t₀ hk hl hkl hs hT a hu h 1⟩⟩
  · intro ha
    let G := globalAdmissibleSubmodule (fun _ : Unit => N)
      (fun _ => Real.exp (-t₀)) (fun _ => chart T t₀ hT)
    have hlo (i : Fin 2) : a (i.castAdd 2) • coordinate k l s T (i.castAdd 2) ∈ G := by
      by_cases h : l ≤ N
      · exact G.smul_mem _ (physical_low_mem_globalAdmissibleSubmodule k l N s T t₀ hT hl h i)
      · have hz : a (i.castAdd 2) = 0 := by
          fin_cases i <;> simp [ha.1 (by omega)]
        rw [hz, zero_smul]
        exact G.zero_mem
    have hhi (i : Fin 2) : a (Fin.natAdd 2 i) • coordinate k l s T (Fin.natAdd 2 i) ∈ G := by
      by_cases h : k ≤ N
      · exact G.smul_mem _ (physical_high_mem_globalAdmissibleSubmodule k l N s T t₀ hT hk h i)
      · have hz : a (Fin.natAdd 2 i) = 0 := by
          fin_cases i <;> simp [ha.2 (by omega)]
        rw [hz, zero_smul]
        exact G.zero_mem
    exact G.add_mem (G.add_mem (G.add_mem (hlo 0) (hlo 1)) (hhi 0)) (hhi 1)

theorem direction_mem_paperHarmonicSpace_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : Fin 4 → ℝ) :
    direction k l s T a ∈
      paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
        (fun _ => chart T t₀ hT)
        (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk.ne' hl.ne' hs)) ↔
      (N < l → a 0 = 0 ∧ a 1 = 0) ∧ (N < k → a 2 = 0 ∧ a 3 = 0) := by
  rw [direction_eq_linearCoordinate k l s T hk.ne' hl.ne' hs,
    linearCoordinate_mem_paperHarmonicSpace_iff k l N s T t₀ hk.ne' hl.ne' hs hT,
    ← direction_eq_linearCoordinate k l s T hk.ne' hl.ne' hs]
  exact direction_mem_global_iff k l N s T t₀ hk hl hkl hs hT a



/-- The actual ambient direction submodule, pulled back from the literal
article H. No compactification Geometry is supplied as an input. -/
def admissibleDirections (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : s ≠ 0) (hT : T ≤ t₀) :
    Submodule ℝ FraserSargentParametrization.Ambient :=
  (paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
    (fun _ => chart T t₀ hT)
    (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk.ne' hl.ne' hs))).comap
    (HigherCodimensionAdmissibleCoordinates.ambientLinearCoordinates
      (exteriorC2Immersion k l s T hk.ne' hl.ne' hs))

theorem mem_admissibleDirections_iff (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (a : FraserSargentParametrization.Ambient) :
    a ∈ admissibleDirections k l N s T t₀ hk hl hs hT ↔
      (N < l → a.ofLp 0 = 0 ∧ a.ofLp 1 = 0) ∧
      (N < k → a.ofLp 2 = 0 ∧ a.ofLp 3 = 0) := by
  change linearCoordinate (exteriorC2Immersion k l s T hk.ne' hl.ne' hs) a ∈
    paperHarmonicSpace (𝓡∂ 2) (fun _ : Unit => N) (fun _ => Real.exp (-t₀))
      (fun _ => chart T t₀ hT)
      (metricAtOne (FraserSargentIntrinsicEnd.metric k l s T hk.ne' hl.ne' hs)) ↔ _
  have heq := direction_eq_linearCoordinate k l s T hk.ne' hl.ne' hs a.ofLp
  rw [WithLp.toLp_ofLp] at heq
  rw [← heq]
  exact direction_mem_paperHarmonicSpace_iff k l N s T t₀ hk hl hkl hs hT a.ofLp

/-- In the intermediate window exactly the low two-dimensional coordinate
plane survives; this is a statement about every ambient direction. -/
theorem mem_admissibleDirections_mid (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hlN : l ≤ N) (hNk : N < k) (a : FraserSargentParametrization.Ambient) :
    a ∈ admissibleDirections k l N s T t₀ hk hl hs hT ↔
      a.ofLp 2 = 0 ∧ a.ofLp 3 = 0 := by
  rw [mem_admissibleDirections_iff k l N s T t₀ hk hl hkl hs hT]
  simp [show ¬ N < l by omega, hNk]

theorem admissibleDirections_eq_top (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hkN : k ≤ N) : admissibleDirections k l N s T t₀ hk hl hs hT = ⊤ := by
  ext a
  rw [mem_admissibleDirections_iff k l N s T t₀ hk hl hkl hs hT]
  simp [show ¬ N < l by omega, show ¬ N < k by omega]

theorem admissibleDirections_eq_bot (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hNl : N < l) : admissibleDirections k l N s T t₀ hk hl hs hT = ⊥ := by
  ext a
  rw [mem_admissibleDirections_iff k l N s T t₀ hk hl hkl hs hT, Submodule.mem_bot]
  constructor
  · intro ha
    have hlo := ha.1 hNl
    have hhi := ha.2 (show N < k by omega)
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [hlo, hhi]
  · rintro rfl
    simp



/-- Restriction to the low components gives an actual linear equivalence
in the intermediate order window. -/
def lowDirectionEquiv (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hlN : l ≤ N) (hNk : N < k) :
    admissibleDirections k l N s T t₀ hk hl hs hT ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun a i := a.val.ofLp (i.castAdd 2)
  invFun b := ⟨WithLp.toLp 2 ![b 0, b 1, 0, 0],
    (mem_admissibleDirections_mid k l N s T t₀ hk hl hkl hs hT hlN hNk _).mpr
      (by simp)⟩
  left_inv a := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    have ha := (mem_admissibleDirections_mid k l N s T t₀ hk hl hkl hs hT hlN hNk a.val).mp a.property
    funext i
    fin_cases i <;> simp [ha]
  right_inv b := by
    funext i
    fin_cases i <;> simp
  map_add' a b := by
    funext i
    rfl
  map_smul' r a := by
    funext i
    rfl

theorem finrank_admissibleDirections_low (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hNl : N < l) :
    Module.finrank ℝ (admissibleDirections k l N s T t₀ hk hl hs hT) = 0 := by
  rw [admissibleDirections_eq_bot k l N s T t₀ hk hl hkl hs hT hNl]
  simp

theorem finrank_admissibleDirections_mid (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hlN : l ≤ N) (hNk : N < k) :
    Module.finrank ℝ (admissibleDirections k l N s T t₀ hk hl hs hT) = 2 := by
  rw [(lowDirectionEquiv k l N s T t₀ hk hl hkl hs hT hlN hNk).finrank_eq]
  simp

theorem finrank_admissibleDirections_high (k l N : ℕ) (s T t₀ : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hkl : l < k) (hs : s ≠ 0) (hT : T ≤ t₀)
    (hkN : k ≤ N) :
    Module.finrank ℝ (admissibleDirections k l N s T t₀ hk hl hs hT) = 4 := by
  rw [admissibleDirections_eq_top k l N s T t₀ hk hl hkl hs hT hkN]
  simp [FraserSargentParametrization.Ambient]

end SteklovLean.FraserSargentAdmissibleDirections

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.direction_eq_linearCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.direction_eq_linearCoordinate

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.direction_hasCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.direction_hasCoefficients

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.directionCoefficients_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.directionCoefficients_low

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.directionCoefficients_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.directionCoefficients_high

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.coefficient_above_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.coefficient_above_eq_zero

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.low_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.low_zero_of_mem

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.high_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.high_zero_of_mem

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.direction_mem_global_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.direction_mem_global_iff

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.direction_mem_paperHarmonicSpace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.direction_mem_paperHarmonicSpace_iff

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.mem_admissibleDirections_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.mem_admissibleDirections_iff

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.mem_admissibleDirections_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.mem_admissibleDirections_mid

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.admissibleDirections_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.admissibleDirections_eq_top

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.admissibleDirections_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.admissibleDirections_eq_bot

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_low

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_mid

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.finrank_admissibleDirections_high

/-- info: 'SteklovLean.FraserSargentAdmissibleDirections.lowDirectionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentAdmissibleDirections.lowDirectionEquiv
