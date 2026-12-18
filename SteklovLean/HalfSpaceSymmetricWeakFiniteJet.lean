module

public import SteklovLean.HalfSpaceLocalWeakFiniteJet
public import SteklovLean.WeakMixedDerivativeRecovery

@[expose] public section

/-!
# Symmetric two-dimensional weak jets

A symmetric scalar derivative of order `m` in two dimensions has only
`m + 1` components, indexed by the number of normal (`0`) directions.
This representation is the natural target of the boundary PDE induction;
it expands canonically to the ordered-word representation consumed by the
reflection and Sobolev endpoint.
-/

noncomputable section

open MeasureTheory Set

namespace SteklovLean.HalfSpaceSymmetricWeakFiniteJet

open WeakDeriv HalfSpaceLocalWeakFiniteJet
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane

/-- A symmetric scalar weak jet through `depth`.  Component `k : Fin (m+1)`
at order `m` has exactly `k` normal indices.  Tangential differentiation
preserves `k`, while normal differentiation increments it. -/
structure SymmetricUpperWeakFiniteJet (depth : ℕ) (V : Set CoordinatePlane) where
  slot : (m : ℕ) → Fin (m + 1) → CoordinatePlane → ℝ
  memLp : ∀ m, m ≤ depth → ∀ k, MemLp (slot m k) 2 ν
  tangent : ∀ m, m < depth → ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (slot m k) (slot (m + 1) k.castSucc) (coordinateAxis 1) V
  normal : ∀ m, m < depth → ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (slot m k) (slot (m + 1) k.succ) (coordinateAxis 0) V

/-- Replace the uncertified layer immediately above a finite jet.  Values at
all already certified orders are unchanged.  The successor layer is formed
by appending the pure-normal component to the tangentially obtained family. -/
def SymmetricUpperWeakFiniteJet.nextSlot
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ) :
    (m : ℕ) → Fin (m + 1) → CoordinatePlane → ℝ := fun m ↦
  if h : m = depth + 1 then by
    subst m
    exact Fin.snoc G P
  else data.slot m

@[simp] theorem SymmetricUpperWeakFiniteJet.nextSlot_top
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ) (k : Fin (depth + 2)) :
    data.nextSlot G P (depth + 1) k =
      Fin.snoc (α := fun _ ↦ CoordinatePlane → ℝ) G P k := by
  simp [SymmetricUpperWeakFiniteJet.nextSlot]

@[simp] theorem SymmetricUpperWeakFiniteJet.nextSlot_of_le
    {depth m : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ) (hm : m ≤ depth) (k : Fin (m + 1)) :
    data.nextSlot G P m k = data.slot m k := by
  simp [SymmetricUpperWeakFiniteJet.nextSlot, show m ≠ depth + 1 by omega]

/-- Rebase a finite jet on a newly chosen successor layer.  Since no field of
the old structure refers above `depth`, all previous weak identities and
`L²` facts transfer definitionally after rewriting by `nextSlot_of_le`. -/
def SymmetricUpperWeakFiniteJet.withNextSlot
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ) : SymmetricUpperWeakFiniteJet depth V where
  slot := data.nextSlot G P
  memLp m hm k := by
    rw [data.nextSlot_of_le G P hm k]
    exact data.memLp m hm k
  tangent m hm k := by
    rw [data.nextSlot_of_le G P (Nat.le_of_lt hm) k]
    rw [data.nextSlot_of_le G P hm k.castSucc]
    exact data.tangent m hm k
  normal m hm k := by
    rw [data.nextSlot_of_le G P (Nat.le_of_lt hm) k]
    rw [data.nextSlot_of_le G P hm k.succ]
    exact data.normal m hm k

/-- Exactly the new top layer required to promote a symmetric jet by one
order.  For every old top component, both the tangential and normal reading
land in the shared symmetric successor layer. -/
structure SymmetricUpperWeakFiniteJet.TopGain
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) where
  memLp : ∀ k, MemLp (data.slot (depth + 1) k) 2 ν
  tangent : ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (data.slot (depth + 1) k.castSucc)
      (coordinateAxis 1) V
  normal : ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (data.slot (depth + 1) k.succ)
      (coordinateAxis 0) V

/-- Reduced PDE input for one new symmetric level.  Tangential gain supplies
all successor components except the final pure-normal one; the latter is the
single component that must be obtained by normal flux inversion. -/
structure SymmetricUpperWeakFiniteJet.TangentialPureNormalGain
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) where
  memLp : ∀ k, MemLp (data.slot (depth + 1) k) 2 ν
  tangent : ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (data.slot (depth + 1) k.castSucc)
      (coordinateAxis 1) V
  pureNormal :
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth (Fin.last depth))
      (data.slot (depth + 1) (Fin.last depth).succ)
      (coordinateAxis 0) V

/-- Boundary-Dirichlet form of a one-level gain.  The energy estimate is
needed only for the pure tangential top component.  It supplies its new
tangential derivative, while the normal links form the chain recovered from
the differentiated elliptic equation.  Mixed weak derivatives then generate
the tangential links for every component containing a normal direction. -/
structure SymmetricUpperWeakFiniteJet.PureTangentialNormalGain
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) where
  memLp : ∀ k, MemLp (data.slot (depth + 1) k) 2 ν
  pureTangent :
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) (data.slot (depth + 1) 0)
      (coordinateAxis 1) V
  normal : ∀ k,
    HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (data.slot (depth + 1) k.succ)
      (coordinateAxis 0) V

/-- The pure-tangential seed and the normal PDE chain give the complete top
gain.  For component `k+1`, commute the old normal derivative into the old
component with `k+1` normals past the newly known normal derivative of the
component with `k` normals. -/
theorem SymmetricUpperWeakFiniteJet.PureTangentialNormalGain.toTopGain
    {depth : ℕ} {V : Set CoordinatePlane}
    {data : SymmetricUpperWeakFiniteJet depth V}
    (gain : data.PureTangentialNormalGain) : data.TopGain where
  memLp := gain.memLp
  normal := gain.normal
  tangent k := by
    refine Fin.cases gain.pureTangent (fun p ↦ ?_) k
    cases depth with
    | zero => exact Fin.elim0 p
    | succ d =>
      have hnormalParent : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot d p)
          (data.slot (d + 1) p.succ) (coordinateAxis 0) V :=
        data.normal d (by omega) p
      have htangentParent : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot d p)
          (data.slot (d + 1) p.castSucc) (coordinateAxis 1) V :=
        data.tangent d (by omega) p
      have hnormalNext : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot (d + 1) p.castSucc)
          (data.slot (d + 1 + 1) p.castSucc.succ)
          (coordinateAxis 0) V := gain.normal p.castSucc
      have H := WeakMixedDerivativeRecovery.recover volume
        htangentParent hnormalParent hnormalNext
      convert H using 1 <;> congr

/-- Mixed weak derivatives recover every nonterminal normal link from the
two recurrences at the preceding level and tangential gain at the new level.
Thus one pure-normal flux inversion completes the entire symmetric top gain. -/
theorem SymmetricUpperWeakFiniteJet.TangentialPureNormalGain.toTopGain
    {depth : ℕ} {V : Set CoordinatePlane}
    {data : SymmetricUpperWeakFiniteJet depth V}
    (gain : data.TangentialPureNormalGain) : data.TopGain where
  memLp := gain.memLp
  tangent := gain.tangent
  normal k := by
    by_cases hlast : k = Fin.last depth
    · subst k
      exact gain.pureNormal
    · cases depth with
      | zero =>
          exact (hlast (by simpa using Fin.eq_zero k)).elim
      | succ d =>
       have hklt : k.val < d + 1 := by
        have hkle : k.val ≤ d + 1 := Nat.le_of_lt_succ k.isLt
        have hkne : k.val ≠ d + 1 := by
          intro heq
          apply hlast
          exact Fin.ext heq
        omega
       let p : Fin (d + 1) := ⟨k.val, hklt⟩
       let knext : Fin (d + 1 + 1) := ⟨k.val + 1, by omega⟩
       have htanParent : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot d p)
          (data.slot (d + 1) k) (coordinateAxis 1) V := by
        have H := data.tangent d (by omega) p
        convert H using 1
        congr 2
       have hnormalParent : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot d p)
          (data.slot (d + 1) knext) (coordinateAxis 0) V := by
        have H := data.normal d (by omega) p
        convert H using 1
        congr 2
       have htanNext : HasWeakLineDerivAtOnLocallyL2 volume
          (data.slot (d + 1) knext)
          (data.slot (d + 1 + 1) k.succ) (coordinateAxis 1) V := by
        have H := gain.tangent knext
        convert H using 1
        congr 2
       exact WeakMixedDerivativeRecovery.recover volume
        hnormalParent htanParent htanNext

/-- Restrict every weak equation to a smaller boundary neighborhood. -/
def SymmetricUpperWeakFiniteJet.restrict
    {depth : ℕ} {V W : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) (hWV : W ⊆ V) :
    SymmetricUpperWeakFiniteJet depth W where
  slot := data.slot
  memLp := data.memLp
  tangent m hm k := (data.tangent m hm k).restrict hWV
  normal m hm k := (data.normal m hm k).restrict hWV

/-- Forget the top levels of a symmetric finite jet. -/
def SymmetricUpperWeakFiniteJet.truncate
    {depth larger : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet larger V) (hdepth : depth ≤ larger) :
    SymmetricUpperWeakFiniteJet depth V where
  slot := data.slot
  memLp m hm := data.memLp m (hm.trans hdepth)
  tangent m hm := data.tangent m (lt_of_lt_of_le hm hdepth)
  normal m hm := data.normal m (lt_of_lt_of_le hm hdepth)

/-- Promote a symmetric jet by one order from precisely one `TopGain`.
The slot family is unchanged; the constructor adds only the newly verified
top `L²` layer and its two weak recurrences. -/
def SymmetricUpperWeakFiniteJet.promote
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) (gain : data.TopGain) :
    SymmetricUpperWeakFiniteJet (depth + 1) V where
  slot := data.slot
  memLp m hm k := by
    by_cases hmd : m ≤ depth
    · exact data.memLp m hmd k
    · have heq : m = depth + 1 := by omega
      subst m
      exact gain.memLp k
  tangent m hm k := by
    by_cases hmd : m < depth
    · exact data.tangent m hmd k
    · have heq : m = depth := by omega
      subst m
      exact gain.tangent k
  normal m hm k := by
    by_cases hmd : m < depth
    · exact data.normal m hmd k
    · have heq : m = depth := by omega
      subst m
      exact gain.normal k

/-- Promote using newly constructed representatives rather than requiring the
old finite jet to have guessed its uncertified successor layer in advance.
`G` contains all components with at least one tangential direction and `P`
is the single pure-normal component.  Mixed recovery supplies every remaining
normal recurrence. -/
def SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ)
    (hGLp : ∀ k, MemLp (G k) 2 ν) (hPLp : MemLp P 2 ν)
    (hG : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (G k) (coordinateAxis 1) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth (Fin.last depth)) P (coordinateAxis 0) V) :
    SymmetricUpperWeakFiniteJet (depth + 1) V := by
  let rebased := data.withNextSlot G P
  have hgain : rebased.TangentialPureNormalGain := by
    refine
      { memLp := ?_
        tangent := ?_
        pureNormal := ?_ }
    · intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simpa [rebased, SymmetricUpperWeakFiniteJet.withNextSlot] using hPLp
      · simpa [rebased, SymmetricUpperWeakFiniteJet.withNextSlot] using hGLp i
    · intro k
      simpa [rebased, SymmetricUpperWeakFiniteJet.withNextSlot] using hG k
    · simpa [rebased, SymmetricUpperWeakFiniteJet.withNextSlot] using hP
  exact rebased.promote hgain.toTopGain

/-- Promote from the boundary-Dirichlet gain using the actual representatives
constructed by the tangential energy seed and the normal PDE recurrence. -/
def SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (H : Fin (depth + 2) → CoordinatePlane → ℝ)
    (hHLp : ∀ k, MemLp (H k) 2 ν)
    (hT : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) (H 0) (coordinateAxis 1) V)
    (hN : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (H k.succ) (coordinateAxis 0) V) :
    SymmetricUpperWeakFiniteJet (depth + 1) V := by
  let G : Fin (depth + 1) → CoordinatePlane → ℝ := fun k ↦ H k.castSucc
  let P : CoordinatePlane → ℝ := H (Fin.last (depth + 1))
  let rebased := data.withNextSlot G P
  have hsnoc : Fin.snoc G P = H := by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [G, P]
  have hgain : rebased.PureTangentialNormalGain := by
    refine
      { memLp := ?_
        pureTangent := ?_
        normal := ?_ }
    · intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simpa [rebased, G, P, SymmetricUpperWeakFiniteJet.withNextSlot] using
          hHLp (Fin.last (depth + 1))
      · simpa [rebased, G, P, SymmetricUpperWeakFiniteJet.withNextSlot] using
          hHLp i.castSucc
    · simpa [rebased, G, P, SymmetricUpperWeakFiniteJet.withNextSlot] using hT
    · intro k
      simpa [rebased, SymmetricUpperWeakFiniteJet.withNextSlot, hsnoc] using hN k
  exact rebased.promote hgain.toTopGain

@[simp] theorem SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal_slot_top
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (H : Fin (depth + 2) → CoordinatePlane → ℝ)
    (hHLp : ∀ k, MemLp (H k) 2 ν)
    (hT : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) (H 0) (coordinateAxis 1) V)
    (hN : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (H k.succ) (coordinateAxis 0) V)
    (k : Fin (depth + 2)) :
    (data.promoteWithPureTangentialNormal H hHLp hT hN).slot
        (depth + 1) k = H k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k <;>
    simp [SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal,
      SymmetricUpperWeakFiniteJet.promote,
      SymmetricUpperWeakFiniteJet.withNextSlot]

@[simp] theorem SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal_slot_of_le
    {depth m : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (H : Fin (depth + 2) → CoordinatePlane → ℝ)
    (hHLp : ∀ k, MemLp (H k) 2 ν)
    (hT : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth 0) (H 0) (coordinateAxis 1) V)
    (hN : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (H k.succ) (coordinateAxis 0) V)
    (hm : m ≤ depth) (k : Fin (m + 1)) :
    (data.promoteWithPureTangentialNormal H hHLp hT hN).slot m k =
      data.slot m k := by
  simp [SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal,
    SymmetricUpperWeakFiniteJet.promote,
    SymmetricUpperWeakFiniteJet.withNextSlot,
    data.nextSlot_of_le (fun k ↦ H k.castSucc)
      (H (Fin.last (depth + 1))) hm k]

@[simp] theorem SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal_slot_of_le
    {depth m : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ)
    (hGLp : ∀ k, MemLp (G k) 2 ν) (hPLp : MemLp P 2 ν)
    (hG : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (G k) (coordinateAxis 1) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth (Fin.last depth)) P (coordinateAxis 0) V)
    (hm : m ≤ depth) (k : Fin (m + 1)) :
    (data.promoteWithTangentialPureNormal G P hGLp hPLp hG hP).slot m k =
      data.slot m k := by
  simp [SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal,
    SymmetricUpperWeakFiniteJet.promote, SymmetricUpperWeakFiniteJet.withNextSlot,
    data.nextSlot_of_le G P hm k]

@[simp] theorem SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal_slot_tangent
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ)
    (hGLp : ∀ k, MemLp (G k) 2 ν) (hPLp : MemLp P 2 ν)
    (hG : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (G k) (coordinateAxis 1) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth (Fin.last depth)) P (coordinateAxis 0) V)
    (k : Fin (depth + 1)) :
    (data.promoteWithTangentialPureNormal G P hGLp hPLp hG hP).slot
        (depth + 1) k.castSucc = G k := by
  simp [SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal,
    SymmetricUpperWeakFiniteJet.promote, SymmetricUpperWeakFiniteJet.withNextSlot]

@[simp] theorem SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal_slot_pureNormal
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V)
    (G : Fin (depth + 1) → CoordinatePlane → ℝ)
    (P : CoordinatePlane → ℝ)
    (hGLp : ∀ k, MemLp (G k) 2 ν) (hPLp : MemLp P 2 ν)
    (hG : ∀ k, HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth k) (G k) (coordinateAxis 1) V)
    (hP : HasWeakLineDerivAtOnLocallyL2 volume
      (data.slot depth (Fin.last depth)) P (coordinateAxis 0) V) :
    (data.promoteWithTangentialPureNormal G P hGLp hPLp hG hP).slot
        (depth + 1) (Fin.last (depth + 1)) = P := by
  simp [SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal,
    SymmetricUpperWeakFiniteJet.promote, SymmetricUpperWeakFiniteJet.withNextSlot]

/-- The number of normal directions in an ordered derivative word. -/
def normalCount (directions : List (Fin 2)) : ℕ := directions.count 0

theorem normalCount_le_length (directions : List (Fin 2)) :
    normalCount directions ≤ directions.length :=
  List.count_le_length

/-- Expand a symmetric jet to all ordered derivative words. -/
def orderedJet {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) :
    List (Fin 2) → CoordinatePlane → ℝ :=
  fun directions ↦ data.slot directions.length
    ⟨normalCount directions, Nat.lt_succ_of_le (normalCount_le_length directions)⟩

theorem orderedJet_cons_zero {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) (directions : List (Fin 2)) :
    orderedJet data (0 :: directions) =
      data.slot (directions.length + 1)
        (⟨normalCount directions,
          Nat.lt_succ_of_le (normalCount_le_length directions)⟩ :
          Fin (directions.length + 1)).succ := by
  unfold orderedJet normalCount
  congr 1
  apply Fin.ext
  simp

theorem orderedJet_cons_one {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) (directions : List (Fin 2)) :
    orderedJet data (1 :: directions) =
      data.slot (directions.length + 1)
        (⟨normalCount directions,
          Nat.lt_succ_of_le (normalCount_le_length directions)⟩ :
          Fin (directions.length + 1)).castSucc := by
  unfold orderedJet normalCount
  congr 1

/-- Symmetric component data canonically satisfy the full ordered local-jet
interface.  This theorem removes every mixed-index permutation from the
downstream reflection and Sobolev arguments. -/
theorem SymmetricUpperWeakFiniteJet.toLocal
    {depth : ℕ} {V : Set CoordinatePlane}
    (data : SymmetricUpperWeakFiniteJet depth V) :
    LocalUpperWeakFiniteJet depth V (orderedJet data) where
  memLp directions hlength :=
    data.memLp directions.length hlength _
  weak directions i hlength := by
    fin_cases i
    · change HasWeakLineDerivAtOnLocallyL2 volume
        (orderedJet data directions) (orderedJet data (0 :: directions))
          (coordinateAxis 0) V
      rw [orderedJet_cons_zero]
      simpa only [orderedJet] using data.normal directions.length hlength
        ⟨normalCount directions, Nat.lt_succ_of_le (normalCount_le_length directions)⟩
    · change HasWeakLineDerivAtOnLocallyL2 volume
        (orderedJet data directions) (orderedJet data (1 :: directions))
          (coordinateAxis 1) V
      rw [orderedJet_cons_one]
      simpa only [orderedJet] using data.tangent directions.length hlength
        ⟨normalCount directions, Nat.lt_succ_of_le (normalCount_le_length directions)⟩

end SteklovLean.HalfSpaceSymmetricWeakFiniteJet

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.toLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.toLocal

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promote

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.TangentialPureNormalGain.toTopGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.TangentialPureNormalGain.toTopGain

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.PureTangentialNormalGain.toTopGain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.PureTangentialNormalGain.toTopGain

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithTangentialPureNormal

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal

/-- info: 'SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal_slot_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceSymmetricWeakFiniteJet.SymmetricUpperWeakFiniteJet.promoteWithPureTangentialNormal_slot_of_le

end AxiomCheck
