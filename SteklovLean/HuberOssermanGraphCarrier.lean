module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
-/

public import SteklovLean.RegularEndGraph
public import SteklovLean.HuberOssermanBridge
public import SteklovLean.HuberOssermanConformal
public import SteklovLean.HuberOssermanConformalMetric

@[expose] public section

/-!
# The supplied exterior graph as an annular cylinder carrier

This module records the topological part of the graph-to-cylinder interface.  A continuous
height on an exterior base is transported through the explicit flat pole coordinate
`z = exp (t + i theta)`.  The result is a continuous injective carrier map into the relative
ambient exterior region.  No induced metric, area formula, finite-total-curvature statement,
conformal uniformization, or identification with a paper end is inferred.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SteklovLean.HuberOssermanGraphCarrier

open SteklovLean.RegularEndGraph
open SteklovLean.HuberOssermanBridge

abbrev exteriorCylinderDomain (R : ℝ) :=
  Set.Ioi (Real.log R) × AddCircle (2 * Real.pi)

/-- The flat pole coordinate, represented in the `WithLp` plane used by the exterior graph.
The radius inequality is the only geometric information in this definition. -/
def exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R) :
    exteriorCylinderDomain R → exteriorBase R :=
  fun p ↦ ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2)), by
    have hnorm : ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ =
        ‖cylinderPoleCoordCircle p.1.1 p.2‖ := by
      rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
      congr 1
      simp [Complex.normSq]
      ring
    rw [hnorm, norm_cylinderPoleCoordCircle]
    have hexp : R < Real.exp p.1.1 := by
      calc
        R = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ < Real.exp p.1.1 := Real.exp_lt_exp.mpr p.1.2
    exact hexp⟩

/- The explicit carrier map has the exact pole radius on its exterior-base value. -/
theorem norm_exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R)
    (p : exteriorCylinderDomain R) :
    ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ = Real.exp (p.1 : ℝ) := by
  have hnorm : ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ =
      ‖cylinderPoleCoordCircle p.1.1 p.2‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
    congr 1
    simp [Complex.normSq]
    ring
  change ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))‖ = Real.exp (p.1 : ℝ)
  rw [hnorm, norm_cylinderPoleCoordCircle]

/- The named flat density is also the squared norm of the actual WithLp-valued exterior-base
   carrier.  This is the precise scalar seam needed before any graph-carrier measure consumer; it
   remains unrelated to induced graph area. -/
theorem modelConformalCoordinateFactorCircle_eq_norm_sq_exteriorBaseCylinderMap
    {R : ℝ} (hR : 0 < R) (p : exteriorCylinderDomain R) :
    HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2) =
      ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ ^ 2 := by
  rw [HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle,
    HuberOssermanBridge.norm_cylinderPoleCoordCircle,
    norm_exteriorBaseCylinderMap hR]

/-- The exterior-base cylinder map is continuous on its typed cylinder domain. -/
theorem continuous_exteriorBaseCylinderMap {R : ℝ} (hR : 0 < R) :
    Continuous (exteriorBaseCylinderMap hR) := by
  apply Continuous.subtype_mk
  have hcoord : Continuous (fun p : exteriorCylinderDomain R ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))) := by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous.comp
      (Complex.equivRealProdCLM.continuous.comp
        (continuous_cylinderPoleCoordCircleUncurried_Ioi (Real.log R)))
  exact hcoord

/-- The exterior-base cylinder map is injective: its complex pole coordinate recovers both the
longitudinal coordinate and the angular quotient. -/
theorem exteriorBaseCylinderMap_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (exteriorBaseCylinderMap hR) := by
  rintro ⟨t, θ⟩ ⟨s, φ⟩ h
  have hval := congrArg Subtype.val h
  have hcoord := congrArg (fun x : WithLp 2 (ℝ × ℝ) ↦
      Complex.equivRealProdCLM.symm
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) x)) hval
  change cylinderPoleCoordCircle t.1 θ = cylinderPoleCoordCircle s.1 φ at hcoord
  change cylinderPoleCoordCircleUncurried (t.1, θ) =
    cylinderPoleCoordCircleUncurried (s.1, φ) at hcoord
  have hpair := injective_cylinderPoleCoordCircleUncurried hcoord
  have ht : t = s := Subtype.ext (congrArg Prod.fst hpair)
  have hθ : θ = φ := congrArg Prod.snd hpair
  exact Prod.ext ht hθ

/-- The flat pole coordinate covers the whole supplied exterior base.  This is a surjectivity
statement for the explicit flat carrier, not a uniformization or an identification with a
geometric end. -/
theorem exteriorBaseCylinderMap_surjective {R : ℝ} (hR : 0 < R) :
    Function.Surjective (exteriorBaseCylinderMap hR) := by
  intro x
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let z : ℂ := Complex.equivRealProdCLM.symm (e x.1)
  have hnorm : ‖z‖ = ‖x.1‖ := by
    change ‖Complex.equivRealProdCLM.symm (e x.1)‖ = ‖x.1‖
    have he : e x.1 = ((x.1).fst, (x.1).snd) := rfl
    rw [he]
    rw [Complex.norm_def, Complex.equivRealProdCLM_symm_apply,
      WithLp.prod_norm_eq_of_L2]
    congr 1
    simp [Complex.normSq, e, WithLp.prodContinuousLinearEquiv]
    ring
  have hz : Real.exp (Real.log R) < ‖z‖ := by
    rw [hnorm, Real.exp_log hR]
    exact x.2
  have hzrange : z ∈ Set.range (cylinderPoleCoordCircleUncurried_Ioi (Real.log R)) := by
    rw [range_cylinderPoleCoordCircleUncurried_Ioi_of]
    exact hz
  obtain ⟨p, hp⟩ := hzrange
  refine ⟨p, ?_⟩
  apply Subtype.ext
  apply e.injective
  change e (e.symm (Complex.equivRealProdCLM (cylinderPoleCoordCircle p.1.1 p.2))) = e x.1
  rw [e.apply_symm_apply]
  simpa [z, cylinderPoleCoordCircleUncurried_Ioi, cylinderPoleCoordCircleUncurried] using
    congrArg Complex.equivRealProdCLM hp

/-- The linear conversion from a complex pole coordinate to the `WithLp` plane preserves the
Euclidean norm exactly. -/
theorem norm_complexPoleToWithLp (z : ℂ) :
    ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
        (Complex.equivRealProdCLM z)‖ = ‖z‖ := by
  rw [WithLp.prod_norm_eq_of_L2, Complex.norm_def]
  congr 1
  simp [Complex.normSq]
  ring

/-- The complex exterior region and the `WithLp` exterior-base region are homeomorphic by the
explicit real/complex linear identifications.  This is a coordinate homeomorphism, not a
geometric-end uniformization. -/
noncomputable def complexPoleToExteriorBaseHomeomorph {R : ℝ} (hR : 0 < R) :
    {z : ℂ // R < ‖z‖} ≃ₜ exteriorBase R := by
  let h : ℂ ≃ₜ WithLp 2 (ℝ × ℝ) :=
    Complex.equivRealProdCLM.toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toHomeomorph
  exact h.subtype (fun z ↦ by
    change R < ‖z‖ ↔ R < ‖(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM z)‖
    rw [norm_complexPoleToWithLp])

/-- The flat tail homeomorphism, after the harmless equality `exp (log R) = R`, has target the
actual exterior base used by the graph carrier. -/
noncomputable def exteriorBaseCylinderHomeomorph {R : ℝ} (hR : 0 < R) :
    exteriorCylinderDomain R ≃ₜ exteriorBase R := by
  let hsets : {z : ℂ // Real.exp (Real.log R) < ‖z‖} ≃ₜ
      {z : ℂ // R < ‖z‖} :=
    Homeomorph.setCongr (by
      ext z
      rw [Real.exp_log hR])
  exact (cylinderPoleCoordTailHomeomorph (Real.log R)).trans
    (hsets.trans (complexPoleToExteriorBaseHomeomorph hR))

/-- The flat cylinder homeomorphism has exactly the previously defined pole-coordinate base map
as its underlying function. -/
theorem exteriorBaseCylinderHomeomorph_apply {R : ℝ} (hR : 0 < R)
    (p : exteriorCylinderDomain R) :
    exteriorBaseCylinderHomeomorph hR p = exteriorBaseCylinderMap hR p := by
  apply Subtype.ext
  change (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
      (Complex.equivRealProdCLM (cylinderPoleCoordTailHomeomorph (Real.log R) p : ℂ)) = _
  rw [cylinderPoleCoordTailHomeomorph_apply]
  rfl

/-- The explicit flat pole coordinate is a set-theoretic equivalence with the supplied exterior
base.  No continuity of this inverse is packaged here, so this is not a homeomorphism or a
uniformization theorem. -/
noncomputable def exteriorBaseCylinderEquiv {R : ℝ} (hR : 0 < R) :
    exteriorCylinderDomain R ≃ exteriorBase R :=
  Equiv.ofBijective (exteriorBaseCylinderMap hR)
    ⟨exteriorBaseCylinderMap_injective hR, exteriorBaseCylinderMap_surjective hR⟩

/-- The supplied exterior graph transported to the flat annular cylinder.  Its codomain is the
relative ambient exterior region, so the omitted inner boundary is not silently filled in. -/
def exteriorGraphCylinderMap {R : ℝ} (hR : 0 < R)
    (f : exteriorBase R → ℝ) :
    exteriorCylinderDomain R → exteriorAmbientBase R :=
  exteriorGraphMapToAmbient f ∘ exteriorBaseCylinderMap hR

/-- A continuous exterior graph height gives a continuous annular graph-cylinder carrier. -/
theorem continuous_exteriorGraphCylinderMap {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Continuous (exteriorGraphCylinderMap hR f) :=
  (continuous_exteriorGraphMapToAmbient hf).comp
    (continuous_exteriorBaseCylinderMap hR)

/-- The annular graph-cylinder carrier is injective.  This is a topological graph statement only;
it does not make the cylinder coordinate conformal for the graph metric. -/
theorem exteriorGraphCylinderMap_injective {R : ℝ} (hR : 0 < R)
    (f : exteriorBase R → ℝ) :
    Function.Injective (exteriorGraphCylinderMap hR f) := by
  intro p q hpq
  apply exteriorBaseCylinderMap_injective hR
  simpa [exteriorGraphCylinderMap, Function.comp_def,
    exteriorGraphBaseProjection_exteriorGraphMapToAmbient] using
    congrArg exteriorGraphBaseProjection hpq

/-- Every compact logarithmic shell of the annular graph carrier is a closed embedding in the
relative ambient exterior region.  This is the compact-shell topological statement needed for
exhaustion bookkeeping; it is not a geometric end, an induced-area statement, or a conformal
chart theorem. -/
theorem isClosedEmbedding_exteriorGraphCylinderMap_compactShell
    {R S : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Topology.IsClosedEmbedding (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
        AddCircle (2 * Real.pi) ↦
      exteriorGraphCylinderMap hR f
        ((⟨(p.1 : ℝ), by
            exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
          Set.Ioi (Real.log R)), p.2)) := by
  apply Continuous.isClosedEmbedding
  · have ht : Continuous (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
        AddCircle (2 * Real.pi) ↦
      (⟨(p.1 : ℝ), by
        exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
        Set.Ioi (Real.log R))) := by
      apply (continuous_subtype_val.comp continuous_fst).subtype_mk
    exact (continuous_exteriorGraphCylinderMap hR hf).comp
      (ht.prodMk continuous_snd)
  · intro p q hpq
    have hpair := exteriorGraphCylinderMap_injective hR f hpq
    have hbase := congrArg (fun z : exteriorCylinderDomain R => z.1) hpair
    have ht : (p.1 : ℝ) = (q.1 : ℝ) :=
      congrArg (fun z : Set.Ioi (Real.log R) => (z : ℝ)) hbase
    have hangle : p.2 = q.2 :=
      congrArg (fun z : exteriorCylinderDomain R => z.2) hpair
    exact Prod.ext (Subtype.ext ht)
      hangle

/- The corresponding compactness statement is recorded separately from the closed-embedding
   theorem.  It is the compact-image fact used by a future exhaustion argument; the source shell
   is still a supplied flat carrier and the conclusion is not a compact geometric end theorem. -/
theorem isCompact_exteriorGraphCylinderMap_compactShell
    {R S : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    IsCompact (Set.range (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
        AddCircle (2 * Real.pi) ↦
      exteriorGraphCylinderMap hR f
        ((⟨(p.1 : ℝ), by
            exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
          Set.Ioi (Real.log R)), p.2))) := by
  let g : Set.Icc (Real.log R + 1) (Real.log S) × AddCircle (2 * Real.pi) →
      exteriorAmbientBase R := fun p ↦
    exteriorGraphCylinderMap hR f
      ((⟨(p.1 : ℝ), by
          exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
        Set.Ioi (Real.log R)), p.2)
  have hg : Continuous g := by
    have ht : Continuous (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
        AddCircle (2 * Real.pi) ↦
      (⟨(p.1 : ℝ), by
        exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
        Set.Ioi (Real.log R))) := by
      apply (continuous_subtype_val.comp continuous_fst).subtype_mk
    exact (continuous_exteriorGraphCylinderMap hR hf).comp
      (ht.prodMk continuous_snd)
  simpa [g] using (isCompact_univ.image hg)

/- Every point in the eventual longitudinal tail belongs to one of the compact shells above.  The
   statement is intentionally only a cofinal tail fact for the explicit carrier; it does not say
   that the paper's intrinsic end has been exhausted by these shells. -/
theorem exteriorGraphCylinderMap_mem_compactShell_at_exp
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) (hp : Real.log R + 1 ≤ (p.1 : ℝ)) :
    exteriorGraphCylinderMap hR f p ∈ Set.range (fun q :
        Set.Icc (Real.log R + 1) (Real.log (Real.exp (p.1 : ℝ))) ×
          AddCircle (2 * Real.pi) ↦
      exteriorGraphCylinderMap hR f
        ((⟨(q.1 : ℝ), by
            exact lt_of_lt_of_le (lt_add_one (Real.log R)) q.1.2.1⟩ :
          Set.Ioi (Real.log R)), q.2)) := by
  refine ⟨(⟨(p.1 : ℝ), hp, by simp⟩, p.2), ?_⟩
  apply congrArg (exteriorGraphCylinderMap hR f)
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · rfl

/-- The supplied continuous exterior graph is homeomorphic to its actual relative ambient range
when parametrized by the flat annular cylinder.  This is the topological carrier closure of the
coordinate seam; it does not identify the range with a geometric end of the paper surface. -/
noncomputable def exteriorGraphCylinderHomeomorph {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    exteriorCylinderDomain R ≃ₜ Set.range (exteriorGraphMapToAmbient f) :=
  (exteriorBaseCylinderHomeomorph hR).trans (exteriorGraphCarrierHomeomorph hf)

/-- The cylinder homeomorphism evaluates to the previously defined ambient graph-cylinder map. -/
theorem exteriorGraphCylinderHomeomorph_apply {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) (p : exteriorCylinderDomain R) :
    exteriorGraphCylinderHomeomorph hR hf p =
      ⟨exteriorGraphCylinderMap hR f p,
        ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ := by
  apply Subtype.ext
  change exteriorGraphMapToAmbient f (exteriorBaseCylinderHomeomorph hR p) = _
  rw [exteriorBaseCylinderHomeomorph_apply]
  rfl

/- The actual exterior graph carrier therefore has a punctured-disk topological carrier after
   composition with the explicit flat puncture coordinate.  This is the strongest topological
   consequence available from a supplied continuous graph: it does not prove Huber uniformization,
   conformality of the graph metric, an induced area formula, or any finite-total-curvature input. -/
noncomputable def exteriorGraphCarrierPuncturedDiskHomeomorph {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Set.range (exteriorGraphMapToAmbient f) ≃ₜ
      {z : ℂ // z ≠ 0 ∧ ‖z‖ < Real.exp (-Real.log R)} :=
  (exteriorGraphCylinderHomeomorph hR hf).symm.trans
    (cylinderPunctureCoordTailHomeomorph (Real.log R))

/- The composed carrier evaluates through the graph-cylinder parameter and the flat puncture map.
   Keeping the intermediate typed cylinder explicit prevents this topological result from being
   mistaken for a conformal chart of a geometric end. -/
theorem exteriorGraphCarrierPuncturedDiskHomeomorph_apply {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f)
    (z : Set.range (exteriorGraphMapToAmbient f)) :
    exteriorGraphCarrierPuncturedDiskHomeomorph hR hf z =
      cylinderPunctureCoordTailHomeomorph (Real.log R)
        ((exteriorGraphCylinderHomeomorph hR hf).symm z) := rfl

/- On a graph-cylinder point, the composed puncture carrier has the exact inverse-radius norm
   dictated by the supplied base pole coordinate.  This is a typed radial dictionary only. -/
theorem exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_norm
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) :
    ‖(exteriorGraphCarrierPuncturedDiskHomeomorph hR hf
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ : ℂ)‖ =
      (‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖)⁻¹ := by
  rw [exteriorGraphCarrierPuncturedDiskHomeomorph_apply]
  have hz : (exteriorGraphCylinderHomeomorph hR hf).symm
      ⟨exteriorGraphCylinderMap hR f p,
        ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ = p := by
    apply (exteriorGraphCylinderHomeomorph hR hf).injective
    rw [(exteriorGraphCylinderHomeomorph hR hf).apply_symm_apply]
    exact (exteriorGraphCylinderHomeomorph_apply hR hf p).symm
  rw [hz]
  change ‖cylinderPunctureCoordCircle p.1.1 p.2‖ =
    ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖⁻¹
  rw [norm_cylinderPunctureCoordCircle]
  rw [norm_exteriorBaseCylinderMap hR]
  exact Real.exp_neg (p.1 : ℝ)

/- The same composition has the exact flat puncture-coordinate value on every graph-cylinder
   parameter.  This is the typed coordinate alignment needed before any later analytic consumer;
   it still says nothing about conformality or the intrinsic geometry of the graph range. -/
theorem exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_apply
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) :
    exteriorGraphCarrierPuncturedDiskHomeomorph hR hf
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ =
      ⟨cylinderPunctureCoordCircle p.1.1 p.2,
        by
          constructor
          · exact cylinderPunctureCoordCircle_ne_zero p.1.1 p.2
          · rw [norm_cylinderPunctureCoordCircle]
            exact Real.exp_lt_exp.mpr (neg_lt_neg_iff.mpr p.1.2)⟩ := by
  rw [exteriorGraphCarrierPuncturedDiskHomeomorph_apply]
  have hz : (exteriorGraphCylinderHomeomorph hR hf).symm
      ⟨exteriorGraphCylinderMap hR f p,
        ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ = p := by
    apply (exteriorGraphCylinderHomeomorph hR hf).injective
    rw [(exteriorGraphCylinderHomeomorph hR hf).apply_symm_apply]
    exact (exteriorGraphCylinderHomeomorph_apply hR hf p).symm
  rw [hz]
  rfl

/- The actual graph range inherits the puncture convergence along its graph-cylinder longitudinal
   end filter.  This is a cofinal topological-carrier statement, not a compactification or a
   conformal-end theorem. -/
theorem tendsto_exteriorGraphCarrierPuncturedDiskHomeomorph_nhds_zero
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Tendsto
        (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
          (exteriorGraphCarrierPuncturedDiskHomeomorph hR hf z : ℂ))
        (comap
          (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
            ((exteriorGraphCylinderHomeomorph hR hf).symm z).1.1) atTop)
        (𝓝 0) := by
  let hX : Set.range (exteriorGraphMapToAmbient f) ≃ₜ exteriorCylinderDomain R :=
    (exteriorGraphCylinderHomeomorph hR hf).symm
  have hgeneric :=
    HuberOssermanBridge.tendsto_topologicalAnnularChart_puncture_coordinate_nhds_zero
      (t₀ := Real.log R) hX
  simpa only [hX, puncturedDiskTailHomeomorph_of_topologicalAnnularChart,
    exteriorGraphCarrierPuncturedDiskHomeomorph, Function.comp_def] using hgeneric

/- The same actual graph range has the dual exterior-pole carrier obtained by composing with the
   explicit flat pole homeomorphism.  This is the carrier-level target for a later one-pole
   normal-form consumer; it does not construct the meromorphic data or prove Osserman. -/
noncomputable def exteriorGraphCarrierPoleExteriorHomeomorph {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Set.range (exteriorGraphMapToAmbient f) ≃ₜ
      {z : ℂ // Real.exp (Real.log R) < ‖z‖} :=
  (exteriorGraphCylinderHomeomorph hR hf).symm.trans
    (cylinderPoleCoordTailHomeomorph (Real.log R))

/- The carrier's value on an arbitrary graph-range point is the explicit pole-tail map applied to
   its recovered cylinder coordinate.  This exposes the composition while retaining the actual
   graph-range domain and makes no intrinsic geometric identification. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_apply {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f)
    (z : Set.range (exteriorGraphMapToAmbient f)) :
    exteriorGraphCarrierPoleExteriorHomeomorph hR hf z =
      cylinderPoleCoordTailHomeomorph (Real.log R)
        ((exteriorGraphCylinderHomeomorph hR hf).symm z) := rfl

/- The pole carrier evaluates to the explicit flat pole coordinate on every graph-cylinder
   parameter. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_apply
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) :
    exteriorGraphCarrierPoleExteriorHomeomorph hR hf
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ =
      ⟨cylinderPoleCoordCircle p.1.1 p.2,
        by
          rw [norm_cylinderPoleCoordCircle]
          exact Real.exp_lt_exp.mpr p.1.2⟩ := by
  apply Subtype.ext
  change (cylinderPoleCoordTailHomeomorph (Real.log R)
      ((exteriorGraphCylinderHomeomorph hR hf).symm
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩) : ℂ) = _
  have hz : (exteriorGraphCylinderHomeomorph hR hf).symm
      ⟨exteriorGraphCylinderMap hR f p,
        ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ = p := by
    apply (exteriorGraphCylinderHomeomorph hR hf).injective
    rw [(exteriorGraphCylinderHomeomorph hR hf).apply_symm_apply]
    exact (exteriorGraphCylinderHomeomorph_apply hR hf p).symm
  rw [hz, cylinderPoleCoordTailHomeomorph_apply]

/- On a graph-cylinder point, the pole carrier has the exact radius dictated by the supplied
   longitudinal coordinate.  This is the pole-side radial dictionary for later weight comparisons;
   it remains independent of any intrinsic metric on the graph range. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_norm
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) :
    ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ : ℂ)‖ = Real.exp (p.1 : ℝ) := by
  rw [exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_apply]
  exact norm_cylinderPoleCoordCircle p.1.1 p.2

/- The pole radius can also be read directly from an arbitrary point of the actual graph range,
   by recovering its unique cylinder coordinate and projecting back to the exterior base.  This
   is the exact flat-to-graph-carrier radial seam; it is not an intrinsic radius or a geometric
   conformal-end statement. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_norm_eq_baseProjection_norm
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (z : Set.range (exteriorGraphMapToAmbient f)) :
    ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ =
      ‖(exteriorGraphBaseProjection z.1 : WithLp 2 (ℝ × ℝ))‖ := by
  let p : exteriorCylinderDomain R := (exteriorGraphCylinderHomeomorph hR hf).symm z
  have hz : exteriorGraphCylinderHomeomorph hR hf p = z := by
    exact (exteriorGraphCylinderHomeomorph hR hf).apply_symm_apply z
  have hnorm : ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ =
      Real.exp (p.1 : ℝ) := by
    calc
      ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ =
          ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf
            (exteriorGraphCylinderHomeomorph hR hf p) : ℂ)‖ := by rw [hz]
      _ = ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf
          ⟨exteriorGraphCylinderMap hR f p,
            ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ : ℂ)‖ := by
            rw [exteriorGraphCylinderHomeomorph_apply]
      _ = Real.exp (p.1 : ℝ) :=
        exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_norm hR hf p
  have hbase : exteriorGraphBaseProjection z.1 = exteriorBaseCylinderMap hR p := by
    calc
      exteriorGraphBaseProjection z.1 =
          exteriorGraphBaseProjection (exteriorGraphCylinderHomeomorph hR hf p).1 := by
            rw [hz]
      _ = exteriorBaseCylinderMap hR p := by
        rw [exteriorGraphCylinderHomeomorph_apply]
        exact exteriorGraphBaseProjection_exteriorGraphMapToAmbient f _
  calc
    ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ = Real.exp (p.1 : ℝ) := hnorm
    _ = ‖(exteriorBaseCylinderMap hR p : WithLp 2 (ℝ × ℝ))‖ :=
      (norm_exteriorBaseCylinderMap hR p).symm
    _ = ‖(exteriorGraphBaseProjection z.1 : WithLp 2 (ℝ × ℝ))‖ := by rw [hbase]

/- Taking logarithms gives the exact longitudinal-coordinate dictionary for the pole carrier. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_log_norm
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (p : exteriorCylinderDomain R) :
    Real.log ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf
        ⟨exteriorGraphCylinderMap hR f p,
          ⟨exteriorBaseCylinderMap hR p, rfl⟩⟩ : ℂ)‖ = (p.1 : ℝ) := by
  rw [exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_norm]
  exact Real.log_exp _

/- The logarithmic dictionary also holds at an arbitrary point of the actual graph range, with
   the unique cylinder coordinate recovered by the carrier homeomorphism. -/
theorem exteriorGraphCarrierPoleExteriorHomeomorph_log_norm_eq_cylinder_longitudinal
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (z : Set.range (exteriorGraphMapToAmbient f)) :
    Real.log ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ =
      (((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ) := by
  rw [exteriorGraphCarrierPoleExteriorHomeomorph_apply]
  change Real.log ‖(cylinderPoleCoordTailHomeomorph (Real.log R)
    ((exteriorGraphCylinderHomeomorph hR hf).symm z) : ℂ)‖ = _
  rw [cylinderPoleCoordTailHomeomorph_apply, norm_cylinderPoleCoordCircle]
  exact Real.log_exp _

/- The actual exterior-base radius escapes to infinity along the recovered longitudinal end
   filter.  This is the carrier-level radial escape needed for flat exhaustion bookkeeping. -/
theorem tendsto_exteriorGraphBaseProjection_norm_atTop
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Tendsto
        (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
          ‖(exteriorGraphBaseProjection z.1 : WithLp 2 (ℝ × ℝ))‖)
        (comap
          (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
            (((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ)) atTop)
        atTop := by
  have hexp := Real.tendsto_exp_atTop.comp (tendsto_comap :
    Tendsto
      (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
        (((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ))
      (comap
        (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
          (((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ)) atTop)
      atTop)
  apply hexp.congr'
  filter_upwards [] with z
  have hpole :
      ‖(exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ)‖ =
        Real.exp ((((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ)) := by
    rw [exteriorGraphCarrierPoleExteriorHomeomorph_apply]
    rw [cylinderPoleCoordTailHomeomorph_apply, norm_cylinderPoleCoordCircle]
  rw [← exteriorGraphCarrierPoleExteriorHomeomorph_norm_eq_baseProjection_norm hR hf z]
  exact hpole.symm

/- The full ambient graph point also escapes every norm-bounded set, since its base projection is
   norm-nonincreasing.  This is a one-sided ambient carrier estimate, not a geometric-end result.
 -/
theorem tendsto_exteriorGraphMapToAmbient_norm_atTop
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Tendsto
        (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
          ‖(z.1 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))‖)
        (comap
          (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
            (((exteriorGraphCylinderHomeomorph hR hf).symm z).1 : ℝ)) atTop)
        atTop := by
  refine tendsto_atTop_mono
    (f := fun z : Set.range (exteriorGraphMapToAmbient f) ↦
      ‖(exteriorGraphBaseProjection z.1 : WithLp 2 (ℝ × ℝ))‖)
    (g := fun z : Set.range (exteriorGraphMapToAmbient f) ↦
      ‖(z.1 : WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ))‖) ?_
    (tendsto_exteriorGraphBaseProjection_norm_atTop hR hf)
  intro z
  simpa [exteriorGraphBaseProjection] using norm_graphBaseProjection_le z.1.1

/- The dual carrier also leaves every compact subset of the complex plane along the actual
   graph-range end filter.  This is still a cofinal flat-carrier statement; it does not identify
   the graph range with a geometric conformal end or prove the paper's pole normal form. -/
theorem tendsto_exteriorGraphCarrierPoleExteriorHomeomorph_cocompact
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Tendsto
        (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
          (exteriorGraphCarrierPoleExteriorHomeomorph hR hf z : ℂ))
        (comap
          (fun z : Set.range (exteriorGraphMapToAmbient f) ↦
            ((exteriorGraphCylinderHomeomorph hR hf).symm z).1.1) atTop)
        (cocompact ℂ) := by
  let hX : Set.range (exteriorGraphMapToAmbient f) ≃ₜ exteriorCylinderDomain R :=
    (exteriorGraphCylinderHomeomorph hR hf).symm
  have hgeneric :=
    HuberOssermanBridge.tendsto_topologicalAnnularChart_pole_coordinate_cocompact
      (t₀ := Real.log R) hX
  simpa only [hX, poleExteriorTailHomeomorph_of_topologicalAnnularChart,
    exteriorGraphCarrierPoleExteriorHomeomorph, Function.comp_def] using hgeneric

/-- The full cylinder-to-relative-ambient graph map is a closed embedding.  Its continuous left
inverse is the base projection followed by the inverse flat-tail homeomorphism; this is still a
topological carrier fact and does not identify the carrier with a geometric surface end. -/
theorem isClosedEmbedding_exteriorGraphCylinderMap {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    Topology.IsClosedEmbedding (exteriorGraphCylinderMap hR f) := by
  have hmap : exteriorGraphCylinderMap hR f =
      exteriorGraphMapToAmbient f ∘ exteriorBaseCylinderHomeomorph hR := by
    funext p
    simp only [exteriorGraphCylinderMap, Function.comp_apply,
      exteriorBaseCylinderHomeomorph_apply]
  let inv : exteriorAmbientBase R → exteriorCylinderDomain R :=
    (exteriorBaseCylinderHomeomorph hR).symm ∘ exteriorGraphBaseProjection
  have hinv : Function.LeftInverse inv
      (exteriorGraphMapToAmbient f ∘ exteriorBaseCylinderHomeomorph hR) := by
    intro p
    change (exteriorBaseCylinderHomeomorph hR).symm
        (exteriorGraphBaseProjection (exteriorGraphMapToAmbient f
          (exteriorBaseCylinderHomeomorph hR p))) = p
    rw [exteriorGraphBaseProjection_exteriorGraphMapToAmbient]
    exact (exteriorBaseCylinderHomeomorph hR).left_inv _
  rw [hmap]
  apply hinv.isClosedEmbedding
  · exact (exteriorBaseCylinderHomeomorph hR).symm.continuous.comp
      continuous_exteriorGraphBaseProjection
  · rw [← hmap]
    exact continuous_exteriorGraphCylinderMap hR hf

/-- The cylinder carrier is proper into the relative ambient region.  This is inherited from the
closed graph embedding and the explicit flat-tail homeomorphism; it is still only a topological
properness result, not properness of a geometric paper end or an exhaustion decay theorem. -/
theorem isProperMap_exteriorGraphCylinderMap {R : ℝ} (hR : 0 < R)
    {f : exteriorBase R → ℝ} (hf : Continuous f) :
    IsProperMap (exteriorGraphCylinderMap hR f) := by
  have hmap : exteriorGraphCylinderMap hR f =
      exteriorGraphMapToAmbient f ∘ exteriorBaseCylinderHomeomorph hR := by
    funext p
    simp only [exteriorGraphCylinderMap, Function.comp_apply,
      exteriorBaseCylinderHomeomorph_apply]
  rw [hmap]
  exact (isProperMap_exteriorGraphMapToAmbient hf).comp
    (exteriorBaseCylinderHomeomorph hR).isProperMap

/-- A measure finite on compact subsets of the explicit annular cylinder remains locally finite
after transport by the proper graph-cylinder carrier.  This is a typed topological measure
consumer only; it does not identify the measure with graph area or construct a paper end. -/
theorem isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f)
    (μ : Measure (exteriorCylinderDomain R)) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (Measure.map (exteriorGraphCylinderMap hR f) μ) :=
  isFiniteMeasureOnCompacts_map_of_isProperMap (exteriorGraphCylinderMap hR f) μ
    (continuous_exteriorGraphCylinderMap hR hf).measurable
    (isProperMap_exteriorGraphCylinderMap hR hf)

/-- The canonical product measure on the typed annular cylinder, using the subtype-comap of
Lebesgue measure on the radial factor and normalized Haar measure on the angular quotient. -/
noncomputable def exteriorCylinderProductMeasure (R : ℝ) :
    Measure (exteriorCylinderDomain R) :=
  (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume).prod
    AddCircle.haarAddCircle

/-- The canonical annular-cylinder product measure is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_exteriorCylinderProductMeasure (R : ℝ) :
    IsFiniteMeasureOnCompacts (exteriorCylinderProductMeasure R) := by
  letI : IsFiniteMeasureOnCompacts
      (Measure.comap (fun t : Set.Ioi (Real.log R) ↦ (t : ℝ)) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  unfold exteriorCylinderProductMeasure
  infer_instance

/-- The explicit flat conformal-volume candidate on the typed annular cylinder, with density
`lambda(t,theta) = exp(2t)` relative to the canonical product measure. -/
noncomputable def exteriorCylinderModelConformalMeasure (R : ℝ) :
    Measure (exteriorCylinderDomain R) :=
  (exteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (Real.exp (2 * (p.1 : ℝ))) : ENNReal))

/-- The typed model measure uses exactly the named quotient-cylinder conformal factor, not an
anonymous replacement: the equality is definitional after unfolding the factor. -/
theorem exteriorCylinderModelConformalMeasure_eq_namedFactor (R : ℝ) :
    exteriorCylinderModelConformalMeasure R =
      (exteriorCylinderProductMeasure R).withDensity (fun p ↦
        (Real.toNNReal
          (HuberOssermanConformal.modelConformalCoordinateFactorCircle
            ((p.1 : ℝ), p.2)) : ENNReal)) := by
  rfl

/- The same typed measure can be presented using the squared radius of its explicit pole carrier. -/
theorem exteriorCylinderModelConformalMeasure_eq_poleRadiusSqMeasure (R : ℝ) :
    exteriorCylinderModelConformalMeasure R =
      (exteriorCylinderProductMeasure R).withDensity (fun p ↦
        (Real.toNNReal
          (‖HuberOssermanBridge.cylinderPoleCoordCircle (p.1 : ℝ) p.2‖ ^ 2) : ENNReal)) := by
  rw [exteriorCylinderModelConformalMeasure_eq_namedFactor]
  congr 1
  funext p
  rw [HuberOssermanConformal.modelConformalCoordinateFactorCircle_eq_norm_sq_cylinderPoleCoordCircle]

/-- The named flat factor also packages as a continuous Riemannian metric on the trivial model
bundle over the typed annular cylinder.  The base is still the explicit flat carrier; this does
not equip a geometric end with an intrinsic metric. -/
noncomputable def exteriorCylinderModelConformalMetric (R : ℝ) :
    Bundle.ContinuousRiemannianMetric HuberOssermanConformal.ConformalCylinderModel
      (fun _ : exteriorCylinderDomain R ↦ HuberOssermanConformal.ConformalCylinderModel) :=
  HuberOssermanConformal.conformalContinuousRiemannianMetric
    (fun p : exteriorCylinderDomain R ↦
      HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2))
    (fun p ↦ HuberOssermanConformal.modelConformalCoordinateFactorCircle_pos
      ((p.1 : ℝ), p.2))
    (HuberOssermanConformal.continuous_modelConformalCoordinateFactorCircle.comp (by fun_prop))

/-- Pointwise, the bundled model metric is the named conformal bilinear form. -/
theorem exteriorCylinderModelConformalMetric_inner_eq_conformalBilinForm
    (R : ℝ) (p : exteriorCylinderDomain R)
    (v w : HuberOssermanConformal.ConformalCylinderModel) :
    (exteriorCylinderModelConformalMetric R).inner p v w =
      HuberOssermanConformal.conformalBilinForm
        (HuberOssermanConformal.modelConformalCoordinateFactorCircle
          ((p.1 : ℝ), p.2)) v w := by
  exact HuberOssermanConformal.conformalContinuousRiemannianMetric_inner_eq_conformalBilinForm
    (fun p : exteriorCylinderDomain R ↦
      HuberOssermanConformal.modelConformalCoordinateFactorCircle ((p.1 : ℝ), p.2))
    (fun p ↦ HuberOssermanConformal.modelConformalCoordinateFactorCircle_pos
      ((p.1 : ℝ), p.2))
    (HuberOssermanConformal.continuous_modelConformalCoordinateFactorCircle.comp (by fun_prop))
    p v w

/-- The determinant density of the explicit model metric is exactly its named `exp (2t)` factor.
This is the two-dimensional algebraic density identity on the flat carrier, not an induced-area
or intrinsic-volume theorem. -/
theorem exteriorCylinderModelConformalMetric_sqrtDet_eq_namedFactor
    (R : ℝ) (p : exteriorCylinderDomain R) :
    Real.sqrt ((LinearMap.BilinForm.toMatrix
      polarCoordinateOrthonormalBasis.toBasis
      (HuberOssermanConformal.conformalBilinForm
        (HuberOssermanConformal.modelConformalCoordinateFactorCircle
          ((p.1 : ℝ), p.2)))).det) =
    HuberOssermanConformal.modelConformalCoordinateFactorCircle
        ((p.1 : ℝ), p.2) := by
  have h := HuberOssermanConformal.sqrt_det_toMatrix_conformalBilinForm
    (fun x : ℝ × AddCircle (2 * Real.pi) ↦
      HuberOssermanConformal.modelConformalCoordinateFactorCircle x)
    (fun x ↦ HuberOssermanConformal.modelConformalCoordinateFactorCircle_pos x)
    HuberOssermanConformal.continuous_modelConformalCoordinateFactorCircle
    ((p.1 : ℝ), p.2) polarCoordinateOrthonormalBasis.toBasis
  rw [HuberOssermanConformal.euclideanCylinderBilinForm_toMatrix_det,
    Real.sqrt_one, mul_one] at h
  exact h

/-- The square-root determinant density of the explicit model metric defines a second presentation
of the same typed measure.  Its use of the fixed model basis is intentional: this is a flat
model identity, not a coordinate-invariant surface-volume construction. -/
noncomputable def exteriorCylinderModelMetricSqrtDetMeasure (R : ℝ) :
    Measure (exteriorCylinderDomain R) :=
  (exteriorCylinderProductMeasure R).withDensity (fun p ↦
    (Real.toNNReal (Real.sqrt ((LinearMap.BilinForm.toMatrix
      polarCoordinateOrthonormalBasis.toBasis
      (HuberOssermanConformal.conformalBilinForm
        (HuberOssermanConformal.modelConformalCoordinateFactorCircle
          ((p.1 : ℝ), p.2)))).det)) : ENNReal))

/-- The explicit `exp (2t)` model measure is exactly the determinant-density presentation of the
model conformal metric. -/
theorem exteriorCylinderModelConformalMeasure_eq_metricSqrtDetMeasure (R : ℝ) :
    exteriorCylinderModelConformalMeasure R =
      exteriorCylinderModelMetricSqrtDetMeasure R := by
  rw [exteriorCylinderModelConformalMeasure, exteriorCylinderModelMetricSqrtDetMeasure]
  congr 1
  funext p
  rw [exteriorCylinderModelConformalMetric_sqrtDet_eq_namedFactor]
  rfl

/-- The explicit model conformal-volume candidate is finite on compact cylinder sets. -/
theorem isFiniteMeasureOnCompacts_exteriorCylinderModelConformalMeasure (R : ℝ) :
    IsFiniteMeasureOnCompacts (exteriorCylinderModelConformalMeasure R) := by
  letI := isFiniteMeasureOnCompacts_exteriorCylinderProductMeasure R
  constructor
  intro K hK
  have hμK : exteriorCylinderProductMeasure R K ≠ ⊤ := hK.measure_ne_top
  have hdensity : Continuous (fun p : exteriorCylinderDomain R ↦
      Real.toNNReal (Real.exp (2 * (p.1 : ℝ)))) := by
    exact continuous_real_toNNReal.comp
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  rw [exteriorCylinderModelConformalMeasure, withDensity_apply _ hK.measurableSet]
  exact MeasureTheory.setLIntegral_lt_top_of_bddAbove hμK
    (hK.bddAbove_image hdensity.continuousOn)

/-- Consequently, the proper graph-cylinder carrier transports its canonical source product
measure to a locally finite ambient measure.  This remains a carrier-volume statement, not graph
area. -/
theorem isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_productMeasure
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    IsFiniteMeasureOnCompacts
      (Measure.map (exteriorGraphCylinderMap hR f)
        (exteriorCylinderProductMeasure R)) := by
  letI := isFiniteMeasureOnCompacts_exteriorCylinderProductMeasure R
  exact isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap hR hf
    (exteriorCylinderProductMeasure R)

/-- The proper graph-cylinder carrier transports the explicit flat conformal-volume candidate to
a locally finite ambient measure.  This is still a coordinate model and not induced graph area. -/
theorem isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_modelConformalMeasure
    {R : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    IsFiniteMeasureOnCompacts
      (Measure.map (exteriorGraphCylinderMap hR f)
        (exteriorCylinderModelConformalMeasure R)) := by
  letI := isFiniteMeasureOnCompacts_exteriorCylinderModelConformalMeasure R
  exact isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap hR hf
    (exteriorCylinderModelConformalMeasure R)

/- The preceding local-finiteness result now has a concrete compact-shell consumer.  This is the
   exact finite mass statement available for the explicit flat model measure on a bounded carrier
   shell; it is not a finite-total-curvature or induced-area conclusion. -/
theorem measure_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell_lt_top
    {R S : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    (Measure.map (exteriorGraphCylinderMap hR f)
      (exteriorCylinderModelConformalMeasure R))
        (Set.range (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
          AddCircle (2 * Real.pi) ↦
        exteriorGraphCylinderMap hR f
          ((⟨(p.1 : ℝ), by
              exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
            Set.Ioi (Real.log R)), p.2))) < ⊤ := by
  letI := isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_modelConformalMeasure hR hf
  exact IsFiniteMeasureOnCompacts.lt_top_of_isCompact
    (isCompact_exteriorGraphCylinderMap_compactShell hR hf)

/- Restricting the transported model measure to one shell is exactly the transport of the source
   restriction.  This is the pushforward bookkeeping needed before any noncompact limit argument;
   it remains a statement about the explicit carrier measure, not about induced graph area. -/
theorem restrict_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell
    {R S : ℝ} (hR : 0 < R) {f : exteriorBase R → ℝ} (hf : Continuous f) :
    let shell : Set.Icc (Real.log R + 1) (Real.log S) × AddCircle (2 * Real.pi) →
        exteriorCylinderDomain R := fun p ↦
      ((⟨(p.1 : ℝ), by
          exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
        Set.Ioi (Real.log R)), p.2)
    let K : Set (exteriorCylinderDomain R) := Set.range shell
    (Measure.map (exteriorGraphCylinderMap hR f)
      (exteriorCylinderModelConformalMeasure R)).restrict
        (exteriorGraphCylinderMap hR f '' K) =
      Measure.map (exteriorGraphCylinderMap hR f)
        ((exteriorCylinderModelConformalMeasure R).restrict K) := by
  dsimp
  let shell : Set.Icc (Real.log R + 1) (Real.log S) × AddCircle (2 * Real.pi) →
      exteriorCylinderDomain R := fun p ↦
    ((⟨(p.1 : ℝ), by
        exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
      Set.Ioi (Real.log R)), p.2)
  let K : Set (exteriorCylinderDomain R) := Set.range shell
  have hshell : Continuous shell := by
    have ht : Continuous (fun p : Set.Icc (Real.log R + 1) (Real.log S) ×
        AddCircle (2 * Real.pi) ↦
      (⟨(p.1 : ℝ), by
        exact lt_of_lt_of_le (lt_add_one (Real.log R)) p.1.2.1⟩ :
        Set.Ioi (Real.log R))) := by
      apply (continuous_subtype_val.comp continuous_fst).subtype_mk
    exact ht.prodMk continuous_snd
  have hK : IsCompact K := by
    simpa [K, Set.image_univ] using isCompact_univ.image hshell
  have hF : Continuous (exteriorGraphCylinderMap hR f) :=
    continuous_exteriorGraphCylinderMap hR hf
  have hFK : IsCompact (exteriorGraphCylinderMap hR f '' K) := hK.image hF
  rw [Measure.restrict_map hF.measurable hFK.measurableSet]
  rw [preimage_image_eq K (exteriorGraphCylinderMap_injective hR f)]

/- The carrier theorem is deliberately not a conformal-end theorem.  In particular, it does not
   assert that the graph cylinder has the pole coordinate's pullback metric. -/

section AxiomCheck

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.norm_complexPoleToWithLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.norm_complexPoleToWithLp

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.norm_exteriorBaseCylinderMap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.norm_exteriorBaseCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.modelConformalCoordinateFactorCircle_eq_norm_sq_exteriorBaseCylinderMap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.modelConformalCoordinateFactorCircle_eq_norm_sq_exteriorBaseCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.continuous_exteriorBaseCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.continuous_exteriorBaseCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap_injective

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderMap_surjective

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderEquiv

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.complexPoleToExteriorBaseHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.complexPoleToExteriorBaseHomeomorph

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderHomeomorph

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorBaseCylinderHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderHomeomorph

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_norm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_norm

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPuncturedDiskHomeomorph_graphCylinder_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphCarrierPuncturedDiskHomeomorph_nhds_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphCarrierPuncturedDiskHomeomorph_nhds_zero

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_apply

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphCarrierPoleExteriorHomeomorph_cocompact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphCarrierPoleExteriorHomeomorph_cocompact

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_norm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_norm

/- The arbitrary-point radial dictionary is an ordinary theorem with the same foundational
   dependencies as the parameterized carrier identity. -/
/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_norm_eq_baseProjection_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_norm_eq_baseProjection_norm

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_log_norm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_graphCylinder_log_norm

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_log_norm_eq_cylinder_longitudinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCarrierPoleExteriorHomeomorph_log_norm_eq_cylinder_longitudinal

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphBaseProjection_norm_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphBaseProjection_norm_atTop

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphMapToAmbient_norm_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.tendsto_exteriorGraphMapToAmbient_norm_atTop

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isClosedEmbedding_exteriorGraphCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isClosedEmbedding_exteriorGraphCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isProperMap_exteriorGraphCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isProperMap_exteriorGraphCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_exteriorCylinderProductMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_exteriorCylinderProductMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_exteriorCylinderModelConformalMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_exteriorCylinderModelConformalMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_namedFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_namedFactor

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_poleRadiusSqMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_poleRadiusSqMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric_inner_eq_conformalBilinForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric_inner_eq_conformalBilinForm

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric_sqrtDet_eq_namedFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMetric_sqrtDet_eq_namedFactor

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelMetricSqrtDetMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelMetricSqrtDetMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_metricSqrtDetMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorCylinderModelConformalMeasure_eq_metricSqrtDetMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_productMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_productMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_modelConformalMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isFiniteMeasureOnCompacts_map_exteriorGraphCylinderMap_modelConformalMeasure

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.measure_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.measure_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell_lt_top

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.continuous_exteriorGraphCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.continuous_exteriorGraphCylinderMap

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap_injective

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isClosedEmbedding_exteriorGraphCylinderMap_compactShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isClosedEmbedding_exteriorGraphCylinderMap_compactShell

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.isCompact_exteriorGraphCylinderMap_compactShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.isCompact_exteriorGraphCylinderMap_compactShell

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap_mem_compactShell_at_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.exteriorGraphCylinderMap_mem_compactShell_at_exp

/-- info: 'SteklovLean.HuberOssermanGraphCarrier.restrict_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HuberOssermanGraphCarrier.restrict_map_exteriorGraphCylinderMap_modelConformalMeasure_compactShell

end AxiomCheck

end SteklovLean.HuberOssermanGraphCarrier
