module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-!
# Measurable structures on the model spaces for manifolds with boundary and corners

`EuclideanHalfSpace n` and `EuclideanQuadrant n` are the model spaces on which manifolds
with boundary and with corners are charted.  Both are defined as subtypes of
`EuclideanSpace ℝ (Fin n)` and both `deriving TopologicalSpace`, but neither carries a
`MeasurableSpace`.  Consequently no manifold with boundary can be given a measure, or even
be spoken about measure-theoretically, however much of the analytic machinery is in place.

The instances are the subtype ones and nothing more; they are recorded here only because
they are absent upstream.  With them, `MeasureTheory` applies to half-space charts exactly
as it does to charts modelled on a vector space.

## Main declarations

* `EuclideanHalfSpace.instMeasurableSpace`, `EuclideanHalfSpace.instBorelSpace`
* `EuclideanQuadrant.instMeasurableSpace`, `EuclideanQuadrant.instBorelSpace`
-/

namespace EuclideanHalfSpace

variable {n : ℕ} [NeZero n]

/-- The half space is a subtype of a Euclidean space, so it is measurable. -/
instance instMeasurableSpace : MeasurableSpace (EuclideanHalfSpace n) :=
  Subtype.instMeasurableSpace

/-- Its σ-algebra is the Borel one for the subspace topology, so the whole
`BorelSpace` API applies. -/
instance instBorelSpace : BorelSpace (EuclideanHalfSpace n) :=
  Subtype.borelSpace _

end EuclideanHalfSpace

namespace EuclideanQuadrant

variable {n : ℕ}

/-- The quadrant, the model space for manifolds with corners, is likewise measurable. -/
instance instMeasurableSpace : MeasurableSpace (EuclideanQuadrant n) :=
  Subtype.instMeasurableSpace

instance instBorelSpace : BorelSpace (EuclideanQuadrant n) :=
  Subtype.borelSpace _

end EuclideanQuadrant

section Check

/-- Without these instances the statement below does not even typecheck: a subset of a
manifold-with-boundary chart could not be called measurable. -/
example : MeasurableSpace (EuclideanHalfSpace 2) := inferInstance
example : BorelSpace (EuclideanHalfSpace 2) := inferInstance
example : MeasurableSpace (EuclideanQuadrant 2) := inferInstance
example : BorelSpace (EuclideanQuadrant 2) := inferInstance

end Check
