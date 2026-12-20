/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Map-oriented relative separable closures

Mathlib's relative separable closure is indexed by an `Algebra` structure.
This leaf gives the same construction a map-oriented owner when an explicit
field homomorphism is the primary datum.  It also records the functorial
containment needed to compare relative separable closures in one common field.
-/

universe u v w x y

namespace RingHom

variable {F : Type u} {E : Type v} {K : Type w}
variable [Field F] [Field E] [Field K]

/-- The relative separable closure in `K` determined by an explicit field map
`j : F →+* K`.

The map-oriented construction is a `Subfield K`, rather than an
`IntermediateField F K`: the latter stores an ambient `Algebra F K` instance,
whereas this API deliberately takes that structure as explicit map data. -/
@[stacks 04GW "map-oriented relative separable closure"]
noncomputable def separableClosure
    (j : F →+* K) : Subfield K :=
  let A : Algebra F K := RingHom.toAlgebra j
  (@_root_.separableClosure F K _ _ A).toSubfield

/-- The map-oriented form of the assertion that the target of a field map is
a separable closure of its source.  It uses the algebra structure determined
by the map, so callers need not install a temporary global instance. -/
@[stacks 04GW "map-oriented separable closure"]
abbrev IsSepClosure (f : F →+* E) : Prop :=
  let A : Algebra F E := RingHom.toAlgebra f
  @_root_.IsSepClosure F _ E _ A

namespace SeparableClosure

/-- A realization of the relative separable closure of a field map inside an
explicit common field.  The structure stores the two field maps and their
factorization; no local-ring presentation is part of this field-theoretic
owner. -/
@[stacks 04GW "relative separable-closure realization"]
structure Realization (f : F →+* E) where
  /-- The map whose relative separable closure is being realized. -/
  baseMap : F →+* K
  /-- The realization of the target field inside the common field. -/
  lift : E →+* K
  /-- The realization factors the prescribed base-field map through `f`. -/
  comm : lift.comp f = baseMap
  /-- The realization has exactly the relative separable closure of `baseMap`
  as field range. -/
  fieldRange_eq :
    lift.fieldRange = RingHom.separableClosure baseMap

namespace Realization

variable {f : F →+* E}

/-- Constructs a relative separable-closure realization from its two maps and
the equations they satisfy. -/
def ofMaps
    (baseMap : F →+* K) (lift : E →+* K)
    (comm : lift.comp f = baseMap)
    (fieldRange_eq : lift.fieldRange = RingHom.separableClosure baseMap) :
    Realization (K := K) f :=
  { baseMap, lift, comm, fieldRange_eq }

/-- The target field in a relative separable-closure realization is identified
with the corresponding subfield of the common field. -/
@[stacks 04GW "field equivalence from a separable-closure realization"]
noncomputable def liftEquiv
    (model : Realization (K := K) f) :
    E ≃+* RingHom.separableClosure model.baseMap :=
  model.lift.rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr model.fieldRange_eq)

end Realization

namespace Realization

section RangeFactorization

variable {F1 : Type u} {E1 : Type v} {K : Type w}
variable {F2 : Type x} {E2 : Type y}
variable [Field F1] [Field E1] [Field F2] [Field E2] [Field K]
variable {f : F1 →+* E1} {g : F2 →+* E2}

/-- Factor one relative separable-closure realization through another when
the first realization has field range contained in the second. -/
@[stacks 04GW "comparison map from separable-closure realizations"]
noncomputable def mapOfRangeLe
    (source : Realization (K := K) f) (target : Realization (K := K) g)
    (h : source.lift.fieldRange ≤ target.lift.fieldRange) :
    E1 →+* E2 :=
  target.lift.rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((Subfield.inclusion h).comp source.lift.rangeRestrictField)

end RangeFactorization

section CommonField

variable {R : Type u} {S : Type v} {A : Type x} {B : Type y} {K : Type w}
variable [Field R] [Field S] [Field A] [Field B] [Field K]
variable {base : R →+* S} {source : R →+* A} {target : S →+* B}

end CommonField

end Realization

end SeparableClosure

end RingHom
