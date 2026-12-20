/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.ClosedFiber
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.ResidueField

/-!
# Local properties of field-extension base-change stalks

This leaf records the reusable local, residue-field, and localization facts for
the pointwise field-extension base-change data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Stalk.Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- The comparison map from the associated point-tensor prime residue field to `κ(y)`. -/
@[stacks 0C4Y]
noncomputable abbrev pointPrime_residueFieldMap
  (y : FieldExtension.baseChange k K f) :
    (FieldExtension.Stalk.pointPrimeIdeal k K f y).ResidueField →+*
      FieldExtension.Stalk.residueField k K f y :=
  (Scheme.Pullback.SpecOfPoint.residueFieldMap y).hom

end FieldExtension.Stalk.Local

end AlgebraicGeometry
