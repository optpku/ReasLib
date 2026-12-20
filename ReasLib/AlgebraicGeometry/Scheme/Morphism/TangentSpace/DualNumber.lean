/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.CommSq
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Dual-number points of schemes

This leaf owns the canonical morphisms in the dual-number square associated to
a scheme morphism at a point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The closed-point morphism from `Spec κ(x)` to the dual-number spectrum
`Spec κ(x)[ε]`, induced contravariantly by the projection `κ(x)[ε] → κ(x)`. -/
noncomputable def dualNumberPointInclusion {X : Scheme.{u}} (x : X) :
    Spec (CommRingCat.of (X.residueField x)) ⟶
      Spec (CommRingCat.of ((X.residueField x)[ε])) :=
  Spec.map
    (CommRingCat.ofHom
      ((TrivSqZeroExt.fstHom (S := X.residueField x) (R := X.residueField x)
        (M := X.residueField x)).toRingHom))

/-- The morphism from `Spec κ(x)[ε]` to `Spec κ(f(x))` induced by the canonical
algebra map `κ(f(x)) → κ(x)[ε]`. -/
noncomputable def dualNumberToBasePoint {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    Spec (CommRingCat.of ((X.residueField x)[ε])) ⟶
      Spec (CommRingCat.of (S.residueField (f x))) :=
  Spec.map
    (CommRingCat.ofHom
      (algebraMap (S.residueField (f x)) ((X.residueField x)[ε])))

end AlgebraicGeometry.Scheme.Hom
