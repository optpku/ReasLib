/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback

/-!
# Constant `ZMod`-coefficient étale cohomology

This module defines the small-étale cohomology groups with constant cyclic
coefficients, their canonical scalar action, and contravariant pullback maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Small-étale cohomology `H^i(X, underline(ZMod m))` of the constant sheaf
associated to `ULift (ZMod m)`. -/
abbrev etaleHq_constantZMod (X : Scheme.{u}) (m i : ℕ) : Type u :=
  (Sheaf.functorH X.smallEtaleTopology i).obj
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod m))))

end AlgebraicGeometry.Scheme.Hom
