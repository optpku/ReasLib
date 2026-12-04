/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Imports for compact open subgroup schemes

This module re-exports open and closed subgroup schemes, whose inclusions are
group homomorphisms and open or closed immersions, respectively. It also
exports schemes over a field, their base change along field extensions, and
the construction of an algebraic closure.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

end AlgebraicGeometry.GroupScheme
