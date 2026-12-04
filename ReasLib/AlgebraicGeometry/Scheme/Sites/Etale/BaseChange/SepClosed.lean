/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Separably closed fields and set-valued étale base change

This module re-exports the theory of separably closed fields and the canonical
base-change comparison for sheaves of sets on small étale sites of schemes
in a cartesian square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {k : Type u} [Field k] [IsSepClosed k]
variable {X Y T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
