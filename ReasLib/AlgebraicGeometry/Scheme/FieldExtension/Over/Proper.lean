/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over

/-!
# Proper morphisms and base change over fields

This module re-exports the theory of proper morphisms of schemes and the
pullback functor from schemes over `Spec k` to schemes over `Spec K` for a
field extension `K/k`. The latter includes the projection to the original
scheme and the induced group-object structure on the base change.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.FieldExtension.Over

end AlgebraicGeometry.FieldExtension.Over
