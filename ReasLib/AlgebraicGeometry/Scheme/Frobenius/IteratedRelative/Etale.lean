/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.IteratedRelative.Basic

/-!
# Iterated relative Frobenius and étale morphisms

This module brings together the étale relative Frobenius API and the basic
constructions for iterating relative Frobenius. The latter concerns the maps
from a scheme over a characteristic-`p` base to its successive Frobenius
twists over that base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]
variable {U X : Scheme.{u}} (f : U ⟶ X)
variable [Scheme.IsCharP X p]

end AlgebraicGeometry.Scheme
