/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties

/-!
# Projectivity and properness for varieties

This module re-exports the typeclasses for varieties over a field with
additional geometric properties. In particular, projectivity and properness
are conditions on the structure morphism to the spectrum of the field.
It also re-exports the scheme-morphism interface for projectivity and
properness.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

end AlgebraicGeometry
