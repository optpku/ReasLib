/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Presentation

/-!
# Group actions and quotient sheaves

This module reexports the coproduct pre-relation attached to an abstract group acting by
automorphisms of a scheme over a base. It brings the residue-field freeness condition for
the action together with the quotient-sheaf and étale equivalence relation machinery
exported by the presentation module.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

end AlgebraicGeometry.Scheme.PreRelation
