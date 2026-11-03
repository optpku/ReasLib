/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CommRingCat TopologicalSpace

universe u

/- Lemma 33.9.3 (1): for a proper scheme over a field, its global-sections algebra is
finite-dimensional over that field. -/

/- Clause (2): the global-sections algebra has one local Artinian factor for each connected
component. -/

/- Clause (3): reducedness makes the connected-component factors finite field extensions. -/

/- Clause (4): geometric reducedness makes the field factors finite separable extensions. -/

/- Clause (5): geometric connectedness makes the affine global-sections morphism geometrically
irreducible. -/

/- Clause (6): geometric irreducibility of the scheme makes the affine global-sections morphism
geometrically irreducible. -/

/- Clause (7): for a geometrically reduced and geometrically connected proper scheme, the
canonical map from the base field to global sections is bijective. -/

/- Clause (8): for a geometrically integral proper scheme, the canonical map from the base field
to global sections is bijective. -/

