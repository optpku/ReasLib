/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.AddCommGrpCat

/-!
# Pointwise direct-sum presheaves

For a family of abelian groups on the points of a topological space, this file constructs the
presheaf whose sections are finitely supported dependent functions. Restriction to a smaller open
discards coordinates outside that open.

## API under `TopCat.Presheaf.PointwiseDirectSum`

- `section'` — the type of sections on an open (finitely-supported dependent functions)
- `restrictMap` — restriction along an inclusion of opens
- `presheaf` — the ambient presheaf
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v

namespace TopCat.Presheaf.PointwiseDirectSum

variable {X : TopCat.{u}} (M : X → Type v) [∀ x, AddCommGroup (M x)]

/-- Sections of the pointwise direct-sum presheaf on an open set. -/
abbrev section' (U : Opens X) : Type max u v :=
  Π₀ x : U, M x.1

/-- Restrict a direct-sum section along an inclusion of opens. -/
noncomputable abbrev restrictMap {U V : Opens X} (i : V ⟶ U) :
    section' M U →+ section' M V :=
  AddMonoidHom.mk'
    (DFinsupp.comapDomain (Opens.inclusion i.le) (Set.inclusion_injective i.le))
    (DFinsupp.comapDomain_add (Opens.inclusion i.le) (Set.inclusion_injective i.le))

end TopCat.Presheaf.PointwiseDirectSum

end

end
