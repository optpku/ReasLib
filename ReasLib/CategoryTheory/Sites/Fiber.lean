/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Fiber of a sheaf morphism over a section

Given a morphism `π : E ⟶ B` of sheaves on a site `(C, J)` and a section
`b ∈ B(U)`, the fiber `π⁻¹(b)` is naturally a sheaf on the slice site `C/U`.
This is the sheaf-theoretic analogue of the fiber of a map of sets.

## Main definitions

- `sectionFiberSubfunctor` — the subfunctor of `E` restricting to fibers over `b`
- `sectionFiberPresheaf` — the presheaf of fibers (on the slice)
- `sectionFiberSheaf` — the sheaf of fibers (on the slice)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

section

variable {E B : Sheaf J (Type w)} {U : C}

end

end CategoryTheory
