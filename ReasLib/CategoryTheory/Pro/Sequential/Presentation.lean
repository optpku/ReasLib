/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pro.Presentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sequential pro-morphism representatives

A morphism between pro-objects presented by inverse sequences can be represented by a monotone
reindexing and compatible level maps.  This leaf owns that explicit data and its elementary
refinement, identity, and composition operations.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory

universe u v

namespace CategoryTheory.Pro

/-
The verified canonical owners `Pro.limHomEquiv`, `Types.jointly_surjective'`, and
`Types.FilteredColimit.colimit_eq_iff` do not package the simultaneous monotone choice needed for
a sequential representative.  The project-local owner therefore stores exactly that data; its
comparison with the canonical pro-Hom belongs to `Sequential.Realization`.
-/

/-- A monotone level presentation of a morphism between
sequential inverse systems:

```
       ⋯ ⟶ X(m 3) ⟶ X(m 2) ⟶ X(m 1)
              │          │          │
              ▼          ▼          ▼
       ⋯ ⟶  Y(3)   ⟶   Y(2)   ⟶   Y(1)
```

Here `X(m n)` abbreviates `X.obj (op (m n))`, and `Y(n)` abbreviates `Y.obj (op n)`.
The natural transformation packages compatibility of all level maps. -/
@[stacks 0G2W "sequential pro-morphism presentations"]
structure SequentialHom {C : Type u} [Category.{v} C]
    (X Y : ℕᵒᵖ ⥤ C) where
  /-- A monotone choice of source stage for each target stage. -/
  reindex : ℕ →o ℕ
  /-- The compatible family of level maps from the reindexed source system to the target. -/
  hom : reindex.toFunctor.op ⋙ X ⟶ Y

namespace SequentialHom

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type u} [Category.{v} C] {X Y : ℕᵒᵖ ⥤ C}

end SequentialHom

end CategoryTheory.Pro
