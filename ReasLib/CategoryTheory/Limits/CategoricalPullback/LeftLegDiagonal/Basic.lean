/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Left-leg diagonal squares

This module owns the ordinary categorical constructions induced by the left leg of a
categorical commutative square. The categories may have independent object and morphism
universes; the fixed-universe `Pith Cat` bilimit statement lives in `LeftLegDiagonal.Bilimit`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoricalPullback
open CategoricalPullback.CatCommSqOver
open scoped CategoricalPullback

namespace CategoryTheory.Limits

universe vU vX vV vY uU uX uV uY

noncomputable section

namespace CategoricalPullback.CatCommSqOver

variable {U : Type uU} [Category.{vU} U]
variable {X : Type uX} [Category.{vX} X]
variable {V : Type uV} [Category.{vV} V]
variable {Y : Type uY} [Category.{vY} Y]
variable {F : X ⥤ Y} {G : V ⥤ Y}

namespace LeftLegDiagonal

/-- The cospan transformation induced by the left vertical leg of `P`:

```
                         P.snd                                  P.snd
       U ───────────────────────────────▶ V ◀────────────────────────────── U
       │                                  │                                │
 P.fst │                                G │                          P.fst │
       ▼                                  ▼                                ▼
       X ───────────────────────────────▶ Y ◀────────────────────────────── X
                          F                                      F
```

Both comparison cells are `P.iso.symm`. -/
def transform (P : CatCommSqOver F G U) :
    CatCospanTransform P.snd P.snd F F :=
  CatCospanTransform.ofIso P.iso.symm P.iso.symm

/-- The left leg of `P` induces the functor from the self-pullback of `P.snd` to the
self-pullback of `F`. -/
def map (P : CatCommSqOver F G U) :
    P.snd ⊡ P.snd ⥤ F ⊡ F :=
  CategoricalPullback.map (transform P)

namespace map

/-- The map induced by the left leg commutes with the first pullback projection. -/
def fstIso (P : CatCommSqOver F G U) :
    LeftLegDiagonal.map P ⋙ π₁ F F ≅ π₁ P.snd P.snd ⋙ P.fst :=
  mapFstIso (transform P)

/-- The map induced by the left leg commutes with the second pullback projection. -/
def sndIso (P : CatCommSqOver F G U) :
    LeftLegDiagonal.map P ⋙ π₂ F F ≅ π₂ P.snd P.snd ⋙ P.fst :=
  mapSndIso (transform P)

end map

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace iso.Implementation

end iso.Implementation

end LeftLegDiagonal

end CategoricalPullback.CatCommSqOver

end

end CategoryTheory.Limits
