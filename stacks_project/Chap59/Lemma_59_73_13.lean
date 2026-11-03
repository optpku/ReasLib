/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantPushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 59.73.13 (1): on an integral normal scheme `X` with function field `K`,
the small-étale pushforward of the constant sheaf on a set `E` along the
generic-point inclusion `g : Spec K ⟶ X` is the constant sheaf on `E`. -/

/- Lemma 59.73.13 (2): on an integral normal scheme `X`, the small-étale
pushforward of the constant sheaf on a set `E` along the inclusion of a
nonempty open `U ⟶ X` is the constant sheaf on `E`. -/

