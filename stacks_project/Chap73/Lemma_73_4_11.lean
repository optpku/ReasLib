/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesToBig

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : Y ⟶ X)

/- Lemma 73.4.11 (1): the relocalization morphism factors as `i_f = f_big ∘ i_Y`. -/

/- Lemma 73.4.11 (2): spaces-étale base change sends `U / X` to `U ×_X Y / Y`. -/

/- Lemma 73.4.11 (3): spaces-étale base change is continuous. -/

/- Lemma 73.4.11 (4): spaces-étale base change induces the morphism of sites
`f_spaces,étale`. -/

/- Lemma 73.4.11 (5): spaces-étale base change induces the morphism of topoi
whose transport defines `f_small`. -/

/- Lemma 73.4.11 (6): the direct image along `f_small` evaluates a sheaf on the
base-changed object. -/

/- Lemma 73.4.11 (7): the square of spaces-étale and big étale morphisms of
topoi commutes, so `f_small ∘ π_Y = π_X ∘ f_big`. -/

/- Lemma 73.4.11 (8): `f_small = π_X ∘ f_big ∘ i_Y`. -/

/- Lemma 73.4.11 (9): `f_small = π_X ∘ i_f`. -/

/- The canonical inclusion and base-change functors form the underlying site square. -/

/- The associated small étale geometric morphism and its restriction-extension transport. -/

end AlgebraicGeometry.AlgebraicSpace
