/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig.Comparison

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

/- Lemma 61.12.16 (1): the relocalization morphism factors as `i_f = f_big ∘ i_T`. -/

/- Lemma 61.12.16 (2): small pro-étale base change sends `U / S` to
`U ×_S T / T`. -/

/- Lemma 61.12.16 (2): small pro-étale base change is continuous. -/

/- Lemma 61.12.16 (2): small pro-étale base change induces the morphism of
topoi `f_small`. -/

/- Lemma 61.12.16 (2): the direct image along `f_small` evaluates a sheaf on
the base-changed object. -/

/- Lemma 61.12.16 (3): the square of site functors commutes canonically. -/

/- Lemma 61.12.16 (3): the square of small and big pro-étale morphisms of
topoi commutes, so `f_small ∘ π_T = π_S ∘ f_big`. -/

/- Lemma 61.12.16 (4): `f_small = π_S ∘ f_big ∘ i_T`. -/

/- Lemma 61.12.16 (4): `f_small = π_S ∘ i_f`. -/

end AlgebraicGeometry.ChosenBigProetaleSite
