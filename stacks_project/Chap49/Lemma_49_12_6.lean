/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Ramification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Different.Smooth
import StacksCheckRecall

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open Scheme.IdealSheafData
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Lemma 49.12.6 (1): a locally quasi-finite morphism between schemes smooth of the same
relative dimension over a Noetherian base is flat. -/

/- Lemma 49.12.6 (2): the Kähler different is the zero ideal sheaf of the section induced by
`Λ[n] (differentialMap f)`. -/

/- Lemma 49.12.6 (3): the closed subscheme cut out by the Kähler different is locally
principal. -/

/- Lemma 49.12.6 (4): if `f` is étale at every associated point of `Y`, its different is an
effective Cartier divisor. -/

/- Lemma 49.12.6 (5): if `f` is étale at every associated point of `Y`, tensoring the
pulled-back top differentials with the sheaf of the different gives the top differentials of
`Y` over `S`. -/

end AlgebraicGeometry.Scheme.Hom
