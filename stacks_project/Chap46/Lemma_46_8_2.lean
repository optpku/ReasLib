/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Presentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped DirectSum

universe u

variable {R : Type u} [CommRing R]

/- Lemma 46.8.2 (1): an `R`-module is pure projective if and only if it is a direct
summand of a direct sum of finitely presented `R`-modules. -/

/- Lemma 46.8.2 (2): every `R`-module is the last term of a universally exact short
complex whose middle term is pure projective. -/

