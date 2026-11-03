/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Functor.MonoEpi
public import ReasLib.Algebra.Module.CharacterModule.Exact
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exactness of the character-module functor
-/

open CategoryTheory

universe u v

namespace CharacterModule

/- Proof strategy: characterize exact functors by short exact complexes. Use
`CharacterModule.exact_dual` for exactness of the underlying maps, together
with Mathlib's injectivity/surjectivity criteria for `CharacterModule.dual`. -/

/- Proof strategy: use the same underlying additive exactness as `exact`;
the opposite-ring scalar action changes only the bundled linear structure. -/

/- Proof strategy: apply the short-exact characterization of `exact R` to
`S.op`, or prove the three underlying module conditions with
`CharacterModule.exact_dual`. -/

end CharacterModule
