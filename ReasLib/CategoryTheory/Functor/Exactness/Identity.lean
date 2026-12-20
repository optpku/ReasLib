/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Exactness.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity exact functors

This file gives the identity functor its canonical bundled exact-functor
owner and records the basic underlying-functor computations.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.ExactFunctor

variable (C : Type u) [Category.{v} C]

/-- The identity functor, bundled as an exact functor. -/
@[stacks 015F "identity exact functor"]
noncomputable abbrev id : C ⥤ₑ C :=
  ExactFunctor.of (𝟭 C)

/-- The bundled exact identity carries the canonical additive structure of
the identity functor. -/
noncomputable instance id_additive [Preadditive C] : (id C).obj.Additive :=
  inferInstanceAs (𝟭 C).Additive

end CategoryTheory.ExactFunctor
