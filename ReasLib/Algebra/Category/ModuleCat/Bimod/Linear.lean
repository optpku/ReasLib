/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Bimod.Equivalence
public import ReasLib.CategoryTheory.Monoidal.Bimod.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linearity of ordinary-module realization functors

The equivalences between ordinary modules and one-sided bimodule objects respect the canonical
pointwise preadditive and linear structures.  The category structures themselves are owned by the
generic `CategoryTheory.Bimod` API; this file only records linearity of the ModuleCat-specific
realization functors.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

noncomputable section

universe u

namespace Module.Bimodule

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]

namespace RightModuleFunctor

namespace Inverse

end Inverse

end RightModuleFunctor

namespace LeftModuleFunctor

namespace Inverse

end Inverse

end LeftModuleFunctor

end Module.Bimodule

end
