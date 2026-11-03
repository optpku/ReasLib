/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.IdentityComposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparison for inertia functoriality

This leaf owns the explicit composition comparison of the raw inertia action and its componentwise
computation and naturality API.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD uE vE

namespace CategoryTheory
namespace Inertia

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]

namespace mapCompIso

end mapCompIso

namespace mapCompIso

end mapCompIso

end Inertia
end CategoryTheory
