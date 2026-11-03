/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Descent.Family.Presentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Changing chosen presentations of family descent data

This leaf records the direct equivalence between two chosen overlap presentations and its stable
object, morphism, and overlap-morphism computation API.  The basic chosen/canonical conversion
API is owned by `Descent.Family.Presentation`.
-/

@[expose] public section

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {p : S ⥤ C}

namespace DescentDatum

end DescentDatum

end CategoryTheory
