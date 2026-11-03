/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Equalizers
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.FiniteLimits
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Augmentation
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Presheaf.Preserves
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Products
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct

/-!
# Augmented fixed-target families as over-presheaves

An augmentation of a formal coproduct of arrows into `X` packages into a
functor to the slice of presheaves over `h_X`.  This is independent of any
Grothendieck topology and is the reusable owner for fixed-target
semi-representable-family presentations.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite
open CategoryTheory.Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

namespace SemiRepresentableFamily
namespace OverFamily
namespace Augmentation

end Augmentation
end OverFamily
end SemiRepresentableFamily

end CategoryTheory
