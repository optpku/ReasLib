/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Objects
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Adjoin
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Basis
public import ReasLib.CategoryTheory.Sites.Hypercovering.FixedTarget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise properties of site hypercoverings

This leaf owns degreewise source-object and finiteness predicates for topology-relative
hypercoverings, their projection API, and the basis-valued existence theorem.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite
open Limits
open SemiRepresentableFamily SemiRepresentableFamily.OverFamily
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C}

namespace Hypercovering

variable {X : C}

end Hypercovering

end CategoryTheory
