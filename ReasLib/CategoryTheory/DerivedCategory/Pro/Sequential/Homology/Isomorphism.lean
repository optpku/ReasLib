/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Pro.Sequential.Homology.Value
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Quotient.NatTrans

/-!
# Homology detection of bounded sequential derived pro-isomorphisms

For uniformly bounded sequential derived towers, the canonical pro-morphism is invertible exactly
when its maps on the finitely many relevant homology towers are invertible.
-/

@[expose] public section

open CategoryTheory

universe w u v

namespace CategoryTheory.DerivedCategory.Pro.Sequential.Homology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.DerivedCategory.Pro.Sequential.Homology
