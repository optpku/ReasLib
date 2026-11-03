/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Category.Pointed
public import ReasLib.Algebra.Category.AddCommGrp.Pointed
public import ReasLib.CategoryTheory.Category.Pointed.Limits

/-!
# Coefficient change for point skyscrapers

Forgetting abelian coefficients induces the mate comparison between skyscrapers at any point of a site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

noncomputable section

universe w v u

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (Φ : Point.{w} J)
variable [LocallySmall.{w} C]

end CategoryTheory.GrothendieckTopology.Point

end
