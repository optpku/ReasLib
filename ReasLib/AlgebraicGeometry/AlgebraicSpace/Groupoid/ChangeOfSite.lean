/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid.ChangeOfSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfSite

/-!
# Quotient stacks under enlargement of chosen big fppf sites

A scheme-compatible inclusion of chosen big fppf sites preserves algebraic-space
sheaves under inverse image. The internal sheaf-groupoid comparison therefore
specializes to quotient stacks of groupoids in algebraic spaces on these sites.
-/

@[expose] public section

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigFppfSite

open CategoryTheory Limits

end AlgebraicGeometry.ChosenBigFppfSite
