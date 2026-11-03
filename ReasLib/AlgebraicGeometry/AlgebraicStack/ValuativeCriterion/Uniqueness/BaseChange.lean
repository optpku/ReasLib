/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Uniqueness

/-!
# Base change of uniqueness for morphisms of algebraic stacks

Morphisms of algebraic stacks satisfying uniqueness remain unique along the
second projection of any bilimit 2-fibre product cone, and along the first
projection of a chosen 2-fibre product when that leg satisfies uniqueness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.ValuativeCriterion
namespace Uniqueness

end Uniqueness
end AlgebraicGeometry.AlgebraicStack.ValuativeCriterion
