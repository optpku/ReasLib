/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Precoverage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Ringed

/-! Compatibility checks for Lemma 103.14.2. The explicit sheafification,
sheaf-composition and Kan-extension premises stand for the Stacks bounded-site
size convention. -/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits
open RingedSite.Cocontinuous
open scoped MorphismOfTopoiIn
universe u
namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
