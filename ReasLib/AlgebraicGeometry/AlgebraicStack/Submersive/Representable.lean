/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Submersive
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Submersive
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Submersivity and representable morphisms

This module brings together submersive and universally submersive morphisms of
algebraic stacks and algebraic spaces. Submersivity is the quotient-map
condition on underlying point spaces, and universal submersivity requires that
condition after base change. The module also reexports the framework for testing
a property of morphisms of algebraic spaces on the representing morphisms
obtained by base change to schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Groupoids.Hom

end AlgebraicGeometry.Groupoids.Hom
