/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth

/-!
# Gerbes and smooth morphisms

This module brings together gerbes for the fppf topology and smooth morphisms
of algebraic stacks. Smoothness is expressed using smooth presentations by
algebraic spaces, where it is tested on the induced morphism between the
presenting spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Smooth

end AlgebraicGeometry.AlgebraicStack.Smooth
