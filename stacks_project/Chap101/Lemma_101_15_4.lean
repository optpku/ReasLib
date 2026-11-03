/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicStack.UniversalHomeomorphism
import StacksCheckRecall

/-!
# Composition of universal homeomorphisms of algebraic stacks

The composition of a pair of universal homeomorphisms of algebraic stacks is a
universal homeomorphism.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.15.4: The composition of a pair of universal homeomorphisms of
algebraic stacks is a universal homeomorphism. -/

