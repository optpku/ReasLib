/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Presentation.Basic

/-!
# Relations and presentations of modules

This module re-exports Mathlib's constructions for modules given by
generators and relations. Each relation is a finite linear combination
of generators, and the presented module is the free module on those
generators modulo the span of the relations. The universal solution
to the relations gives a presentation.
-/

@[expose] public section

universe u v w₀ w₁

namespace Module.Relations.Solution

end Module.Relations.Solution
