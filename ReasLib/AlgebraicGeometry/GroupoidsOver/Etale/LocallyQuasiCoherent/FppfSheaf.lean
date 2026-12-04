/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Comparison

/-!
# Imports for fppf descent of locally quasi-coherent modules

This module brings together flatness and local finite presentation for scheme
morphisms, the theory of algebraic stacks, and local quasi-coherence for modules
on the étale site of a category fibered in groupoids. It also re-exports comparison
morphisms for restrictions of modules to small étale sites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
