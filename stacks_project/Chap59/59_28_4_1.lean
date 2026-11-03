/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Isomorphisms
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open scoped AlgebraicGeometry

universe u

/- 59.28.4.1 (1): the isomorphism set of invertible modules with tensor-power
trivializations is empty when no compatible isomorphism exists. -/

/- 59.28.4.1 (2): compatible isomorphisms between invertible modules with
tensor-power trivializations form the global roots-of-unity orbit of any one of them. -/

