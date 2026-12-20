/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Isomorphism loci of scheme morphisms

This file defines the largest open subset of the target over which a scheme morphism is an
isomorphism.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The maximal open subset of the target over which a scheme morphism restricts to an
isomorphism. -/
def isomorphismLocus (f : X ⟶ Y) : Y.Opens :=
  sSup {U : Y.Opens | IsIso (f ∣_ U)}

end Scheme.Hom
end AlgebraicGeometry
