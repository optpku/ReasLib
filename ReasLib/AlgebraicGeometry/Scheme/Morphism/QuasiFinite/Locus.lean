/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The finite-type quasi-finite locus

This file defines the open locus where a scheme morphism is both of finite type and
quasi-finite at a point, together with the local properties of the induced morphism.
The resulting open is characterized pointwise by the corresponding quasi-finiteness predicate.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

end Scheme.Hom
end AlgebraicGeometry
