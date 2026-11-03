/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Etale

/-- The property of an étale scheme over `S` that its structure morphism is
quasi-compact and separated. -/
abbrev qcSeparatedProperty (S : Scheme.{u}) : ObjectProperty S.Etale :=
  fun U ↦ (@AlgebraicGeometry.QuasiCompact ⊓ @AlgebraicGeometry.IsSeparated) U.hom

namespace qcSeparatedProperty

end qcSeparatedProperty

end Scheme.Etale

namespace Scheme.DescentData.Etale

variable {X S : Scheme.{u}}

namespace qcSeparatedProperty

end qcSeparatedProperty

namespace canonicalFunctor

end canonicalFunctor

end Scheme.DescentData.Etale
end AlgebraicGeometry
