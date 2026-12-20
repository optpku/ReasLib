/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The coproduct of two projective lines

`ProjectiveLine.Coprod.scheme` is the disjoint union of two copies of the standard
projective line over a field `k`. The two structure morphisms to `Spec k` induce
the structure morphism of the coproduct.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine.Coprod

/-- The coproduct of two standard projective lines over a field. -/
abbrev scheme (k : Type u) [Field k] : Scheme.{u} :=
  coprod (ProjectiveLine.scheme k) (ProjectiveLine.scheme k)

/-- The structure morphism of the coproduct of two projective lines to `Spec k`. -/
abbrev toSpec (k : Type u) [Field k] : scheme k ⟶ Spec (.of k) :=
  coprod.desc (ProjectiveLine.toSpec k) (ProjectiveLine.toSpec k)

end AlgebraicGeometry.ProjectiveLine.Coprod
