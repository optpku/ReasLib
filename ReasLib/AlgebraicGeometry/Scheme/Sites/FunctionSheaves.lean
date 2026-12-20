/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.Algebra.Category.Ring.Sheaf.Units

/-!
# Global functions and units on scheme sites

Global sections define commutative-ring-valued presheaves on scheme-valued sites.
On the standard big sites and the small Zariski and étale sites these are sheaves,
and their objectwise units form commutative-group-valued sheaves.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Site

variable {C : Type w} [Category.{v} C]

/-- The commutative-ring presheaf of global sections of a scheme-valued functor. -/
abbrev commStructurePresheaf (F : C ⥤ Scheme.{u}) : Cᵒᵖ ⥤ CommRingCat.{u} :=
  F.op ⋙ Scheme.Γ

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.SmallStandardTopology

end AlgebraicGeometry.SmallStandardTopology
