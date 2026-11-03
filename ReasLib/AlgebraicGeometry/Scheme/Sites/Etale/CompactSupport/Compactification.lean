/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.OpenImmersion

/-!
# Compactification of compactly supported global étale sections

For an open immersion into a scheme proper over a field, extension by zero
identifies compactly supported global sections with global sections on the
proper target.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {k : Type u} [Field k]
variable {X Xbar : SchemeOverField k} (j : X ⟶ Xbar)
variable [IsOpenImmersion j.left] [IsProper Xbar.hom]
variable [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j.left).op.HasLeftKanExtension F]
variable [HasWeakSheafify Xbar.left.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale

end
