/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic

/-!
# Constant sheaves on the étale site of a field

This module brings together the small étale site, residue fields, and the
constant sheaf functor, which sheafifies the constant presheaf. The local
setup is for sections of abelian sheaves on schemes étale over the spectrum
of a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Small

variable {R : CommRingCat} [hR : Fact (IsField R)] (V : (Spec R).Etale)

include hR
variable [HasSheafify (Spec R).smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale.Small
