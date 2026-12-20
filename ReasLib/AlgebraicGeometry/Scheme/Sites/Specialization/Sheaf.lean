/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Specialization.Presheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Sheafifications and sheaf conditions for specialization presheaves
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Specialization

/-- The canonical étale sheafification of the specialization-pair presheaf. -/
noncomputable def pairSheaf [HasWeakSheafify etaleTopology AddCommGrpCat.{u}] :
    Sheaf etaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf etaleTopology AddCommGrpCat.{u}).obj pairPresheaf

/-- The canonical étale sheafification of the length-`n` specialization-chain presheaf. -/
noncomputable def chainSheaf (n : ℕ)
    [HasWeakSheafify etaleTopology AddCommGrpCat.{u}] :
    Sheaf etaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf etaleTopology AddCommGrpCat.{u}).obj (chainPresheaf n)

end AlgebraicGeometry.Scheme.Specialization
