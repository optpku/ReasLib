/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.CategoryTheory.Limits.Countable.Opposite
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Countable products of abelian sheaves

Abelian sheaves on the real line give the standard counterexample to exactness of countable
products.  The opposite category consequently fails countable `AB4`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace TopCat.Sheaf

/-- The universe-polymorphic sheafification owner specialized to abelian groups on the real
line.  Naming this specialization lets typeclass search recover the coefficient universe. -/
noncomputable instance realLineAddCommGrpHasSheafify :
    HasSheafify (Opens.grothendieckTopology (TopCat.of ℝ)) AddCommGrpCat.{u} :=
  TopCat.addCommGrpHasSheafify (TopCat.of ℝ)

end TopCat.Sheaf
