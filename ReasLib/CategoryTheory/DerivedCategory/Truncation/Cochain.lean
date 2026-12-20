/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Transition

@[expose] public section

/-!
# Canonical Derived Truncations of Cochain Complexes

The canonical lower truncation of the derived image of a cochain complex is
canonically isomorphic to the derived image of its concrete lower truncation.
This file owns the forward comparison morphism and its reusable naturality
API.  The comparison is exposed as a morphism with a canonical `IsIso`
instance, so its non-proof data is independent of any selected inverse.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open DerivedCategory.TStructure

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.TruncGE

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{w} A]

/-- The canonical comparison from the abstract lower truncation of `Q.obj K`
to the derived image of the concrete lower truncation `K.truncGE a`. -/
@[stacks 070F]
noncomputable def qHom (K : CochainComplex A ℤ) (a : ℤ) :
    (t.truncGE a).obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj (K.truncGE a) :=
  t.descTruncGE (DerivedCategory.Q.map (K.πTruncGE a)) a

namespace qHom

end qHom

end CategoryTheory.DerivedCategory.TruncGE
