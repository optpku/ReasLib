/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.Isomorphism
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.Isomorphism

/-!
# Isomorphism transport for K-flat complexes

The K-flat predicate is owned by `HomologicalComplex.KFlat`; this leaf specializes its standard
isomorphism transport API to cochain complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]

namespace IsKFlat

end IsKFlat

end CochainComplex
