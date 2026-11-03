/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Functoriality
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.LocalSurjectivity
public import ReasLib.CategoryTheory.Sites.MorphismProperty.Covering
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Quotient sheaves of pulled-back scheme pre-relations

This module constructs the quotient-sheaf map induced by pulling back a scheme pre-relation
and records its behavior on quotient classes, injectivity, and isomorphism criteria.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

end AlgebraicGeometry.Scheme.PreRelation
