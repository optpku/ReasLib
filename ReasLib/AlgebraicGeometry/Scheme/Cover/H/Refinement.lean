/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.H
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Covering and refinement of h families

This module re-exports h covering families and finite presentation of scheme
morphisms. It also exports covering and refinement predicates for families with
a common target. A refinement factors each arrow through an arrow of the other
family over that target, so its generated sieve is contained in the other
family's generated sieve.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u v

namespace AlgebraicGeometry.Scheme.HCovering

end AlgebraicGeometry.Scheme.HCovering
