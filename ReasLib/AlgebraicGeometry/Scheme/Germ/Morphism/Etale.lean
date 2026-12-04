/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Category
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

/-!
# Scheme germs and pointwise étaleness

This module re-exports representatives of scheme germ morphisms and the pointwise étaleness
predicate for scheme morphisms. Étaleness at a point is defined by the existence of compatible
affine neighborhoods on which the induced map of coordinate rings is étale.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Germ

namespace Etale

end Etale

end AlgebraicGeometry.Scheme.Germ
