/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom

/-!
# Groupoid schemes and pre-relations

This module re-exports groupoid schemes and the construction of their underlying
pre-relation from the target and source maps. It also re-exports morphisms of
pre-relations, which commute with both endpoint maps and are cartesian when the
square formed by the source maps is a pullback.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidScheme

namespace Hom

end Hom

end AlgebraicGeometry.GroupoidScheme
