/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism

/-!
# Identity-on-objects morphisms of groupoid schemes

This compatibility module exposes the shared identity-on-objects API to chapter-level
consumers.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.Hom

/- The shared owner defines the identity-on-objects predicate. -/
#check
  (AlgebraicGeometry.GroupoidScheme.Hom.IsIdentityOnObjects :
    {S : Scheme.{u}} → {G H : GroupoidScheme S} → Hom G H → G.U = H.U → Prop)

/- The shared owner exposes the defining equation of the predicate. -/

/- The shared owner exposes compatibility with source maps. -/

/- The shared owner exposes compatibility with target maps. -/

/- The shared owner exposes compatibility with groupoid composition. -/

/- The shared predicate holds for identity morphisms. -/

/- The shared predicate is closed under composition. -/

end AlgebraicGeometry.GroupoidScheme.Hom
