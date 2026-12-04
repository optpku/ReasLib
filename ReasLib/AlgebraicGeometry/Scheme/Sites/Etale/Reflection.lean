/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PropertyC
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.CategoryTheory.Sites.DenseSubsite.Reflection

/-!
# Reflection on the small étale site

This module brings together the small and big étale topoi and the comparison
between restriction and base change. It also exposes Property (C), the
condition that every small étale object over the source admits a surjective
map from an étale object pulled back from the target, alongside the general
reflection machinery for dense subsites.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open scoped MorphismOfTopoiIn

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

end AlgebraicGeometry.Scheme.Etale.SmallToBig
