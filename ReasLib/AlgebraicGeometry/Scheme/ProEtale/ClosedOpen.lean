/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Closed immersions and open complements on the pro-étale site

This module brings together the open complement of a closed immersion and direct image
for abelian sheaves on the small and big pro-étale sites. It also reexports the
extension-by-zero imports and the categorical infrastructure for short exact sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (F : Sheaf (topology X) AddCommGrpCat.{u + 1})

end AlgebraicGeometry.Scheme.ProEt
