/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over
public import ReasLib.CategoryTheory.Limits.Over.Products
public import ReasLib.CategoryTheory.Sites.Cech.Refinement

/-!
# Čech comparison for coproduct singleton families

This module records the canonical Čech-complex comparison isomorphisms induced by replacing a
finite family with the singleton family on the coproduct of its objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.FormalCoproduct.Over

noncomputable section

universe u

namespace AlgebraicGeometry.StandardTopology

end AlgebraicGeometry.StandardTopology

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Zariski

end AlgebraicGeometry.Scheme.Zariski
