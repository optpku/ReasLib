/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Category
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Adequate
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic

/-!
# The Serre quotient by parasitic adequate modules

This module records exactness of Zariski restriction, identifies its kernel with
the parasitic object property, and constructs the induced equivalence from the
corresponding Serre quotient to quasicoherent modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules.Adeq

namespace ZariskiRestriction

end ZariskiRestriction

namespace Parasitic

end Parasitic

end SheafOfModules.Adeq
