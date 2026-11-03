/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Zariski
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Étale sites in chosen big-site presentations

This module defines the big slice and small étale site of a chosen presentation.
It also shows that standard étale and Zariski covering families can be represented
by covering families in the chosen big étale site.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry

namespace AlgebraicGeometry.ChosenBigSite

namespace Etale

end Etale

end AlgebraicGeometry.ChosenBigSite

namespace AlgebraicGeometry.ChosenBigEtaleSite

end AlgebraicGeometry.ChosenBigEtaleSite
