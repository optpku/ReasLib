/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Category

/-!
# Adequacy and weak Serre classes

This module brings the weak Serre class criterion into the setting of adequate
modules on standard scheme sites. The criterion concerns an exact sequence of
five objects. Membership of the four outer objects in the class forces
membership of the middle object.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules.Adeq

end SheafOfModules.Adeq
