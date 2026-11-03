/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
public import ReasLib.CategoryTheory.Sites.Derived.Sections
import StacksCheckRecall

@[expose] public section

/- 20.2.0.3: the cohomology of a sheaf on an object is computed by the corresponding sections
complex of an injective resolution.  The tagged check retains the objectwise sheaf semantics;
the generic injective-resolution owner is checked separately. -/

open CategoryTheory Opposite Limits

universe u

namespace CategoryTheory.Sheaf

#check @CategoryTheory.InjectiveResolution.isoRightDerivedObj

end CategoryTheory.Sheaf

end
