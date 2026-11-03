/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero

/-!
# Compatibility checks for derived étale extension by zero
-/

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Etale

#check etaleModuleSheaf_preadditive

#check etaleRestriction_comp

end AlgebraicGeometry.Scheme.Etale
