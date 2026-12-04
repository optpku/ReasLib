/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.ClosedSupport
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Depth.Localization
public import ReasLib.RingTheory.Ideal.Localization

/-!
# Closed support, dualizing complexes, and localization

This module brings closed-support cohomology into scope alongside dualizing
complexes and the embedding of modules into the derived category. It also
re-exports results and constructions for localizing ideals and studying depth
under localization.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

end CategoryTheory.ModuleCat.SupportedOn
