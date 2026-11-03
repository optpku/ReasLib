/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section

/-!
# Additive Hom Transport Along Isomorphisms

This module packages the ordinary `Iso.homCongr` equivalence as an additive equivalence in a
preadditive category. It is deliberately independent of derived categories and cochain
complexes, so it can be used whenever a calculation transports Hom groups across isomorphisms.
-/

namespace CategoryTheory

namespace Iso

universe v u

end Iso

end CategoryTheory
