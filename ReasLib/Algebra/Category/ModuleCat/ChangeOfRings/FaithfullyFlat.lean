/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.Flat.Exact
public import ReasLib.CategoryTheory.Functor.Exactness.ReflectsEpiMono

/-!
# Faithfully flat extension of scalars

Faithful flatness is characterized by exact and faithful extension of scalars. Such extension of
scalars also reflects zero objects, monomorphisms, and epimorphisms.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace ModuleCat.ExtendScalars

end ModuleCat.ExtendScalars
