/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Retract
public import ReasLib.Algebra.Category.ModuleCat.Pure
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Criteria

/-!
# Imports for presentations of pure projective modules

This module brings together direct sums of modules, categorical retracts, and
criteria for universal exactness of short complexes. It re-exports the definition
of pure projectivity in terms of the exactness of the covariant Hom functor on
universally exact short complexes.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R]

namespace PureProjective

end PureProjective

end ModuleCat
