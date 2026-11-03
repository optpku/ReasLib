/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Computations.Action.Objects
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Composition

/-!
# Comparison computations for the ordinary inertia pseudofunctor

This leaf exposes both directions of the packaged identity and composition comparisons, including
their Cat-wrapper projections and underlying arrows.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v

namespace CategoryTheory
namespace Inertia

end Inertia
end CategoryTheory
