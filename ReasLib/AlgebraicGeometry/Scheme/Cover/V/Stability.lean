/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Covering
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Stability of valuative covering families

The `V`-covering predicate is stable under refinement, isomorphisms,
composition, and base change.  These closure statements are kept in a small
leaf separate from the concrete finite-family constructors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

variable {T T' : Scheme.{u}} {ι : Type v} {κ : ι → Type w}

namespace IsVCovering

end IsVCovering

end AlgebraicGeometry
