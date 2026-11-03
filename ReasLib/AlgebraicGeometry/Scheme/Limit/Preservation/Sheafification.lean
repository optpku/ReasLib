/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.Limit.Preservation

/-!
# Sheafification preserves directed affine limits

If a set-valued functor on the big fppf site of schemes over `S` preserves
directed inverse limits of affines, then so does its fppf sheafification.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Over

namespace IsLimitPreserving

end IsLimitPreserving

end AlgebraicGeometry.Scheme.Over
