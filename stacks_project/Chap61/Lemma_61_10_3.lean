/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Over
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Over

universe u v w

/- Lemma 61.10.3: if a contravariant functor on all schemes over a scheme `S`
is an h-sheaf and preserves directed affine limits, then it satisfies the
sheaf property for the V topology. -/

