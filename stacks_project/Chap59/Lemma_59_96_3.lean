/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coproduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/- Lemma 59.96.3 (1) - finite-cohomological-dimension derived direct image preserves coproducts. -/

/- Lemma 59.96.3 (2) - finite-cohomological-dimension derived global sections preserve coproducts. -/

end AlgebraicGeometry.Scheme
