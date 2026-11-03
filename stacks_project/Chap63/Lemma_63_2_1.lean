/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SupportExcision
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

open AlgebraicGeometry.Scheme.Etale

/- Lemma 63.2.1: an étale-site morphism identifying a closed subscheme with a
closed image induces a canonical bijection of the corresponding supported
sections. The comparison is restriction when the inverse-image support equals
the original closed image. -/

