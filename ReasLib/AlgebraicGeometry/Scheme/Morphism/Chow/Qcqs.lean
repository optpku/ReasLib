/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Chow

/-!
# Chow's lemma over a qcqs base

This file packages the diagram supplied by the quasi-compact, quasi-separated form of Chow's
lemma.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace ChowLemmaQcqsModification

variable {X S : Scheme.{u}} {f : X ⟶ S}

end ChowLemmaQcqsModification

end AlgebraicGeometry
