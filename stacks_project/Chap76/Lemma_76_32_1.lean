/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Integral.Glueing
import StacksCheckRecall

/-!
# Glueing factorization of an integral morphism at a closed point

An integral morphism factors through the relative spectrum of an algebra pullback
at a closed field-valued point. The first factor is an isomorphism away from the
fibre, which has exactly one point with residue field the given field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 76.32.1: the glueing factorization is integral, is an isomorphism away
from the distinguished fibre, has a singleton fibre with the given residue field,
and is finite when the original morphism is finite over a locally Noetherian target. -/

