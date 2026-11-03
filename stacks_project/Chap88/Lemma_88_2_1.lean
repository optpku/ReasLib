/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.InverseLimit
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.Polynomial
import StacksCheckRecall

/-!
# Lemma 88.2.1

Inverse limits reconstruct finite-type adic algebra systems. Finite-variable polynomial
completions are topologically finite type, and every topologically finite type algebra
is a quotient of one of these completions.
-/

@[expose] public section

open CategoryTheory

universe u

variable {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG)

/- Lemma 88.2.1 (1). The inverse-limit functor is a quasi-inverse of the adic
quotient-system functor for a finitely generated ideal. -/

/- Lemma 88.2.1 (2). The adic completion of a finite-variable polynomial ring
is a topologically finite type algebra. -/

/- Lemma 88.2.1 (3). Every topologically finite type algebra is isomorphic to
an ideal quotient of a finite-variable polynomial completion. -/

