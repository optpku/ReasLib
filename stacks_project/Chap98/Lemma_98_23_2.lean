/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.EssentialSurjection
import StacksCheckRecall

open CategoryTheory DerivedCategory Algebra

universe u

/- Lemma 98.23.2: For finite-type ring maps Λ → A → k with Λ and A Noetherian
and k the residue field of a prime of A, non-surjective degree −1 residue
homology yields a square-zero surjection with residue-field kernel, unchanged
residue Kähler differentials, and vanishing relative cotangent composite. -/

