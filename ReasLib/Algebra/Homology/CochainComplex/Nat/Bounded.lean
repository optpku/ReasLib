/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.Algebra.Homology.CochainComplex.Bounded

/-!
# Bounded-above nonnegative cochain complexes

For a cochain complex indexed by `ℕ`, boundedness is the existence of an upper degree beyond
which all terms are zero objects.  This intrinsic predicate avoids extending a complex to integer
degrees merely to state its support condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.Nat

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A nonnegative cochain complex is bounded above if its terms are zero objects in all
sufficiently large degrees. -/
@[stacks 013H "bounded-above nonnegative cochain complexes"]
def IsBoundedAbove (K : CochainComplex C ℕ) : Prop :=
  ∃ b : ℕ, ∀ i : ℕ, b < i → IsZero (K.X i)

namespace IsBoundedAbove

end IsBoundedAbove

end CochainComplex.Nat
