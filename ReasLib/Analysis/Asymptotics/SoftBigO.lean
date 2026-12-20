/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Soft Big-O notation

`Asymptotics.IsSoftBigO` compares two real-valued functions along a filter,
relative to a natural-valued size function. It allows the comparison function
to be multiplied by a natural power of `log (size + 2)` before applying
ordinary Big-O. The notation `=Õ` records both the size function and the
filter.
-/

public section

universe u

namespace Asymptotics

/-- A soft Big-O bound for real-valued functions `f` and `g` along a filter `l`, relative
to a natural-valued size function `size`, allows an omitted polylogarithmic factor:
`f` is Big-O of `g` multiplied by some natural power of `log (size + 2)`. -/
@[expose] def IsSoftBigO {α : Type u} (l : Filter α) (size : α → ℕ) (f g : α → ℝ) : Prop :=
  ∃ logPower : ℕ, f =O[l] fun x ↦ (Real.log ((size x : ℝ) + 2)) ^ logPower * g x

end Asymptotics

@[inherit_doc Asymptotics.IsSoftBigO]
notation:100 f " =Õ[" size:100 "; " l:100 "] " g:100 => Asymptotics.IsSoftBigO l size f g

namespace Asymptotics

/-- A soft Big-O comparison along `l` is equivalent to an ordinary Big-O bound along `l`
after multiplying the comparison function by some natural power of `log (size + 2)`,
where `size` is natural-valued. -/
theorem isSoftBigO_iff
    {α : Type u} {l : Filter α} {size : α → ℕ} {f g : α → ℝ} :
    IsSoftBigO l size f g ↔
      ∃ logPower : ℕ, f =O[l] fun x ↦ (Real.log ((size x : ℝ) + 2)) ^ logPower * g x := by
  rfl

end Asymptotics
