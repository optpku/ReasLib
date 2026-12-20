/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.FreeGroup.Basis
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Powers of cyclically reduced elements in free groups

If the reduced word for a free-group element is cyclically reduced, the reduced
word for its `n`th natural power is the concatenation of `n` copies of that word.
Its reduced-word length is therefore `n` times the original length. The length
formula also holds for a cyclically reduced representative relative to a chosen
free basis.
-/

@[expose] public section

universe u v

noncomputable section

namespace FreeGroup

-- Local instance justification (noncanonical choice): `toWord` requires a decidable generator equality, and the theorem is stated for arbitrary generator types.
local instance freeGroupDecidableEq (α : Type u) : DecidableEq α := Classical.decEq α

/-- If the reduced word of a free-group element is cyclically reduced, every power is represented
by the concatenation of the corresponding number of copies of that reduced word. -/
theorem toWord_pow_of_isCyclicallyReduced {α : Type u} (w : FreeGroup α)
    (hw : IsCyclicallyReduced w.toWord) (n : ℕ) :
    toWord (w ^ n) = (List.replicate n w.toWord).flatten := by
  classical
  rw [toWord_pow, (hw.flatten_replicate n).isReduced.reduce_eq]

/-- The reduced-word norm of powers of a cyclically reduced free-group element grows linearly. -/
theorem norm_pow_of_isCyclicallyReduced {α : Type u} (w : FreeGroup α)
    (hw : IsCyclicallyReduced w.toWord) (n : ℕ) :
    norm (w ^ n) = n * norm w := by
  classical
  simpa [norm] using congrArg List.length (toWord_pow_of_isCyclicallyReduced w hw n)

end FreeGroup

namespace FreeGroupBasis

-- Local instance justification (noncanonical choice): `repr` and `toWord` require a decidable basis-index equality, with no canonical choice available.
local instance basisDecidableEq (ι : Type v) : DecidableEq ι := Classical.decEq ι

/-- Relative to a chosen free basis, the reduced-word norm of powers of an element whose
representation is cyclically reduced grows linearly. -/
theorem norm_repr_pow_of_isCyclicallyReduced {ι : Type v} {F : Type u} [Group F]
    (b : FreeGroupBasis ι F) (w : F)
    (hw : FreeGroup.IsCyclicallyReduced (b.repr w).toWord) (n : ℕ) :
    FreeGroup.norm (b.repr (w ^ n)) = n * FreeGroup.norm (b.repr w) := by
  classical
  simpa [map_pow] using FreeGroup.norm_pow_of_isCyclicallyReduced (b.repr w) hw n

end FreeGroupBasis
