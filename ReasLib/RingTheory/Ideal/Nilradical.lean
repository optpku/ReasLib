/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The nilradical under ring equivalences

The nilradical of a commutative semiring is the ideal of its nilpotent elements.
`RingEquiv.map_nilradical` shows that a ring equivalence maps the nilradical of
its source onto the nilradical of its target.
-/

public section

namespace RingEquiv

/-- A ring equivalence preserves the nilradical ideal. -/
lemma map_nilradical {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) : (nilradical R).map (e : R →+* S) = nilradical S := by
  ext y
  constructor
  · intro hy
    rcases
        (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).1 hy with
      ⟨x, hx, rfl⟩
    exact (mem_nilradical).2 (((mem_nilradical).1 hx).map (e : R →+* S))
  · intro hy
    refine (Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective).2 ?_
    refine ⟨e.symm y, ?_, by simp⟩
    exact (mem_nilradical).2 (((mem_nilradical).1 hy).map (e.symm : S →+* R))

end RingEquiv
