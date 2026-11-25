module

public import Mathlib.RingTheory.Nilpotent.Lemmas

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
