module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace Finset

/-- Functions on a finset of cardinality three are equivalent to triples of values,
ordered by the enumeration `Finset.equivFinOfCardEq (s := s) h`. -/
noncomputable def arrowEquivTriple {ι : Type*} (s : Finset ι) (h : s.card = 3) (α : Type*) :
    (s → α) ≃ α × α × α :=
  (Equiv.piCongrLeft (fun _ : Fin 3 ↦ α) (Finset.equivFinOfCardEq (s := s) h)).trans <|
    (Equiv.piCongrLeft (fun _ : Option (Fin 2) ↦ α) (finSuccEquiv 2)).trans <|
      Equiv.piOptionEquivProd.trans <|
        Equiv.prodCongr (Equiv.refl α) (finTwoArrowEquiv α)

/-- The equivalence for a three-element finset evaluates a function at the elements
in positions zero, one, and two of the finset enumeration, in that order. -/
theorem arrowEquivTriple_apply {ι : Type*} (s : Finset ι) (h : s.card = 3) (α : Type*)
    (f : s → α) :
    arrowEquivTriple s h α f =
      (f ((Finset.equivFinOfCardEq (s := s) h).symm 0),
        f ((Finset.equivFinOfCardEq (s := s) h).symm 1),
        f ((Finset.equivFinOfCardEq (s := s) h).symm 2)) := by
  let g : Option (Fin 2) → α :=
    Equiv.piCongrLeft (fun _ : Option (Fin 2) ↦ α) (finSuccEquiv 2)
      (Equiv.piCongrLeft (fun _ : Fin 3 ↦ α) (Finset.equivFinOfCardEq (s := s) h) f)
  change (g none, g (some 0), g (some 1)) = _
  (simp only [g, Equiv.piCongrLeft_apply_eq_cast, cast_eq, finSuccEquiv_symm_none,
    finSuccEquiv_symm_some]; rfl)

end Finset
