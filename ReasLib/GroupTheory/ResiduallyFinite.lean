/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.End
import Mathlib.Basic.Finite.Prod
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Residual finiteness of automorphism groups

The automorphism group of a finitely generated residually finite group
`G` is residually finite. For a nonidentity automorphism, choose an element
it moves and a finite quotient `Q` that distinguishes the two elements.
Finite generation makes the set of homomorphisms from `G` to `Q` finite.
The action by precomposition with inverse automorphisms then separates the
chosen automorphism from the identity in a finite permutation group.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

public section

universe u

namespace MulAut

/-- The automorphism group of a finitely generated residually finite group is residually finite.
A finite quotient distinguishing an element from its image under an automorphism gives a
separating permutation action on the finite set of homomorphisms to that quotient. -/
instance instResiduallyFiniteOfFG {G : Type u} [Group G] [Group.FG G]
    [Group.ResiduallyFinite G] : Group.ResiduallyFinite (MulAut G) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro α hα
  have hmoved : ∃ x : G, α x ≠ x := by
    by_contra! h
    exact hα (MulEquiv.ext h)
  obtain ⟨x, hx⟩ := hmoved
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite (α x) x hx
  let Q := G ⧸ N.toSubgroup
  let q : G →* Q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨S, hS, hSfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have : Finite S := hSfinite
  have : Finite (G →* Q) := by
    apply Finite.of_injective (fun (f : G →* Q) (s : S) ↦ f s)
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hS (fun s hs ↦ congrFun h ⟨s, hs⟩)
  let ρ : MulAut G →* Equiv.Perm (G →* Q) :=
    { toFun := fun β ↦
        { toFun := fun f ↦ f.comp β.symm.toMonoidHom
          invFun := fun f ↦ f.comp β.toMonoidHom
          left_inv := fun f ↦ MonoidHom.ext fun y ↦
            congrArg f (β.symm_apply_apply y)
          right_inv := fun f ↦ MonoidHom.ext fun y ↦
            congrArg f (β.apply_symm_apply y) }
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨Equiv.Perm (G →* Q), inferInstance, inferInstance, ρ, ?_⟩
  intro h
  have heval := congrArg (fun σ : Equiv.Perm (G →* Q) ↦ σ q (α x)) h
  change q (α.symm (α x)) = q (α x) at heval
  rw [α.symm_apply_apply] at heval
  exact hN heval.symm

end MulAut
