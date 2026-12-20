/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# SQ-universality

`IsSQUniversal G` means that every countable group embeds into a quotient of
some subgroup of `G`. The property is invariant under group isomorphism.
A group containing a free subgroup on countably infinitely many generators
is SQ-universal, since that subgroup surjects onto every countable group.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977), Chapter 2.
-/

@[expose] public section

universe u v w

/-- A group is `SQ`-universal when every countable group embeds in a quotient of one of its
subgroups. -/
def IsSQUniversal (G : Type u) [Group G] : Prop :=
  ∀ {H : Type w} [Group H] [Countable H],
    ∃ (S : Subgroup G) (N : Subgroup S) (_ : N.Normal) (φ : H →* S ⧸ N),
      Function.Injective φ

namespace IsSQUniversal

/-- `SQ`-universality is invariant under multiplicative equivalence. -/
theorem of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G')
    (hG : IsSQUniversal.{u, w} G) : IsSQUniversal.{v, w} G' := by
  intro H _ _
  obtain ⟨S, N, hN, φ, hφ⟩ :
      ∃ (S : Subgroup G) (N : Subgroup S) (_ : N.Normal) (φ : H →* S ⧸ N),
        Function.Injective φ := hG
  let S' : Subgroup G' := S.map (e : G →* G')
  let N' : Subgroup S' := N.map (e.subgroupMap S : S →* S')
  let _ : N'.Normal := hN.map (e.subgroupMap S : S →* S') (e.subgroupMap S).surjective
  let eQ : S ⧸ N ≃* S' ⧸ N' := QuotientGroup.congr N N' (e.subgroupMap S) rfl
  exact ⟨S', N', inferInstance, eQ.toMonoidHom.comp φ, eQ.injective.comp hφ⟩

/-- `SQ`-universality is preserved and reflected by multiplicative equivalence. -/
theorem iff_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G') :
    IsSQUniversal.{u, w} G ↔ IsSQUniversal.{v, w} G' :=
  ⟨of_mulEquiv e, of_mulEquiv e.symm⟩

/-- A group containing a free subgroup on countably many generators is `SQ`-universal. -/
theorem of_freeGroup_nat_embedding {G : Type u} [Group G] (f : FreeGroup ℕ →* G)
    (hf : Function.Injective f) : IsSQUniversal.{u, w} G := by
  intro H _ _
  obtain ⟨generators, hgenerators⟩ := exists_surjective_nat H
  let e : FreeGroup ℕ ≃* f.range := MonoidHom.ofInjective hf
  let g : f.range →* H := (FreeGroup.lift generators).comp e.symm.toMonoidHom
  have hg : Function.Surjective g :=
    (FreeGroup.lift_surjective_of_surjective hgenerators).comp e.symm.surjective
  let eQ := (QuotientGroup.quotientKerEquivOfSurjective g hg).symm
  exact ⟨f.range, g.ker, inferInstance, eQ.toMonoidHom, eQ.injective⟩

end IsSQUniversal
