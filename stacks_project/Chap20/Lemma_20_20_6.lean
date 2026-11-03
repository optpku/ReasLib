/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial
public import ReasLib.Topology.Sheaves.Types.Constant
public import stacks_project.Chap20.ConstantIntegerSheaf
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.GroupTheory.Archimedean

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open scoped TopCat

noncomputable section

universe u

/-- The concrete presheaf of locally constant functions. -/
private abbrev locallyConstantPresheaf (X : TopCat.{u}) (A : Type u) :
    X.Presheaf (Type u) where
  obj U := { f : U.unop → A // IsLocallyConstant f }
  map i := TypeCat.ofHom fun f ↦
    ⟨fun x ↦ f.1 (i.unop x),
      f.2.comp_continuous (Opens.isOpenEmbedding_of_le i.unop.le).continuous⟩

/-- Locally constant functions are precisely continuous maps to the discrete space. -/
private def locallyConstantPresheafIso (X : TopCat.{u}) (A : Type u) :
    presheafToTop X (TopCat.discrete.obj A) ≅ locallyConstantPresheaf X A := by
  -- Local instance justification (defeq pin): TopCat.discrete.obj A carries the bottom topology; pin that same topology to interpret continuous maps as locally constant functions.
  letI : TopologicalSpace A := ⊥
  -- Local instance justification (proof-local temporary data): the preceding bottom topology is discrete by definition, exactly the proof required by IsLocallyConstant.iff_continuous in this comparison.
  letI : DiscreteTopology A := ⟨rfl⟩
  exact NatIso.ofComponents (fun U ↦ Equiv.toIso
    { toFun := fun (f : (Opens.toTopCat X).obj U.unop ⟶ TopCat.discrete.obj A) ↦
        ⟨fun x ↦ f.hom x,
          (@IsLocallyConstant.iff_continuous U.unop (TopCat.discrete.obj A)
            _ _ ⟨rfl⟩ f.hom).2 f.hom.continuous⟩
      invFun := fun f ↦ TopCat.ofHom
        (⟨f.1, f.2.continuous⟩ : C(U.unop, TopCat.discrete.obj A))
      left_inv := fun f ↦ by apply TopCat.hom_ext; rfl
      right_inv := fun f ↦ by apply Subtype.ext; rfl })
    (by intro U V i; ext f x; rfl)

/-- The locally constant sheaf, transported from the canonical discrete-map sheaf. -/
private abbrev locallyConstantSheaf (X : TopCat.{u}) (A : Type u) :
    X.Sheaf (Type u) :=
  ⟨locallyConstantPresheaf X A,
    (CategoryTheory.Presheaf.isSheaf_of_iso_iff (locallyConstantPresheafIso X A)).mp
      (sheafToTop (X := X) (TopCat.discrete.obj A)).property⟩

section SubobjectRestriction

variable {X : TopCat.{u}}

namespace CategoryTheory.Subobject

end CategoryTheory.Subobject

end SubobjectRestriction

section

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

/-
Domain-style sampling for Lemma 20.20.6:
- primary domain: subobjects of abelian sheaves on a topological space, their restriction to an
  open subset, and the canonical constant sheaves with values `ℤ` and `dℤ`;
- sampled owner declarations:
  `constantIntegerSheaf`,
  sheaf restriction `↾` and `↾ₘ`,
  `CategoryTheory.Subobject.restrict`,
  `CategoryTheory.Subobject.mk`,
  `CategoryTheory.Subobject.arrow`,
  `constantSheaf`;
- best owner abstraction: the core owners are the sheaf restriction functor `↾` and the canonical
  subsheaf restriction owner `CategoryTheory.Subobject.restrict`, used via the canonical
  function surface `Subobject.restrict ℋ U : Subobject (𝒢 ↾ U)`;
- primitive data: the integer `d` and the subgroup inclusion `dℤ ↪ ℤ`;
- derived API: the ambient subobject `integerMultiplesSubobject X d`.
- source/core/bridge triage:
  `source-facing`: the existence of a nonempty open restriction on which `ℋ` agrees with
  `integerMultiplesSubobject X d`;
  `core/canonical`: `constantIntegerSheaf`, sheaf restriction `↾`, and
  `CategoryTheory.Subobject.restrict`;
  `bridge/view`: the concrete constant sheaf on `AddSubgroup.zmultiples d` and its induced
  monomorphism into `constantIntegerSheaf`, which should stay internal to the file because the
  reusable public owner is the ambient subobject. 
-/

/-- The constant abelian sheaf with value the subgroup `dℤ ⊆ ℤ`. -/
abbrev integerMultiplesSheaf (Y : TopCat.{u}) (d : ℤ) :
    Y.Sheaf AddCommGrpCat.{u} :=
  ((constantSheaf
      (Opens.grothendieckTopology Y)
      AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ↥(AddSubgroup.zmultiples d))) : Y.Sheaf AddCommGrpCat.{u})

/-- The coefficient inclusion `ULift (dℤ) ⟶ ULift ℤ`. -/
def integerMultiplesCoefficientInclusion (d : ℤ) :
    AddCommGrpCat.of (ULift.{u} ↥(AddSubgroup.zmultiples d)) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) :=
  AddCommGrpCat.ofHom
    { toFun := fun n ↦ ⟨n.down.1⟩
      map_zero' := rfl
      map_add' := by
        intro a b
        rfl }

/-- The canonical inclusion of the constant sheaf with value `dℤ` into `constantIntegerSheaf Y`. -/
def integerMultiplesSheafInclusion (Y : TopCat.{u}) (d : ℤ) :
    integerMultiplesSheaf Y d ⟶ constantIntegerSheaf Y :=
  (constantSheaf
      (Opens.grothendieckTopology Y)
      AddCommGrpCat.{u}).map <|
    integerMultiplesCoefficientInclusion d

theorem integerMultiplesSheafInclusion_mono (Y : TopCat.{u}) (d : ℤ) :
    Mono (integerMultiplesSheafInclusion Y d) := by
  let f := integerMultiplesCoefficientInclusion d
  have hf : Mono f := by
    dsimp [f]
    refine (AddCommGrpCat.mono_iff_injective _).2 ?_
    rintro ⟨a⟩ ⟨b⟩ hab
    apply ULift.ext
    apply Subtype.ext
    exact congrArg ULift.down hab
  let F := constantSheaf
    (Opens.grothendieckTopology Y)
    AddCommGrpCat.{u}
  have hF : PreservesLimitsOfShape WalkingCospan F := by
    dsimp [F, CategoryTheory.constantSheaf]
    infer_instance
  letI : PreservesLimitsOfShape WalkingCospan F := hF
  change @Mono (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) _ _ _ (F.map f)
  exact Functor.map_mono F f

/-- The canonical subobject of `constantIntegerSheaf Y` with sections in `dℤ`. -/
abbrev integerMultiplesSubobject (Y : TopCat.{u}) (d : ℤ) :
    Subobject (constantIntegerSheaf Y) :=
  letI := integerMultiplesSheafInclusion_mono Y d
  Subobject.mk (integerMultiplesSheafInclusion Y d)

omit [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}] in
/-- Helper for Lemma 20.20.6: every nonempty open subspace of an irreducible space is itself
irreducible. -/
private theorem irreducibleSpaceOfOpenNeBot [IrreducibleSpace X]
    (U : Opens X) (hU : U ≠ ⊥) :
    IrreducibleSpace U := by
  -- Restrict the ambient irreducible set `Set.univ` to the open subset `U`.
  refine Subtype.irreducibleSpace ?_
  refine ⟨U.ne_bot_iff_nonempty.mp hU, ?_⟩
  simpa [Set.inter_univ] using
    (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset U.2 (by simp)

/-- Helper for Lemma 20.20.6: every additive subgroup of `ℤ` is `nℤ` for some natural number
generator `n`. -/
private theorem exists_natGenerator_intSubgroup (H : AddSubgroup ℤ) :
    ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
  -- Normalize the cyclic generator from `Int.subgroup_cyclic` to its natural absolute value.
  rcases Int.subgroup_cyclic H with ⟨a, ha⟩
  refine ⟨a.natAbs, ?_⟩
  calc
    H = AddSubgroup.closure {a} := ha
    _ = AddSubgroup.zmultiples a := by
      simp [AddSubgroup.zmultiples_eq_closure]
    _ = AddSubgroup.zmultiples (a.natAbs : ℤ) := by
      simpa using (Int.zmultiples_natAbs a).symm

/-- Helper for Lemma 20.20.6: a strict enlargement of `nℤ` inside `ℤ` has a strictly smaller
positive natural generator. -/
private theorem natGenerator_lt_of_zmultiples_lt_zmultiples
    {n m : ℕ} (hn : n ≠ 0)
    (h : AddSubgroup.zmultiples (n : ℤ) < AddSubgroup.zmultiples (m : ℤ)) :
    m < n := by
  -- Membership of `n` in the larger subgroup records the divisibility `m ∣ n`.
  have hmn_mem : (n : ℤ) ∈ AddSubgroup.zmultiples (m : ℤ) := by
    exact h.1 (by simp)
  have hmn_dvd : m ∣ n := by
    rw [Int.mem_zmultiples_iff] at hmn_mem
    exact Int.natCast_dvd_natCast.mp hmn_mem
  have hmn_le : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmn_dvd
  have hmn_ne : m ≠ n := by
    intro hmn_eq
    apply h.2
    subst hmn_eq
    rfl
  exact lt_of_le_of_ne hmn_le hmn_ne

/-- Helper for Lemma 20.20.6: on a nonempty irreducible open, evaluation at a point classifies
locally constant `ULift ℤ`-valued sections by the corresponding integer. -/
private noncomputable def locallyConstantIntegerEquivInt [IrreducibleSpace X]
    (U : Opens X) (hU : Nonempty U) :
    ↑((locallyConstantSheaf X (ULift.{u} ℤ)).1.obj (Opposite.op U)) ≃ ℤ where
  toFun s := (s.1 (Classical.choice hU)).down
  invFun n := ⟨fun _ ↦ (⟨n⟩ : ULift.{u} ℤ), IsLocallyConstant.const (⟨n⟩ : ULift.{u} ℤ)⟩
  left_inv s := by
    -- Every locally constant function on a nonempty irreducible open is constant.
    apply Subtype.ext
    funext x
    let x₀ : U := Classical.choice hU
    have hU_ne_bot : U ≠ ⊥ := by
      rw [U.ne_bot_iff_nonempty]
      exact ⟨x₀.1, x₀.2⟩
    have hconst : s.1 x = s.1 x₀ := by
      letI : IrreducibleSpace U :=
        irreducibleSpaceOfOpenNeBot (X := X) U hU_ne_bot
      simpa [x₀] using s.2.apply_eq_of_preconnectedSpace x x₀
    simpa [x₀] using hconst.symm
  right_inv n := by
    rfl

/-- Helper for Lemma 20.20.6: raw sections of `locallyConstantSheaf` are the usual
`LocallyConstant` functions on the open. -/
private def locallyConstantSectionEquivLocallyConstant
    (U : Opens X) :
    ↑((locallyConstantSheaf X (ULift.{u} ℤ)).1.obj (Opposite.op U)) ≃
      LocallyConstant U (ULift.{u} ℤ) where
  toFun s := ⟨s.1, s.2⟩
  invFun s := ⟨s, s.isLocallyConstant⟩
  left_inv s := rfl
  right_inv s := by
    ext x
    rfl

/-- Helper for Lemma 20.20.6: under `locallyConstantSectionEquivLocallyConstant`, evaluation at a
point is just evaluation of the underlying raw section. -/
private theorem locallyConstantSectionEquivLocallyConstant_apply
    (U : Opens X)
    (s : ↑((locallyConstantSheaf X (ULift.{u} ℤ)).1.obj (Opposite.op U)))
    (x : U) :
    locallyConstantSectionEquivLocallyConstant (X := X) U s x = s.1 x := rfl

/-- Helper for Lemma 20.20.6: transport the additive structure on locally constant functions to
raw sections of `locallyConstantSheaf`. -/
private noncomputable instance locallyConstantSectionAddCommGroup
    (U : Opens X) :
    AddCommGroup ↑((locallyConstantSheaf X (ULift.{u} ℤ)).1.obj (Opposite.op U)) :=
  Equiv.addCommGroup (locallyConstantSectionEquivLocallyConstant (X := X) U)

/-- Helper for Lemma 20.20.6: after identifying raw locally constant sections with
`LocallyConstant`, evaluation at a point is additive. -/
private noncomputable def locallyConstantIntegerAddEquivInt [IrreducibleSpace X]
    (U : Opens X) (hU : Nonempty U) :
    ↑((locallyConstantSheaf X (ULift.{u} ℤ)).1.obj (Opposite.op U)) ≃+ ℤ := by
  let x₀ : U := Classical.choice hU
  let eLC :
      LocallyConstant U (ULift.{u} ℤ) ≃+ ℤ :=
    { toFun := fun s ↦ (s x₀).down
      invFun := fun n ↦ LocallyConstant.const U (⟨n⟩ : ULift.{u} ℤ)
      left_inv := by
        intro s
        -- Proof comment: irreducibility forces every locally constant function on `U` to be
        -- constant, so evaluation at `x₀` recovers the whole section.
        ext x
        have hU_ne_bot : U ≠ ⊥ := by
          rw [U.ne_bot_iff_nonempty]
          exact ⟨x₀.1, x₀.2⟩
        letI : IrreducibleSpace U := irreducibleSpaceOfOpenNeBot (X := X) U hU_ne_bot
        simpa [x₀] using (s.isLocallyConstant.apply_eq_of_preconnectedSpace x x₀).symm
      right_inv := by
        intro n
        rfl
      map_add' := by
        intro s t
        rfl }
  -- Proof comment: convert the raw sheaf sections to the standard locally constant owner first,
  -- then evaluate there additively.
  exact (Equiv.addEquiv (locallyConstantSectionEquivLocallyConstant (X := X) U)).trans eLC

-- Proof sketch: on an irreducible space, every nonempty open subset has only constant sections in
-- `constantIntegerSheaf X`. The subgroup cut out by `ℋ` on a nonempty open is therefore some
-- `nℤ`, and if this subgroup is not yet locally constant one can
-- shrink to a smaller nonempty open with strictly smaller positive generator; well-foundedness of
-- the positive integers forces this process to stop.

end
