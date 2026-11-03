/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Lattice
public import ReasLib.GroupTheory.Perm.DeletedIndex
public import stacks_project.Chap20.Lemma_20_9_3
public import ReasLib.Topology.Opens.Instances

/-! @stack 01FH -/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open CategoryTheory.Limits.CompleteLattice
open scoped BigOperators

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v}

/- Domain-style sampling for Definition 20.23.1:
- primary domain: alternating Čech cochain complexes of abelian presheaves on a family of opens;
- sampled owner API:
  `cechComplexFunctor`,
  `cechTerm`,
  `cechDifferentialToFun`,
  `CochainComplex.of`;
- best owner abstraction: this item is `source-facing`, so the owner is the alternating Čech
  subcomplex itself, implemented as the canonical subgroup restriction of the ordinary Čech owner
  `(cechComplexFunctor 𝒰).obj ℱ`.

Source/core/bridge triage:
- `source-facing`: alternating Čech cochains, their restricted differential, the resulting complex,
  and its canonical inclusion into the ordinary Čech complex;
- `core/canonical`: the ordinary Čech complex `(cechComplexFunctor 𝒰).obj ℱ`;
- `bridge/view`: the tuplewise predicate `IsAlternatingCechCochain` and the inclusion map into the
  ordinary Čech complex.

Primitive data versus derived API:
- primitive data: the alternating predicate on ordinary Čech cochains;
- derived API: the alternating subgroup in each degree, the restricted differential, the resulting
  cochain complex, and its inclusion into the ordinary Čech complex. -/

/-- Permuting the indices of a Čech tuple does not change the corresponding intersection of opens. -/
theorem cechIntersection_comp_perm (𝒰 : ι → Opens X) {p : ℕ}
    (σ : Fin (p + 1) → ι) (τ : Equiv.Perm (Fin (p + 1))) :
    cechIntersection 𝒰 (σ ∘ τ) = cechIntersection 𝒰 σ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a ↦ ?_
    simpa [cechIntersection, Function.comp] using
      (iInf_le (fun b : Fin (p + 1) ↦ 𝒰 (σ (τ b))) (τ.symm a))
  · refine le_iInf fun a ↦ ?_
    simpa [cechIntersection, Function.comp] using
      (iInf_le (fun b : Fin (p + 1) ↦ 𝒰 (σ b)) (τ a))

/-- The predicate that a degree-`p` Čech cochain is alternating: it vanishes on repeated indices
and transforms by the sign of a permutation. -/
def IsAlternatingCechCochain (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (s : cechTerm 𝒰 F p) : Prop :=
  (∀ σ : Fin (p + 1) → ι, ¬ Function.Injective σ → s σ = 0) ∧
    ∀ (σ : Fin (p + 1) → ι) (τ : Equiv.Perm (Fin (p + 1))),
      F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (s (σ ∘ τ)) =
        (Equiv.Perm.sign τ) • s σ

/-- An alternating Čech cochain vanishes on tuples with repeated indices. -/
theorem IsAlternatingCechCochain.eq_zero_of_not_injective
    {𝒰 : ι → Opens X} {F : X.Presheaf AddCommGrpCat.{max u v}} {p : ℕ}
    {s : cechTerm 𝒰 F p} (hs : IsAlternatingCechCochain 𝒰 F p s) {σ : Fin (p + 1) → ι}
    (hσ : ¬ Function.Injective σ) :
    s σ = 0 :=
  hs.1 σ hσ

/-- An alternating Čech cochain transforms by the sign of a permutation of its indices. -/
theorem IsAlternatingCechCochain.perm
    {𝒰 : ι → Opens X} {F : X.Presheaf AddCommGrpCat.{max u v}} {p : ℕ}
    {s : cechTerm 𝒰 F p} (hs : IsAlternatingCechCochain 𝒰 F p s) (σ : Fin (p + 1) → ι)
    (τ : Equiv.Perm (Fin (p + 1))) :
    F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (s (σ ∘ τ)) =
      (Equiv.Perm.sign τ) • s σ :=
  hs.2 σ τ

-- Proof sketch: the zero cochain vanishes on all repeated tuples and is fixed by every signed
-- permutation relation.
/-- The zero Čech cochain is alternating. -/
@[simp] theorem isAlternatingCechCochain_zero (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    IsAlternatingCechCochain 𝒰 F p 0 := by
  constructor
  · -- The zero cochain vanishes on every tuple, hence in particular on noninjective ones.
    intro σ hσ
    rfl
  · -- Every morphism of abelian groups sends zero to zero, and signed multiples of zero are zero.
    intro σ τ
    rw [Pi.zero_apply, map_zero, Pi.zero_apply]
    simp

-- Proof sketch: the alternating conditions are linear, so the sum of two alternating cochains is
-- again alternating.
/-- Alternating Čech cochains are closed under addition. -/
theorem IsAlternatingCechCochain.add (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) {s t : cechTerm 𝒰 F p}
    (hs : IsAlternatingCechCochain 𝒰 F p s)
    (ht : IsAlternatingCechCochain 𝒰 F p t) :
    IsAlternatingCechCochain 𝒰 F p (s + t) := by
  constructor
  · -- Vanishing on repeated tuples is preserved by pointwise addition.
    intro σ hσ
    simp [hs.eq_zero_of_not_injective hσ, ht.eq_zero_of_not_injective hσ]
  · -- The signed permutation relation is linear in the cochain value.
    intro σ τ
    calc
      F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op ((s + t) (σ ∘ τ)) =
          F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (s (σ ∘ τ)) +
            F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (t (σ ∘ τ)) := by
              simp [Pi.add_apply]
      _ = (Equiv.Perm.sign τ) • s σ + (Equiv.Perm.sign τ) • t σ := by
            rw [hs.perm σ τ, ht.perm σ τ]
      _ = (Equiv.Perm.sign τ) • (s + t) σ := by
            simp [Pi.add_apply]

-- Proof sketch: negation preserves both vanishing on repeated indices and the signed permutation
-- relation.
/-- Alternating Čech cochains are closed under negation. -/
theorem IsAlternatingCechCochain.neg (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) {s : cechTerm 𝒰 F p}
    (hs : IsAlternatingCechCochain 𝒰 F p s) :
    IsAlternatingCechCochain 𝒰 F p (-s) := by
  constructor
  · -- Vanishing on repeated tuples is preserved by negation.
    intro σ hσ
    simp [hs.eq_zero_of_not_injective hσ]
  · -- Negation commutes with every restriction map and with integer scalar multiplication.
    intro σ τ
    simpa using congrArg Neg.neg (hs.perm σ τ)

/-- The additive subgroup of degree-`p` alternating Čech cochains. -/
def alternatingCechTermSubgroup (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    AddSubgroup (cechTerm 𝒰 F p) where
  carrier := {s | IsAlternatingCechCochain 𝒰 F p s}
  zero_mem' := isAlternatingCechCochain_zero 𝒰 F p
  add_mem' hs ht := IsAlternatingCechCochain.add 𝒰 F p hs ht
  neg_mem' hs := IsAlternatingCechCochain.neg 𝒰 F p hs

/-- The degree-`p` term of the alternating Čech complex. -/
abbrev alternatingCechTerm (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    AddCommGrpCat.{max u v} :=
  AddCommGrpCat.of (alternatingCechTermSubgroup 𝒰 F p)

private theorem exists_succAbove_preimage {n : ℕ} (j i : Fin (n + 1)) (h : i ≠ j) :
    ∃ k : Fin n, j.succAbove k = i := by
  rcases lt_or_gt_of_ne h with hij | hji
  · refine ⟨i.castPred (Fin.ne_of_lt (Nat.lt_of_lt_of_le hij j.le_last)), ?_⟩
    exact Fin.succAbove_castPred_of_lt j i hij
  · refine ⟨i.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hji)), ?_⟩
    exact Fin.succAbove_pred_of_lt j i hji

private theorem comp_swap_eq_self {n : ℕ} {α : Type*} (σ : Fin n → α) {a b : Fin n}
    (hab : σ a = σ b) :
    σ ∘ Equiv.swap a b = σ := by
  funext k
  simpa [Function.comp] using Equiv.apply_swap_eq_self hab k

private theorem comp_succAbove_not_injective_of_eq {n : ℕ} {α : Type*} (σ : Fin (n + 1) → α)
    {a b j : Fin (n + 1)} (hab : σ a = σ b) (hne : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    ¬ Function.Injective (σ ∘ j.succAboveEmb) := by
  intro h
  obtain ⟨a', ha'⟩ := exists_succAbove_preimage j a hja.symm
  obtain ⟨b', hb'⟩ := exists_succAbove_preimage j b hjb.symm
  have hpred : a' = b' := h <| by
    dsimp [Function.comp]
    rw [ha', hb', hab]
  exact hne <| by
    have hsucc := congrArg j.succAbove hpred
    simpa [ha', hb'] using hsucc

private theorem addCommGrpCat_eqToHom_apply {A B : AddCommGrpCat} (h : A = B) (x : A) :
    (AddCommGrpCat.Hom.hom (eqToHom h)) x =
      cast (congrArg (fun Z : AddCommGrpCat ↦ ↥Z) h) x := by
  cases h
  rfl

private theorem cast_cechSection_eq (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) {p : ℕ}
    (f : (σ : Fin (p + 1) → ι) → F.obj (op (cechIntersection 𝒰 σ)))
    {σ τ : Fin (p + 1) → ι} (h : σ = τ) :
    cast
        (congrArg
          (fun Z : AddCommGrpCat.{max u v} ↦ ↥Z)
          (congrArg (fun ν ↦ F.obj (op (cechIntersection 𝒰 ν))) h))
        (f σ) =
      f τ := by
  cases h
  rfl

-- Proof sketch: the usual Čech differential preserves vanishing on repeated indices and the sign
-- rule for permuting indices, so it restricts to the alternating subgroup.

-- Proof sketch: the restricted differential is induced from the additive ordinary Čech
-- differential, hence remains additive on the alternating subgroup.

-- Proof sketch: the restricted differential squares to zero because it is obtained by restricting
-- the ordinary Čech differential, which already satisfies `d ∘ d = 0`.

-- Proof sketch: the inclusion is compatible with differentials because the alternating complex was
-- defined by restricting the ordinary Čech differential.

-- Proof sketch: a morphism of presheaves acts componentwise on each Čech tuple, so it preserves
-- both vanishing on repeated indices and the signed permutation relation.
/-- Componentwise application of a presheaf morphism preserves alternating Čech cochains. -/
theorem IsAlternatingCechCochain.map (𝒰 : ι → Opens X)
    {F G : X.Presheaf AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ)
    {s : cechTerm 𝒰 F p} (hs : IsAlternatingCechCochain 𝒰 F p s) :
    IsAlternatingCechCochain 𝒰 G p
      (fun σ ↦ α.app (op (cechIntersection 𝒰 σ)) (s σ)) := by
  constructor
  · -- Vanishing on repeated tuples is preserved because each component map sends zero to zero.
    intro σ hσ
    simp [hs.eq_zero_of_not_injective hσ]
  · -- The signed permutation relation is preserved by naturality of the presheaf morphism.
    intro σ τ
    have hnat :
        G.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op
            (α.app (op (cechIntersection 𝒰 (σ ∘ τ))) (s (σ ∘ τ))) =
          α.app (op (cechIntersection 𝒰 σ))
            (F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (s (σ ∘ τ))) := by
      simpa using
        congrArg (fun k ↦ k (s (σ ∘ τ)))
          ((α.naturality (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op).symm)
    calc
      G.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op
          (α.app (op (cechIntersection 𝒰 (σ ∘ τ))) (s (σ ∘ τ))) =
        α.app (op (cechIntersection 𝒰 σ))
          (F.map (eqToHom (cechIntersection_comp_perm 𝒰 σ τ).symm).op (s (σ ∘ τ))) := hnat
      _ = α.app (op (cechIntersection 𝒰 σ)) ((Equiv.Perm.sign τ) • s σ) := by
        rw [hs.perm σ τ]
      _ = (Equiv.Perm.sign τ) • α.app (op (cechIntersection 𝒰 σ)) (s σ) := by
        simp

/-- The underlying function induced in degree `p` by a morphism of presheaves on alternating
Čech cochains. -/
def alternatingCechTermMapToFun (𝒰 : ι → Opens X)
    {F G : X.Presheaf AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ) :
    alternatingCechTerm 𝒰 F p → alternatingCechTerm 𝒰 G p :=
  fun s ↦
    ⟨fun σ ↦ α.app (op (cechIntersection 𝒰 σ)) (s.1 σ),
      IsAlternatingCechCochain.map 𝒰 α p s.2⟩

-- Proof sketch: the component maps `α.app _` are additive, and the alternating term map is
-- defined by applying them pointwise.
/-- The degreewise map induced on alternating Čech cochains by a presheaf morphism is additive. -/
theorem alternatingCechTermMapToFun_map_add (𝒰 : ι → Opens X)
    {F G : X.Presheaf AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ)
    (s t : alternatingCechTerm 𝒰 F p) :
    alternatingCechTermMapToFun 𝒰 α p (s + t) =
      alternatingCechTermMapToFun 𝒰 α p s +
        alternatingCechTermMapToFun 𝒰 α p t := by
  -- Equality in the alternating subgroup is checked pointwise.
  apply Subtype.ext
  ext σ
  change α.app (op (cechIntersection 𝒰 σ)) ((s.1 + t.1) σ) =
      α.app (op (cechIntersection 𝒰 σ)) (s.1 σ) +
        α.app (op (cechIntersection 𝒰 σ)) (t.1 σ)
  simp

/-- The degree-`p` map on alternating Čech terms induced by a morphism of presheaves. -/
abbrev alternatingCechTermMap (𝒰 : ι → Opens X)
    {F G : X.Presheaf AddCommGrpCat.{max u v}} (α : F ⟶ G) (p : ℕ) :
    alternatingCechTerm 𝒰 F p ⟶ alternatingCechTerm 𝒰 G p :=
  AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (alternatingCechTermMapToFun 𝒰 α p)
      (alternatingCechTermMapToFun_map_add 𝒰 α p))

-- Proof sketch: both sides are the ordinary Čech differential followed by componentwise
-- application of `α`, so naturality of the ordinary differential gives the equality.

