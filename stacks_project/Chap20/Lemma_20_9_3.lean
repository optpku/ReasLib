/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Opens.Instances

@[expose] public section

open CategoryTheory Opposite TopCat.Presheaf TopologicalSpace HomologicalComplex
open CategoryTheory.Limits
open CategoryTheory.Limits.CompleteLattice
open scoped BigOperators ZeroObject

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v}

/- Domain-style sampling for Lemma 20.9.3:
- primary domain: Čech complexes and their degree-zero augmentations for abelian presheaves on an
  indexed family of opens;
- sampled owner API:
  `CategoryTheory.cechComplexFunctor`,
  `TopCat.Presheaf.cechComplex`,
  `AlgebraicTopology.alternatingCofaceMapComplex`,
  `CochainComplex.fromSingle₀AsComplex`,
  `CochainComplex.fromSingle₀Equiv`;
- `source-facing`: the tuplewise Čech terms, restriction maps, augmentation, and the contractible
  extended Čech complex when one cover member is `U`;
- `core/canonical`: `CategoryTheory.cechComplexFunctor 𝒰`;
- `bridge/view`: the explicit tuplewise `cechTerm` / `cechDifferential` formulas and the
  degree-zero augmentation map written in those coordinates, with the source-facing owner
  `cechComplex 𝒰 F` reusing the canonical `cechComplexFunctor 𝒰`.

Primitive data is only the indexed family `𝒰`, the presheaf `F`, and the open `U` together with a
cover equality identifying `U` and `iSup 𝒰`. The ordinary Čech complex itself is not primitive
public data here: it is the canonical owner `cechComplexFunctor`, while the tuplewise coordinates
remain only as the bridge API used by the later ordered/alternating comparison files.
-/

/-- The intersection of the members of an indexed tuple in an open family `𝒰`. -/
abbrev cechIntersection (𝒰 : ι → Opens X) {n : ℕ} (σ : Fin n → ι) : Opens X :=
  ⨅ a, 𝒰 (σ a)

-- Proof sketch: the intersection over all entries of `σ` is contained in the intersection obtained
-- after omitting one entry, because the latter imposes fewer membership conditions.
/-- Omitting one index enlarges the corresponding intersection of cover members. -/
theorem cechIntersection_le_succAbove (𝒰 : ι → Opens X) {n : ℕ}
    (σ : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    cechIntersection 𝒰 σ ≤
      cechIntersection 𝒰 (σ ∘ j.succAboveEmb) := by
  refine le_iInf fun i ↦ ?_
  simpa [cechIntersection] using
    (iInf_le (fun a : Fin (n + 1) ↦ 𝒰 (σ a)) (j.succAboveEmb i))

/-- The degree `p` term of the Čech complex of a presheaf `F` with respect to a family `𝒰`. -/
abbrev cechTerm (𝒰 : ι → Opens X) (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    AddCommGrpCat.{max u v} :=
  AddCommGrpCat.of
    (∀ σ : Fin (p + 1) → ι, F.obj (op (cechIntersection 𝒰 σ)))

/-- The evaluation morphism from the tuplewise Čech term to one chosen Čech intersection factor. -/
noncomputable def cechTermEval (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (σ : Fin (p + 1) → ι) :
    cechTerm 𝒰 F p ⟶ F.obj (op (cechIntersection 𝒰 σ)) :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦ s σ
      map_zero' := rfl
      map_add' := by
        intro x y
        rfl }

@[simp] theorem cechTermEval_apply (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (σ : Fin (p + 1) → ι)
    (s : cechTerm 𝒰 F p) :
    cechTermEval 𝒰 F p σ s = s σ :=
  rfl

/-- The canonical product comparison between the owner degree of the Čech complex and the
tuplewise function model used for explicit Čech cochains. -/
noncomputable def cechTermProductIso (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    (∏ᶜ fun σ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 σ))) ≅ cechTerm 𝒰 F p where
  hom :=
    AddCommGrpCat.ofHom
      { toFun := fun x σ ↦
          (Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) x
        map_zero' := by
          funext σ
          change (Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) 0 = 0
          exact map_zero _
        map_add' := by
          intro x y
          funext σ
          change (Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) (x + y) =
            (Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) x +
              (Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) y
          exact map_add _ _ _ }
  inv :=
    Pi.lift (fun σ : Fin (p + 1) → ι ↦ cechTermEval 𝒰 F p σ)
  hom_inv_id := by
    apply Pi.hom_ext
    intro σ
    rw [Category.assoc, Pi.lift_π]
    ext x
    rfl
  inv_hom_id := by
    ext x σ
    change ((Pi.lift (fun τ : Fin (p + 1) → ι ↦ cechTermEval 𝒰 F p τ) ≫
        Pi.π (fun τ : Fin (p + 1) → ι ↦ F.obj (op (cechIntersection 𝒰 τ))) σ) x) = x σ
    rw [Pi.lift_π]
    rfl

/-- The restriction map associated to omitting one index from a Čech multi-index. -/
abbrev cechRestriction (𝒰 : ι → Opens X) (F : X.Presheaf AddCommGrpCat.{max u v}) {n : ℕ}
    (σ : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    F.obj (op (cechIntersection 𝒰 (σ ∘ j.succAboveEmb))) ⟶
      F.obj (op (cechIntersection 𝒰 σ)) :=
  F.map (homOfLE (cechIntersection_le_succAbove 𝒰 σ j)).op

/-- The underlying function of the degree-`p` Čech differential. -/
def cechDifferentialToFun (𝒰 : ι → Opens X) (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    cechTerm 𝒰 F p → cechTerm 𝒰 F (p + 1) :=
  fun s ↦
    fun σ : Fin (p + 2) → ι ↦
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
        cechRestriction 𝒰 F σ j (s (σ ∘ j.succAboveEmb))

-- Proof sketch: each restriction map is additive, finite sums preserve addition, and the scalar
-- coefficients `(-1)^j` distribute over addition in every section group.
/-- The Čech differential is additive on cochains. -/
theorem cechDifferentialToFun_map_add (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ)
    (s t : cechTerm 𝒰 F p) :
    cechDifferentialToFun 𝒰 F p (s + t) =
      cechDifferentialToFun 𝒰 F p s + cechDifferentialToFun 𝒰 F p t := by
  funext σ
  let A : Fin (p + 2) → F.obj (op (cechIntersection 𝒰 σ)) :=
    fun j ↦
      (-1 : ℤ) ^ (j : ℕ) • cechRestriction 𝒰 F σ j (s (σ ∘ j.succAboveEmb))
  let B : Fin (p + 2) → F.obj (op (cechIntersection 𝒰 σ)) :=
    fun j ↦
      (-1 : ℤ) ^ (j : ℕ) • cechRestriction 𝒰 F σ j (t (σ ∘ j.succAboveEmb))
  let C : Fin (p + 2) → F.obj (op (cechIntersection 𝒰 σ)) :=
    fun j ↦ A j + B j
  let D : Fin (p + 2) → F.obj (op (cechIntersection 𝒰 σ)) :=
    fun j ↦
      (-1 : ℤ) ^ (j : ℕ) •
        cechRestriction 𝒰 F σ j ((s + t) (σ ∘ j.succAboveEmb))
  change
    ∑ j : Fin (p + 2), D j =
      (∑ j : Fin (p + 2), A j) + (∑ j : Fin (p + 2), B j)
  calc
    ∑ j : Fin (p + 2), D j = ∑ j : Fin (p + 2), C j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        simp [D, C, A, B, Pi.add_apply, map_add, smul_add]
    _ = (∑ j : Fin (p + 2), A j) + (∑ j : Fin (p + 2), B j) := by
        change ∑ j : Fin (p + 2), (A j + B j) =
          (∑ j : Fin (p + 2), A j) + ∑ j : Fin (p + 2), B j
        exact Finset.sum_add_distrib

/-- The degree-`p` differential in the Čech complex of `F` for the family `𝒰`. -/
abbrev cechDifferential (𝒰 : ι → Opens X) (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) :
    cechTerm 𝒰 F p ⟶ cechTerm 𝒰 F (p + 1) :=
  AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (cechDifferentialToFun 𝒰 F p)
      (cechDifferentialToFun_map_add 𝒰 F p))

@[simp] theorem cechDifferential_apply (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (p : ℕ) (s : cechTerm 𝒰 F p) :
    cechDifferential 𝒰 F p s = cechDifferentialToFun 𝒰 F p s :=
  rfl

/-- Helper for Lemma 20.9.3: applying `eqToHom` in `AddCommGrpCat` is ordinary casting on the
underlying section type. -/
private theorem addCommGrpCat_eqToHom_apply {A B : AddCommGrpCat} (h : A = B) (x : A) :
    (AddCommGrpCat.Hom.hom (eqToHom h)) x =
      cast (congrArg (fun Z : AddCommGrpCat ↦ ↥Z) h) x := by
  cases h
  rfl

/-- Helper for Lemma 20.9.3: transporting a Čech cochain component along an equality of tuples
simply rewrites the tuple index. -/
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

-- Proof sketch: every member `𝒰 i` of the family lies below `iSup 𝒰`; rewriting along the cover
-- equality gives the desired inclusion `𝒰 i ≤ U`.
/-- Any member of a cover `U = iSup 𝒰` is contained in `U`. -/
theorem openFamily_le_of_iSup_eq (U : Opens X) (𝒰 : ι → Opens X) (hcover : U = iSup 𝒰)
    (i : ι) :
    𝒰 i ≤ U := by
  simpa [hcover] using (le_iSup 𝒰 i)

-- Proof sketch: each intersection term is contained in each participating cover member, and hence
-- in `U` after rewriting along the cover equality.
/-- Every nonempty Čech intersection of a cover `U = iSup 𝒰` is itself contained in `U`. -/
theorem cechIntersection_le_of_iSup_eq (U : Opens X) (𝒰 : ι → Opens X) (hcover : U = iSup 𝒰)
    {n : ℕ} (σ : Fin (n + 1) → ι) :
    cechIntersection 𝒰 σ ≤ U := by
  calc
    cechIntersection 𝒰 σ ≤ 𝒰 (σ 0) := by
      simpa [cechIntersection] using
        (iInf_le (fun a : Fin (n + 1) ↦ 𝒰 (σ a)) 0)
    _ ≤ U := openFamily_le_of_iSup_eq U 𝒰 hcover (σ 0)

/-- Helper for Lemma 20.9.3: inserting a cover member equal to `U` at the front of a Čech tuple
does not change the corresponding intersection. -/
theorem cechIntersection_cons_eq_of_eq_at (U : Opens X) (𝒰 : ι → Opens X)
    (hcover : U = iSup 𝒰) (i : ι) (hi : 𝒰 i = U) {p : ℕ} (σ : Fin (p + 1) → ι) :
    cechIntersection 𝒰 (Fin.cons i σ) = cechIntersection 𝒰 σ := by
  refine le_antisymm ?_ ?_
  · -- Forgetting the front entry is exactly the successor-embedding monotonicity of intersections.
    simpa using cechIntersection_le_succAbove 𝒰 (Fin.cons i σ) 0
  · -- The tail intersection already lies in `U`, so it satisfies the extra front constraint too.
    refine le_iInf fun a ↦ ?_
    refine Fin.cases ?_ ?_ a
    · simpa [hi] using cechIntersection_le_of_iSup_eq U 𝒰 hcover σ
    · intro b
      simpa [cechIntersection] using (iInf_le (fun c : Fin (p + 1) ↦ 𝒰 (σ c)) b)

/-- The underlying function of the canonical augmentation from `F(U)` to degree `0` Čech cochains. -/
def cechAugmentationToFun (U : Opens X) (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (hcover : U = iSup 𝒰) :
    F.obj (op U) → cechTerm 𝒰 F 0 :=
  fun s ↦
    fun σ : Fin 1 → ι ↦
      F.map (homOfLE (cechIntersection_le_of_iSup_eq U 𝒰 hcover σ)).op s

@[simp] theorem cechAugmentationToFun_apply (U : Opens X) (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (hcover : U = iSup 𝒰)
    (s : F.obj (op U)) (σ : Fin 1 → ι) :
    cechAugmentationToFun U 𝒰 F hcover s σ =
      F.map (homOfLE (cechIntersection_le_of_iSup_eq U 𝒰 hcover σ)).op s :=
  rfl

-- Proof sketch: each component of the augmentation is a restriction morphism of abelian groups,
-- hence additive; the whole map is additive because it is defined componentwise.
/-- The canonical degree-zero Čech augmentation is additive. -/
theorem cechAugmentationToFun_map_add (U : Opens X) (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) (hcover : U = iSup 𝒰)
    (s t : F.obj (op U)) :
    cechAugmentationToFun U 𝒰 F hcover (s + t) =
      cechAugmentationToFun U 𝒰 F hcover s + cechAugmentationToFun U 𝒰 F hcover t := by
  funext σ
  simp [cechAugmentationToFun, map_add]

/-- Helper for Lemma 20.9.3: the one-term Čech intersection at a chosen cover member `i` with
`𝒰 i = U` is exactly `U`. -/
private theorem cechIntersection_single_eq_of_eq_at (U : Opens X) (𝒰 : ι → Opens X)
    (i : ι) (hi : 𝒰 i = U) :
    cechIntersection 𝒰 (fun _ : Fin 1 ↦ i) = U := by
  -- Proof comment: a singleton infimum in `Opens X` is just the chosen open itself.
  simpa [cechIntersection, hi]

-- Proof sketch: expanding the degree-zero differential shows that each component is the
-- alternating sum of two identical restrictions from `F(U)` to a double intersection, so the two
-- terms cancel.

/-- Helper for Lemma 20.9.3: a contracting homotopy of the identity packages directly into a
homotopy equivalence with the zero complex. -/
private theorem homotopyEquivalences_zero_of_contractingHomotopy
    {C : CochainComplex AddCommGrpCat.{max u v} ℕ}
    (h : Homotopy (𝟙 C) 0) :
    homotopyEquivalences AddCommGrpCat.{max u v} (ComplexShape.up ℕ) (0 : C ⟶ 0) := by
  -- The zero maps give both directions, and the contracting homotopy supplies the nontrivial
  -- identity-side witness.
  exact ⟨{
    hom := 0
    inv := 0
    homotopyHomInvId := h.symm
    homotopyInvHomId := Homotopy.ofEq (by simp)
  }, rfl⟩

-- Proof sketch: choose the index `i` with `𝒰 i = U`, define the contracting homotopy by inserting
-- `i` at the front of every multi-index, and check componentwise that `dh + hd = 𝟙`.

-- Proof sketch: choose an index `i` with `𝒰 i = U` and apply the explicit contracting-homotopy
-- construction from the indexed version of the lemma.

