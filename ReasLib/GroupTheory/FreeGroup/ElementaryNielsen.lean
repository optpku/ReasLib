/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Algebra.Group.End
public import ReasLib.GroupTheory.Nielsen
public import ReasLib.GroupTheory.FreeGroup.NielsenBasis
import all ReasLib.GroupTheory.FreeGroup.Nielsen

import all ReasLib.GroupTheory.Nielsen
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Elementary Nielsen automorphisms

Relative to a chosen free basis, an elementary Nielsen automorphism inverts
one basis element or multiplies it on the right by a different basis element,
fixing the remaining elements. These operations generate the automorphism
group when the basis is finite. The module realizes signed permutations and
finite sequences of Nielsen moves by these generators.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

universe u v

noncomputable section

public section

variable {F : Type u} [Group F] {X : Type v}

namespace FreeGroupBasis

/-- The `(T1)` inversion automorphism relative to `basis`. -/
private def invertElementaryNielsenEndomorphism
    (basis : FreeGroupBasis X F) (x : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then (basis x)⁻¹ else basis z

@[simp] private theorem invertElementaryNielsenEndomorphism_apply_self
    (basis : FreeGroupBasis X F) (x : X) :
    invertElementaryNielsenEndomorphism basis x (basis x) = (basis x)⁻¹ := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [invertElementaryNielsenEndomorphism]

@[simp] private theorem invertElementaryNielsenEndomorphism_apply_of_ne
    (basis : FreeGroupBasis X F) {x z : X} (hz : z ≠ x) :
    invertElementaryNielsenEndomorphism basis x (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [invertElementaryNielsenEndomorphism, hz]

/-- The `(T1)` inversion automorphism relative to `basis`. -/
def elementaryNielsenInversion
    (basis : FreeGroupBasis X F) (x : X) : MulAut F :=
  MonoidHom.toMulEquiv
    (invertElementaryNielsenEndomorphism basis x)
    (invertElementaryNielsenEndomorphism basis x)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst hz
        simp
      · simp [MonoidHom.comp_apply, hz])
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst hz
        simp
      · simp [MonoidHom.comp_apply, hz])

/-- The inversion automorphism sends the chosen basis element `basis x` to its inverse. -/
@[simp] theorem elementaryNielsenInversion_apply_self
    (basis : FreeGroupBasis X F) (x : X) :
    elementaryNielsenInversion basis x (basis x) = (basis x)⁻¹ := by
  simp [elementaryNielsenInversion]

/-- The inversion automorphism fixes every basis element other than `basis x`. -/
@[simp] theorem elementaryNielsenInversion_apply_of_ne
    (basis : FreeGroupBasis X F) {x z : X} (hz : z ≠ x) :
    elementaryNielsenInversion basis x (basis z) = basis z := by
  simp [elementaryNielsenInversion, hz]

/-- The `(T2)` transvection endomorphism relative to `basis`. -/
private def multiplyElementaryNielsenEndomorphism
    (basis : FreeGroupBasis X F) (x y : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then basis x * basis y else basis z

/-- The inverse endomorphism for the `(T2)` transvection relative to `basis`. -/
private def multiplyElementaryNielsenEndomorphismInv
    (basis : FreeGroupBasis X F) (x y : X) : F →* F :=
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  basis.lift fun z ↦ if z = x then basis x * (basis y)⁻¹ else basis z

@[simp] private theorem multiplyElementaryNielsenEndomorphism_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) :
    multiplyElementaryNielsenEndomorphism basis x y (basis x) = basis x * basis y := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphism]

@[simp] private theorem multiplyElementaryNielsenEndomorphism_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) {z : X} (hz : z ≠ x) :
    multiplyElementaryNielsenEndomorphism basis x y (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphism, hz]

@[simp] private theorem multiplyElementaryNielsenEndomorphismInv_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) :
    multiplyElementaryNielsenEndomorphismInv basis x y (basis x) =
      basis x * (basis y)⁻¹ := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphismInv]

@[simp] private theorem multiplyElementaryNielsenEndomorphismInv_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) {z : X} (hz : z ≠ x) :
    multiplyElementaryNielsenEndomorphismInv basis x y (basis z) = basis z := by
  -- Local instance justification (noncanonical choice): basis lifts require a decidable equality for the finite case split.
  letI : DecidableEq X := Classical.decEq X
  simp [multiplyElementaryNielsenEndomorphismInv, hz]

/-- The `(T2)` transvection automorphism relative to `basis`. -/
def elementaryNielsenTransvection
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) : MulAut F :=
  MonoidHom.toMulEquiv
    (multiplyElementaryNielsenEndomorphism basis x y)
    (multiplyElementaryNielsenEndomorphismInv basis x y)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        rw [MonoidHom.comp_apply, multiplyElementaryNielsenEndomorphism_apply_fst, map_mul,
          multiplyElementaryNielsenEndomorphismInv_apply_fst,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hxy.symm]
        simp
      · rw [MonoidHom.comp_apply,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hz,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hz]
        simp)
    (by
      apply basis.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        rw [MonoidHom.comp_apply, multiplyElementaryNielsenEndomorphismInv_apply_fst, map_mul,
          map_inv, multiplyElementaryNielsenEndomorphism_apply_fst,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hxy.symm]
        simp
      · rw [MonoidHom.comp_apply,
          multiplyElementaryNielsenEndomorphismInv_apply_of_ne basis x y hz,
          multiplyElementaryNielsenEndomorphism_apply_of_ne basis x y hz]
        simp)

/-- The transvection sends the moved basis element to its product with the companion basis
element. -/
@[simp] theorem elementaryNielsenTransvection_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    elementaryNielsenTransvection basis x y hxy (basis x) = basis x * basis y := by
  simp [elementaryNielsenTransvection]

/-- The transvection fixes every basis element other than the moved one. -/
@[simp] theorem elementaryNielsenTransvection_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) {z : X} (hz : z ≠ x) :
    elementaryNielsenTransvection basis x y hxy (basis z) = basis z := by
  simp [elementaryNielsenTransvection, hz]

/-- The inverse transvection sends the moved basis element to its product with the inverse of the
companion basis element. -/
@[simp] theorem elementaryNielsenTransvection_inv_apply_fst
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    (elementaryNielsenTransvection basis x y hxy)⁻¹ (basis x) =
      basis x * (basis y)⁻¹ := by
  simp [elementaryNielsenTransvection]

/-- The inverse transvection fixes every basis element other than the moved one. -/
@[simp] theorem elementaryNielsenTransvection_inv_apply_of_ne
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) {z : X} (hz : z ≠ x) :
    (elementaryNielsenTransvection basis x y hxy)⁻¹ (basis z) = basis z := by
  simp [elementaryNielsenTransvection, hz]

/-- The subgroup `Aut_f(F)` generated by the elementary Nielsen automorphisms relative to the
chosen basis `basis`. -/
def elementaryNielsenAutomorphismSubgroup (basis : FreeGroupBasis X F) : Subgroup (MulAut F) :=
  Subgroup.closure
    (Set.range (basis.elementaryNielsenInversion) ∪
      Set.range fun xy : {p : X × X // p.1 ≠ p.2} ↦
        basis.elementaryNielsenTransvection xy.1.1 xy.1.2 xy.2)

/-- Each inversion generator belongs to the elementary Nielsen automorphism subgroup. -/
theorem elementaryNielsenInversion_mem_subgroup
    (basis : FreeGroupBasis X F) (x : X) :
    basis.elementaryNielsenInversion x ∈ basis.elementaryNielsenAutomorphismSubgroup := by
  exact Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

/-- Each transvection generator belongs to the elementary Nielsen automorphism subgroup. -/
theorem elementaryNielsenTransvection_mem_subgroup
    (basis : FreeGroupBasis X F) (x y : X) (hxy : x ≠ y) :
    basis.elementaryNielsenTransvection x y hxy ∈ basis.elementaryNielsenAutomorphismSubgroup := by
  exact Subgroup.subset_closure (Or.inr ⟨⟨(x, y), hxy⟩, rfl⟩)

/-- Swapping two basis elements is a product of elementary Nielsen automorphisms. -/
theorem exists_elementaryNielsenAutomorphism_swap
    (basis : FreeGroupBasis X F) [DecidableEq X] {i j : X} (hij : i ≠ j) :
    ∃ α ∈ basis.elementaryNielsenAutomorphismSubgroup,
      ∀ k, α (basis k) = basis (Equiv.swap i j k) := by
  let I := basis.elementaryNielsenInversion i
  let J := basis.elementaryNielsenInversion j
  let T := basis.elementaryNielsenTransvection i j hij
  let S := basis.elementaryNielsenTransvection j i hij.symm
  let K := basis.elementaryNielsenAutomorphismSubgroup
  have hI : I ∈ K := basis.elementaryNielsenInversion_mem_subgroup i
  have hJ : J ∈ K := basis.elementaryNielsenInversion_mem_subgroup j
  have hT : T ∈ K := basis.elementaryNielsenTransvection_mem_subgroup i j hij
  have hS : S ∈ K := basis.elementaryNielsenTransvection_mem_subgroup j i hij.symm
  refine ⟨I * J * T * I * S * T⁻¹,
    K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hI hJ) hT) hI) hS)
      (K.inv_mem hT), ?_⟩
  intro k
  rcases eq_or_ne k i with rfl | hki
  · simp [I, J, T, S, MulAut.mul_apply, - MulAut.inv_apply, hij, hij.symm, mul_assoc]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [I, J, T, S, MulAut.mul_apply, - MulAut.inv_apply, hij, hij.symm, mul_assoc]
    · simp [I, J, T, S, MulAut.mul_apply, - MulAut.inv_apply, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Every permutation of a finite free basis is realized by elementary Nielsen automorphisms. -/
theorem exists_elementaryNielsenAutomorphism_perm
    (basis : FreeGroupBasis X F) [Finite X] (σ : Equiv.Perm X) :
    ∃ α ∈ basis.elementaryNielsenAutomorphismSubgroup, ∀ i, α (basis i) = basis (σ i) := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨α, hα, hσ⟩ := ih
    obtain ⟨β, hβ, hswap⟩ := basis.exists_elementaryNielsenAutomorphism_swap hij
    exact ⟨β * α, Subgroup.mul_mem _ hβ hα, fun k ↦ by
      rw [MulAut.mul_apply, hσ, hswap]
      rfl⟩

private theorem exists_basis_inversions (basis : FreeGroupBasis X F) [DecidableEq X]
    (s : Finset X) :
    ∃ ρ ∈ basis.elementaryNielsenAutomorphismSubgroup,
      ∀ i, ρ (basis i) = if i ∈ s then (basis i)⁻¹ else basis i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | insert x s hx ih =>
    obtain ⟨ρ, hρ, he⟩ := ih
    refine ⟨ρ * basis.elementaryNielsenInversion x,
      Subgroup.mul_mem _ hρ (basis.elementaryNielsenInversion_mem_subgroup x), ?_⟩
    intro i
    by_cases hi : i = x
    · subst i
      simp [MulAut.mul_apply, he, hx]
    · simp [MulAut.mul_apply, he, hi]

/-- A signed permutation of a finite basis belongs to the elementary Nielsen subgroup. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_of_signed_perm
    (basis : FreeGroupBasis X F) [Finite X] (α : MulAut F) (σ : Equiv.Perm X)
    (h : ∀ i, α (basis i) = basis (σ i) ∨ α (basis i) = (basis (σ i))⁻¹) :
    α ∈ basis.elementaryNielsenAutomorphismSubgroup := by
  classical
  letI := Fintype.ofFinite X
  let s := Finset.univ.filter fun i ↦ α (basis i) ≠ basis (σ i)
  obtain ⟨ρ, hρ, hsign⟩ := exists_basis_inversions basis s
  obtain ⟨π, hπ, hperm⟩ := basis.exists_elementaryNielsenAutomorphism_perm σ
  have he : π * ρ = α := by
    apply MulEquiv.toMonoidHom_injective
    apply basis.ext_hom
    intro i
    change (π * ρ) (basis i) = α (basis i)
    rw [MulAut.mul_apply, hsign]
    by_cases hi : α (basis i) = basis (σ i)
    · have hn : i ∉ s := by simp [s, hi]
      rw [ite_eq_right hn, hperm, hi]
    · have hm : i ∈ s := by simp [s, hi]
      rw [ite_eq_left hm, map_inv, hperm, (h i).resolve_left hi]
  exact he ▸ Subgroup.mul_mem _ hπ hρ

open scoped Pointwise Symmetrization in
/-- An automorphism whose basis image is Nielsen-reduced is elementary. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_of_isNReduced
    [Finite X] [DecidableEq X] (α : MulAut (FreeGroup X))
    (h : FreeGroup.IsNReduced (Set.range (fun i : X ↦ α (FreeGroup.of i)))) :
    α ∈ (FreeGroupBasis.ofFreeGroup X).elementaryNielsenAutomorphismSubgroup := by
  classical
  let b := FreeGroupBasis.ofFreeGroup X
  let U := Set.range (fun i : X ↦ α (FreeGroup.of i))
  have hs : (Set.range b)^{±1} = U^{±1} :=
    FreeGroup.generator_symmetrization_eq_of_isFreeGroupBasis U h
      ((b.map α).isFreeGroupBasis_range)
  have signed (i : X) : ∃ j, α (FreeGroup.of i) = FreeGroup.of j ∨
      α (FreeGroup.of i) = (FreeGroup.of j)⁻¹ := by
    have hi : α (FreeGroup.of i) ∈ U^{±1} := Or.inl ⟨i, rfl⟩
    rw [← hs] at hi
    rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j, Or.inl hj.symm⟩
    · exact ⟨j, Or.inr (by simpa [b] using (congrArg Inv.inv hj).symm)⟩
  choose f hf using signed
  have letter (i : X) : (α (FreeGroup.of i)).toWord.map Prod.fst = [f i] := by
    rcases hf i with hi | hi <;> simp [hi, FreeGroup.invRev]
  have hsurj : Function.Surjective f := by
    intro j
    have hj : FreeGroup.of j ∈ (Set.range b)^{±1} := Or.inl ⟨j, rfl⟩
    rw [hs] at hj
    rcases hj with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, by simpa [hi, FreeGroup.toWord_of] using (letter i).symm⟩
    · exact ⟨i, by simpa [hi, FreeGroup.toWord_inv, FreeGroup.invRev] using (letter i).symm⟩
  let σ : Equiv.Perm X := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact b.mem_elementaryNielsenAutomorphismSubgroup_of_signed_perm α σ hf

/-- A sequence of Nielsen moves starting from a finite free basis can be realized by
an elementary Nielsen automorphism. A deletion is impossible along such a sequence. -/
theorem exists_elementaryNielsenAutomorphism_of_nielsen_transforms_to
    {n : ℕ} (basis : FreeGroupBasis (Fin n) F) {V : List F}
    (h : nielsen_transforms_to (List.ofFn basis) V) :
    ∃ α ∈ basis.elementaryNielsenAutomorphismSubgroup, V = List.ofFn (α ∘ basis) := by
  induction h with
  | refl => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | tail _ hstep ih =>
    obtain ⟨α, hα, rfl⟩ := ih
    rcases hstep with hinv | hmul | hdel
    · obtain ⟨i, hi, rfl⟩ := hinv
      let j : Fin n := ⟨i, by simpa using hi⟩
      let β := basis.elementaryNielsenInversion j
      refine ⟨α * β, Subgroup.mul_mem _ hα (basis.elementaryNielsenInversion_mem_subgroup j), ?_⟩
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        by_cases he : k = i
        · subst k
          simp [j, β, Function.comp_def]
        · have hne : (⟨k, by simpa using hk'⟩ : Fin n) ≠ j :=
            fun h ↦ he (congrArg Fin.val h)
          simp [List.getElem_set_of_ne (Ne.symm he), β, Function.comp_def, hne]
    · obtain ⟨i, j, hi, hj, hij, rfl⟩ := hmul
      let x : Fin n := ⟨i, by simpa using hi⟩
      let y : Fin n := ⟨j, by simpa using hj⟩
      have hxy : x ≠ y := fun h ↦ hij (congrArg Fin.val h)
      let β := basis.elementaryNielsenTransvection x y hxy
      refine ⟨α * β, Subgroup.mul_mem _
        hα (basis.elementaryNielsenTransvection_mem_subgroup x y hxy), ?_⟩
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        by_cases he : k = i
        · subst k
          simp [x, y, β, Function.comp_def]
        · have hne : (⟨k, by simpa using hk'⟩ : Fin n) ≠ x :=
            fun h ↦ he (congrArg Fin.val h)
          simp [List.getElem_set_of_ne (Ne.symm he), β, Function.comp_def, hne]
    · obtain ⟨i, hi, hone, _⟩ := hdel
      let j : Fin n := ⟨i, by simpa using hi⟩
      have hbase : basis j ≠ 1 := by
        intro hj
        have hh := congrArg basis.repr hj
        simp at hh
      exact (hbase (α.map_eq_one_iff.mp (by simpa [j, Function.comp_def] using hone))).elim

private theorem map_nielsen_transforms_to {G H : Type*} [Group G] [Group H]
    (f : G →* H) {U V : List G} (h : nielsen_transforms_to U V) :
    nielsen_transforms_to (U.map f) (V.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    apply ih.tail
    rcases hstep with ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hij, rfl⟩ | ⟨i, hi, he, rfl⟩
    · exact Or.inl ⟨i, by simpa using hi, by simp [List.map_set]⟩
    · exact Or.inr (Or.inl ⟨i, j, by simpa using hi, by simpa using hj, hij,
        by simp [List.map_set]⟩)
    · exact Or.inr (Or.inr ⟨i, by simpa using hi, by simpa using congrArg f he,
        by simp [List.eraseIdx_map]⟩)

/-- A Nielsen reduction of an automorphism's basis image suffices to express it using
elementary Nielsen automorphisms. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_of_reduction
    {n : ℕ} (α : MulAut (FreeGroup (Fin n))) {V : List (FreeGroup (Fin n))}
    (h : nielsen_transforms_to (List.ofFn fun i ↦ α (FreeGroup.of i)) V)
    (hV : FreeGroup.IsNReduced (Set.range V.get)) :
    α ∈ (FreeGroupBasis.ofFreeGroup (Fin n)).elementaryNielsenAutomorphismSubgroup := by
  let b := FreeGroupBasis.ofFreeGroup (Fin n)
  have hmap : nielsen_transforms_to (List.ofFn b) (V.map α.symm) := by
    change nielsen_transforms_to (List.ofFn fun i ↦ FreeGroup.of i) (V.map α.symm)
    simpa [List.map_ofFn, Function.comp_def] using
      map_nielsen_transforms_to α.symm.toMonoidHom h
  obtain ⟨γ, hγ, he⟩ := b.exists_elementaryNielsenAutomorphism_of_nielsen_transforms_to hmap
  have hlist : V = List.ofFn (fun i ↦ (α * γ) (FreeGroup.of i)) := by
    have he' := congrArg (List.map α) he
    simpa [List.map_map, List.map_ofFn, Function.comp_def, MulAut.mul_apply, b] using he'
  have hred : FreeGroup.IsNReduced (Set.range (fun i ↦ (α * γ) (FreeGroup.of i))) := by
    rw [hlist] at hV
    convert hV using 1
    ext y
    simp
  have hmem := mem_elementaryNielsenAutomorphismSubgroup_of_isNReduced (α * γ) hred
  exact (mul_inv_cancel_right α γ) ▸ Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ hγ)

/-- If each basis image in the rank-`n` free group admits Nielsen reduction,
the elementary Nielsen automorphisms generate its automorphism group. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_top_of_reduction
    (n : ℕ)
    (reduce : ∀ α : MulAut (FreeGroup (Fin n)), ∃ V,
      nielsen_transforms_to (List.ofFn fun i ↦ α (FreeGroup.of i)) V ∧
        FreeGroup.IsNReduced (Set.range V.get)) :
    (FreeGroupBasis.ofFreeGroup (Fin n)).elementaryNielsenAutomorphismSubgroup = ⊤ := by
  apply top_unique
  intro α _
  obtain ⟨V, hV, hred⟩ := reduce α
  exact mem_elementaryNielsenAutomorphismSubgroup_of_reduction α hV hred

/-- Initial inversions and transvections transport through a group isomorphism
that sends one indexed basis bijectively to another. -/
private theorem transport_elementary {Y G : Type*} [Group G]
    (b : FreeGroupBasis X F) (c : FreeGroupBasis Y G) (e : F ≃* G) (s : X ≃ Y)
    (he : ∀ i, e (b i) = c (s i)) {α : MulAut F}
    (hα : α ∈ b.elementaryNielsenAutomorphismSubgroup) :
    e.symm.trans (α.trans e) ∈ c.elementaryNielsenAutomorphismSubgroup := by
  let f : MulAut F →* MulAut G :=
    { toFun := fun β ↦ e.symm.trans (β.trans e)
      map_one' := by ext x; simp
      map_mul' := by intro β γ; ext x; simp [MulAut.mul_apply] }
  have hle : b.elementaryNielsenAutomorphismSubgroup ≤
      c.elementaryNielsenAutomorphismSubgroup.comap f := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i, rfl⟩ | ⟨⟨⟨i, j⟩, hij⟩, rfl⟩)
    · have hconj : f (b.elementaryNielsenInversion i) = c.elementaryNielsenInversion (s i) := by
        apply MulEquiv.toMonoidHom_injective
        apply c.ext_hom
        intro k
        obtain ⟨l, rfl⟩ := s.surjective k
        change e (b.elementaryNielsenInversion i (e.symm (c (s l)))) =
          c.elementaryNielsenInversion (s i) (c (s l))
        rw [← he l, MulEquiv.symm_apply_apply, he l]
        by_cases hl : l = i
        · subst l
          simp [he]
        · simp [hl, he]
      exact Subgroup.mem_comap.mpr (hconj.symm ▸ c.elementaryNielsenInversion_mem_subgroup (s i))
    · have hs : s i ≠ s j := fun h ↦ hij (s.injective h)
      have hconj : f (b.elementaryNielsenTransvection i j hij) =
          c.elementaryNielsenTransvection (s i) (s j) hs := by
        apply MulEquiv.toMonoidHom_injective
        apply c.ext_hom
        intro k
        obtain ⟨l, rfl⟩ := s.surjective k
        change e (b.elementaryNielsenTransvection i j hij (e.symm (c (s l)))) =
          c.elementaryNielsenTransvection (s i) (s j) hs (c (s l))
        rw [← he l, MulEquiv.symm_apply_apply, he l]
        by_cases hl : l = i
        · subst l
          simp [he]
        · simp [hl, he]
      exact Subgroup.mem_comap.mpr
        (hconj.symm ▸ c.elementaryNielsenTransvection_mem_subgroup (s i) (s j) hs)
  exact hle hα

/-- Elementary Nielsen automorphisms generate the entire automorphism group of
a free group on a finite basis. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_top
    (basis : FreeGroupBasis X F) [Finite X] :
    basis.elementaryNielsenAutomorphismSubgroup = ⊤ := by
  classical
  letI := Fintype.ofFinite X
  let s := Fintype.equivFin X
  let b := basis.reindex s
  let c := FreeGroupBasis.ofFreeGroup (Fin (Fintype.card X))
  have htop : c.elementaryNielsenAutomorphismSubgroup = ⊤ :=
    elementaryNielsenAutomorphismSubgroup_eq_top_of_reduction _
      fun α ↦ FreeGroup.IsNReduced.exists_nielsen_transform_to_n_reduced_of_finite _
  apply top_unique
  intro α _
  let β := b.repr.symm.trans (α.trans b.repr)
  have hβ : β ∈ c.elementaryNielsenAutomorphismSubgroup := by rw [htop]; trivial
  have hm := transport_elementary c basis b.repr.symm s.symm (fun i ↦ by
    change b i = basis (s.symm i)
    rfl) hβ
  have he : b.repr.trans (β.trans b.repr.symm) = α := by
    ext x
    simp [β]
  exact he ▸ hm

/-- Matching automorphisms on a finite basis suffices to generate the full automorphism group. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_top_of_finite
    (basis : FreeGroupBasis X F) [Finite X]
    (hmatch : ∀ α : MulAut F, ∃ β ∈ basis.elementaryNielsenAutomorphismSubgroup,
      ∀ i, β (basis i) = α (basis i)) :
    basis.elementaryNielsenAutomorphismSubgroup = ⊤ := by
  refine top_unique fun α _ ↦ ?_
  obtain ⟨β, hβ, heq⟩ := hmatch α
  exact (MulEquiv.toMonoidHom_injective (basis.ext_hom β.toMonoidHom α.toMonoidHom heq)) ▸ hβ


end FreeGroupBasis
