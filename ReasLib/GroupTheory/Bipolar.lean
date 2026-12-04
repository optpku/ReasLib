/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Tactic.DeriveFintype

/-!
# Bipolar structures on groups

A bipolar decomposition partitions a group into a subgroup and four sectors named by ordered
pairs of poles. An admissible sector factorization follows a sequence of poles, with each
factor lying in the sector indexed by the star of the preceding pole and the following pole.
-/

@[expose] public section

universe u

set_option autoImplicit false

/-- The two poles used to label the non-subgroup pieces of a bipolar structure. -/
inductive Pole where
  | E
  | EStar
  deriving DecidableEq, Repr

/-- The two poles in constructor order. -/
protected abbrev Pole.enumList : List Pole := [.E, .EStar]

protected theorem Pole.enumList_getElem?_ctorIdx_eq (x : Pole) :
    Pole.enumList[Pole.ctorIdx x]? = some x := by
  cases x <;> rfl

protected theorem Pole.enumList_nodup : Pole.enumList.Nodup := by
  apply List.Nodup.of_map Pole.ctorIdx
  have h : List.map Pole.ctorIdx Pole.enumList = List.range 2 := rfl
  exact h ▸ List.nodup_range

/-- The finite enumeration of the two poles. -/
instance instFintypePole : Fintype Pole where
  elems := ⟨(Pole.enumList : Multiset Pole), Multiset.coe_nodup.mpr Pole.enumList_nodup⟩
  complete := by
    intro x
    exact Finset.mem_mk.mpr (Multiset.mem_coe.mpr
      (List.mem_iff_getElem?.mpr ⟨Pole.ctorIdx x, Pole.enumList_getElem?_ctorIdx_eq x⟩))

namespace Pole

/-- The involution exchanging `E` and `E*`. -/
@[reducible]
def starSwap : Star Pole where
  star
    | .E => .EStar
    | .EStar => .E

/-- Applying the pole swap twice returns the original pole. -/
instance instInvolutiveStar : InvolutiveStar Pole where
  toStar := starSwap
  star_involutive
    | .E => rfl
    | .EStar => rfl

/-- The star of `E` is `E*`. -/
@[simp] theorem star_E : star E = EStar := rfl

/-- The star of `E*` is `E`. -/
@[simp] theorem star_EStar : star EStar = E := rfl

end Pole

open Function Pole

section

variable {G : Type u} [Monoid G]

/-- A length-`n` sector factorization of `g` is an ordered product `g = g₁ ⋯ gₙ`
together with a pole sequence `X₀, ..., Xₙ` such that each factor lies in `Xᵢ₋₁* Xᵢ`. -/
def HasSectorFactorization (sector : Pole → Pole → Set G) (g : G) (n : ℕ) : Prop :=
  ∃ factors : Fin n → G,
    ∃ poles : Fin (n + 1) → Pole,
      g = (List.ofFn factors).prod ∧
        ∀ i : Fin n, factors i ∈ sector (star (poles i.castSucc)) (poles i.succ)

/-- An admissible length-two sector factorization is a product of an element in
`AV` and an element in `V*C`, where `V*` is the star of the common pole `V`. -/
theorem hasSectorFactorization_two_iff (sector : Pole → Pole → Set G) (g : G) :
    HasSectorFactorization sector g 2 ↔
      ∃ (p q : G) (A V C : Pole), g = p * q ∧ p ∈ sector A V ∧ q ∈ sector (star V) C := by
  constructor
  · rintro ⟨factors, poles, hprod, hmem⟩
    refine ⟨factors 0, factors (Fin.succ 0), star (poles 0), poles 1, poles 2, ?_, ?_, ?_⟩
    · simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        using hprod
    · exact hmem 0
    · exact hmem (Fin.succ 0)
  · rintro ⟨p, q, A, V, C, hprod, hp, hq⟩
    let factors : Fin 2 → G := Fin.cases p (fun _ => q)
    let poles : Fin 3 → Pole := Fin.cases (star A) (Fin.cases V (fun _ => C))
    refine ⟨factors, poles, ?_, ?_⟩
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      exact hprod
    · intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
      · change p ∈ sector (star (star A)) V
        simpa only [star_star] using hp
      · exact hq

end

/-- A subgroup `F` and a family of four sectors give a bipolar decomposition when they
partition the group, the mixed sector `EE*` is nonempty, and the sectors satisfy the
right-translation, inverse, product, and per-element factorization-length bounds. -/
structure IsBipolarDecomposition {G : Type u} [Group G] (F : Subgroup G)
    (sector : Pole → Pole → Set G) : Prop where
  /-- The fixed subgroup piece together with the four sectors cover the whole group. -/
  pieces_cover :
    (F : Set G) ∪ ⋃ X : Pole, ⋃ Y : Pole, sector X Y = (Set.univ : Set G)
  /-- The fixed subgroup piece is disjoint from every sector. -/
  fixed_disjoint_sector (X Y : Pole) :
    Disjoint (F : Set G) (sector X Y)
  /-- Distinct sectors are pairwise disjoint. -/
  sector_pairwiseDisjoint :
    Pairwise (Disjoint on fun p : Pole × Pole ↦ sector p.1 p.2)
  /-- The mixed sector `EE*` is nonempty. -/
  eeStar_nonempty : (sector E EStar).Nonempty
  /-- Right multiplication by an element of `F` preserves each sector. -/
  sector_mul_mem {X Y : Pole} {g f : G} (hg : g ∈ sector X Y) (hf : f ∈ F) :
    g * f ∈ sector X Y
  /-- Inversion sends the sector `XY` to the sector `YX`. -/
  inv_mem_sector {X Y : Pole} {g : G} (hg : g ∈ sector X Y) :
    g⁻¹ ∈ sector Y X
  /-- Multiplying an `XY` element by a `Y*Z` element lands in `XZ`. -/
  mul_mem_sector {X Y Z : Pole} {g h : G} (hg : g ∈ sector X Y)
      (hh : h ∈ sector (star Y) Z) :
    g * h ∈ sector X Z
  /-- The lengths of admissible sector factorizations of a fixed group element are
  uniformly bounded. -/
  bounded_factorizations (g : G) :
    ∃ N : ℕ, ∀ n : ℕ, HasSectorFactorization sector g n → n ≤ N

/-- A bipolar structure on a group consists of a subgroup `F` and the sectors
`EE`, `EE*`, `E*E`, and `E*E*`, together with their bipolar decomposition laws. -/
def BipolarStructure (G : Type u) [Group G] :=
  { pieces : Subgroup G × (Pole → Pole → Set G) //
      IsBipolarDecomposition pieces.1 pieces.2 }

namespace BipolarStructure

variable {G : Type u} [Group G]

/-- Construct a bipolar structure from a subgroup, a sector family, and the eight
bipolar decomposition laws. -/
def mk (F : Subgroup G) (sector : Pole → Pole → Set G)
    (pieces_cover : (F : Set G) ∪ ⋃ X : Pole, ⋃ Y : Pole, sector X Y = Set.univ)
    (fixed_disjoint_sector : ∀ X Y : Pole, Disjoint (F : Set G) (sector X Y))
    (sector_pairwiseDisjoint : Pairwise (Disjoint on fun p : Pole × Pole ↦ sector p.1 p.2))
    (eeStar_nonempty : (sector E EStar).Nonempty)
    (sector_mul_mem : ∀ {X Y : Pole} {g f : G}, g ∈ sector X Y → f ∈ F → g * f ∈ sector X Y)
    (inv_mem_sector : ∀ {X Y : Pole} {g : G}, g ∈ sector X Y → g⁻¹ ∈ sector Y X)
    (mul_mem_sector : ∀ {X Y Z : Pole} {g h : G},
      g ∈ sector X Y → h ∈ sector (star Y) Z → g * h ∈ sector X Z)
    (bounded_factorizations : ∀ g : G, ∃ N : ℕ,
      ∀ n : ℕ, HasSectorFactorization sector g n → n ≤ N) : BipolarStructure G :=
  ⟨(F, sector), ⟨pieces_cover, fixed_disjoint_sector, sector_pairwiseDisjoint, eeStar_nonempty,
    sector_mul_mem, inv_mem_sector, mul_mem_sector, bounded_factorizations⟩⟩

/-- The subgroup piece `F` of a bipolar structure. -/
def F (B : BipolarStructure G) : Subgroup G :=
  B.val.1

/-- The sector `XY` of a bipolar structure for each pair of poles `X` and `Y`. -/
def sector (B : BipolarStructure G) : Pole → Pole → Set G :=
  B.val.2

/-- The subgroup piece and the four sectors cover the whole group. -/
theorem pieces_cover (B : BipolarStructure G) :
    (B.F : Set G) ∪ ⋃ X : Pole, ⋃ Y : Pole, B.sector X Y = Set.univ :=
  B.property.pieces_cover

/-- The subgroup piece is disjoint from every sector. -/
theorem fixed_disjoint_sector (B : BipolarStructure G) (X Y : Pole) :
    Disjoint (B.F : Set G) (B.sector X Y) :=
  B.property.fixed_disjoint_sector X Y

/-- Distinct sectors are pairwise disjoint. -/
theorem sector_pairwiseDisjoint (B : BipolarStructure G) :
    Pairwise (Disjoint on fun p : Pole × Pole ↦ B.sector p.1 p.2) :=
  B.property.sector_pairwiseDisjoint

/-- The mixed sector `EE*` is nonempty. -/
theorem eeStar_nonempty (B : BipolarStructure G) : (B.sector E EStar).Nonempty :=
  B.property.eeStar_nonempty

/-- Right multiplication by an element of the subgroup piece preserves each sector. -/
theorem sector_mul_mem (B : BipolarStructure G) {X Y : Pole} {g f : G}
    (hg : g ∈ B.sector X Y) (hf : f ∈ B.F) : g * f ∈ B.sector X Y :=
  B.property.sector_mul_mem hg hf

/-- Inversion sends the sector `XY` to the sector `YX`. -/
theorem inv_mem_sector (B : BipolarStructure G) {X Y : Pole} {g : G}
    (hg : g ∈ B.sector X Y) : g⁻¹ ∈ B.sector Y X :=
  B.property.inv_mem_sector hg

/-- Multiplying an `XY` element by a `Y*Z` element lands in `XZ`. -/
theorem mul_mem_sector (B : BipolarStructure G) {X Y Z : Pole} {g h : G}
    (hg : g ∈ B.sector X Y) (hh : h ∈ B.sector (star Y) Z) : g * h ∈ B.sector X Z :=
  B.property.mul_mem_sector hg hh

/-- The lengths of admissible sector factorizations of a fixed element are bounded. -/
theorem bounded_factorizations (B : BipolarStructure G) (g : G) :
    ∃ N : ℕ, ∀ n : ℕ, HasSectorFactorization B.sector g n → n ≤ N :=
  B.property.bounded_factorizations g

/-- A bipolar structure is used via its sector family. -/
instance instCoeFun : CoeFun (BipolarStructure G) (fun _ ↦ Pole → Pole → Set G) where
  coe B := B.sector

/-- Every group element lies either in the fixed subgroup piece or in one of the four sectors. -/
theorem mem_fixed_or_mem_sector (B : BipolarStructure G) (g : G) :
    g ∈ B.F ∨ ∃ X Y : Pole, g ∈ B X Y := by
  have hg : g ∈ (B.F : Set G) ∪ ⋃ X : Pole, ⋃ Y : Pole, B X Y := by
    rw [B.pieces_cover]
    simp
  rcases hg with hgF | hgSectors
  · exact Or.inl hgF
  · rcases Set.mem_iUnion.1 hgSectors with ⟨X, hgX⟩
    rcases Set.mem_iUnion.1 hgX with ⟨Y, hgXY⟩
    exact Or.inr ⟨X, Y, hgXY⟩

/-- Distinct sectors are disjoint. -/
theorem sector_disjoint (B : BipolarStructure G) {X Y Z W : Pole}
    (h : (X, Y) ≠ (Z, W)) :
    Disjoint (B X Y) (B Z W) :=
  B.sector_pairwiseDisjoint h

/-- Inversion shows that the other mixed sector `E*E` is nonempty as well. -/
theorem eStarE_nonempty (B : BipolarStructure G) : (B EStar E).Nonempty := by
  rcases B.eeStar_nonempty with ⟨g, hg⟩
  exact ⟨g⁻¹, B.inv_mem_sector hg⟩

/-- An element `g` is irreducible if it admits no admissible two-step sector
factorization. -/
def IsIrreducible (B : BipolarStructure G) (g : G) : Prop :=
  ¬ HasSectorFactorization B g 2

/-- Irreducibility is equivalent to the absence of an admissible length-two factorization. -/
@[simp] theorem isIrreducible_iff (B : BipolarStructure G) (g : G) :
    B.IsIrreducible g ↔ ¬ HasSectorFactorization B g 2 := Iff.rfl

/-- Inversion preserves irreducibility in a bipolar structure, since it reverses
the order of the factors in an admissible length-two sector factorization. -/
theorem isIrreducible_inv_iff (B : BipolarStructure G) (g : G) :
    B.IsIrreducible g⁻¹ ↔ B.IsIrreducible g := by
  have reverseFactorization (x : G) (hx : HasSectorFactorization B x 2) :
      HasSectorFactorization B x⁻¹ 2 := by
    obtain ⟨p, q, A, V, C, hprod, hp, hq⟩ := (hasSectorFactorization_two_iff B x).mp hx
    apply (hasSectorFactorization_two_iff B x⁻¹).mpr
    refine ⟨q⁻¹, p⁻¹, C, star V, A, ?_, B.inv_mem_sector hq, ?_⟩
    · rw [hprod, mul_inv_rev]
    · simpa only [star_star] using B.inv_mem_sector hp
  constructor
  · intro hinv hfac
    exact hinv (reverseFactorization g hfac)
  · intro h hfac
    exact h (by simpa only [inv_inv] using reverseFactorization g⁻¹ hfac)

/-- If `g` is an irreducible element of sector `XY` and `f` belongs to the fixed subgroup,
then `g * f` lies in `XY` and is irreducible. -/
theorem mul_fixed_right_mem_and_isIrreducible
    (B : BipolarStructure G) {X Y : Pole} {g f : G}
    (hg : g ∈ B X Y) (hgirr : B.IsIrreducible g) (hf : f ∈ B.F) :
    g * f ∈ B X Y ∧ B.IsIrreducible (g * f) := by
  refine ⟨B.sector_mul_mem hg hf, ?_⟩
  intro hfac
  obtain ⟨p, q, A, V, C, hprod, hp, hq⟩ := (hasSectorFactorization_two_iff B (g * f)).mp hfac
  apply hgirr
  apply (hasSectorFactorization_two_iff B g).mpr
  refine ⟨p, q * f⁻¹, A, V, C, ?_, hp, B.sector_mul_mem hq (B.F.inv_mem hf)⟩
  rw [← mul_assoc, ← hprod]
  simp [mul_assoc]

/-- If `g` is an irreducible element of sector `XY` and `f` belongs to the fixed subgroup,
then `f * g` lies in `XY` and is irreducible. -/
theorem mul_fixed_left_mem_and_isIrreducible
    (B : BipolarStructure G) {X Y : Pole} {g f : G}
    (hg : g ∈ B X Y) (hgirr : B.IsIrreducible g) (hf : f ∈ B.F) :
    f * g ∈ B X Y ∧ B.IsIrreducible (f * g) := by
  obtain ⟨hmem, hirr⟩ := B.mul_fixed_right_mem_and_isIrreducible
    (B.inv_mem_sector hg) ((B.isIrreducible_inv_iff g).mpr hgirr) (B.F.inv_mem hf)
  exact ⟨by simpa only [mul_inv_rev, inv_inv] using B.inv_mem_sector hmem,
    by simpa only [mul_inv_rev, inv_inv] using
      (B.isIrreducible_inv_iff (g⁻¹ * f⁻¹)).mpr hirr⟩

/-- If `g` lies in sector `XY` and `h` lies in sector `YZ` and admits no admissible
length-two sector factorization, then `g * h` lies in the fixed subgroup `F` or in a
sector `XW` for some pole `W`. -/
theorem mul_mem_fixed_or_mem_sector_of_irreducible
    (B : BipolarStructure G) {X Y Z : Pole} {g h : G}
    (hg : g ∈ B X Y) (hh : h ∈ B Y Z) (hirr : B.IsIrreducible h) :
    g * h ∈ B.F ∨ ∃ W : Pole, g * h ∈ B X W := by
  rcases B.mem_fixed_or_mem_sector (g * h) with hF | ⟨U, W, hUW⟩
  · exact Or.inl hF
  · by_cases hUX : U = X
    · subst U
      exact Or.inr ⟨W, hUW⟩
    · have hU : U = star X := by
        cases U <;> cases X <;> simp_all
      refine False.elim ((B.isIrreducible_iff h).mp hirr ?_)
      let factors : Fin 2 → G := Fin.cases g⁻¹ (fun _ => g * h)
      let poles : Fin 3 → Pole := Fin.cases (star Y) (Fin.cases X (fun _ => W))
      refine ⟨factors, poles, ?_, ?_⟩
      · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        change h = g⁻¹ * (g * h)
        simp
      · intro i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
        · change g⁻¹ ∈ B (star (star Y)) X
          rw [star_star]
          exact B.inv_mem_sector hg
        · change g * h ∈ B (star X) W
          exact hU ▸ hUW

/-- If `g ∈ XY` and `h ∈ YZ` are irreducible, meaning that neither admits an
admissible length-two sector factorization, then `g * h` is an irreducible
element of `F ∪ XZ`. -/
theorem mul_mem_fixed_union_sector_and_isIrreducible
    (B : BipolarStructure G) {X Y Z : Pole} {g h : G}
    (hg : g ∈ B X Y) (hh : h ∈ B Y Z)
    (hgirr : B.IsIrreducible g) (hhirr : B.IsIrreducible h) :
    g * h ∈ (B.F : Set G) ∪ B X Z ∧ B.IsIrreducible (g * h) := by
  have sector_eq {a : G} {A C U W : Pole} (hAC : a ∈ B A C) (hUW : a ∈ B U W) :
      (A, C) = (U, W) := by
    by_contra hne
    exact (Set.disjoint_left.mp (B.sector_disjoint hne)) hAC hUW
  constructor
  · rcases B.mul_mem_fixed_or_mem_sector_of_irreducible hg hh hhirr with hF | ⟨W, hXW⟩
    · exact Or.inl hF
    · rcases B.mul_mem_fixed_or_mem_sector_of_irreducible
          (B.inv_mem_sector hh) (B.inv_mem_sector hg) ((B.isIrreducible_inv_iff g).mpr hgirr)
        with hF | ⟨U, hinv⟩
      · apply Or.inl
        change g * h ∈ B.F
        simpa only [mul_inv_rev, inv_inv] using B.F.inv_mem hF
      · have hUZ : g * h ∈ B U Z := by
          simpa only [mul_inv_rev, inv_inv] using B.inv_mem_sector hinv
        have hW : W = Z := congrArg Prod.snd (sector_eq hXW hUZ)
        exact Or.inr (hW ▸ hXW)
  · intro hfac
    obtain ⟨p, q, A, V, C, hpq, hp, hq⟩ := (hasSectorFactorization_two_iff B (g * h)).mp hfac
    let t := g⁻¹ * p
    have ht : t = h * q⁻¹ := calc
      t = g⁻¹ * (p * q) * q⁻¹ := by simp [t, mul_assoc]
      _ = h * q⁻¹ := by rw [← hpq]; simp
    have hp_eq : p = g * t := by simp [t]
    have hh_eq : h = t * q := by rw [ht]; simp
    rcases B.mem_fixed_or_mem_sector t with htF | ⟨U, W, htUW⟩
    · have hpXY : p ∈ B X Y := hp_eq ▸ B.sector_mul_mem hg htF
      have hhVC : h ∈ B (star V) C := by
        rw [hh_eq]
        simpa only [mul_inv_rev, inv_inv] using
          B.inv_mem_sector (B.sector_mul_mem (B.inv_mem_sector hq) (B.F.inv_mem htF))
      have hYV : Y = V := congrArg Prod.snd (sector_eq hpXY hp)
      have hYstarV : Y = star V := congrArg Prod.fst (sector_eq hh hhVC)
      have hV : V ≠ star V := by cases V <;> simp
      exact hV (hYV.symm.trans hYstarV)
    · have hW : W = star V ∨ W = V := by cases W <;> cases V <;> decide
      rcases hW with hW | hW
      · have hg_eq : g = p * t⁻¹ := calc
          g = g * t * t⁻¹ := by simp [mul_assoc]
          _ = p * t⁻¹ := by rw [← hp_eq]
        have htInv : t⁻¹ ∈ B (star V) U := hW ▸ B.inv_mem_sector htUW
        exact hgirr ((hasSectorFactorization_two_iff B g).mpr
          ⟨p, t⁻¹, A, V, U, hg_eq, hp, htInv⟩)
      · have htUV : t ∈ B U V := hW ▸ htUW
        exact hhirr ((hasSectorFactorization_two_iff B h).mpr
          ⟨t, q, U, V, C, hh_eq, htUV, hq⟩)

end BipolarStructure
