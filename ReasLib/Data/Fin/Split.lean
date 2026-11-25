module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

public section

open scoped BigOperators

namespace Fin

universe u

/-- The first contiguous half of a family indexed by `Fin (2 * m)`. -/
@[expose] def firstHalf {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (finProdFinEquiv ((0 : Fin 2), i))

/-- The first half evaluates the family at the coordinate with block index zero. -/
theorem firstHalf_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    firstHalf m f i = f (finProdFinEquiv ((0 : Fin 2), i)) :=
  rfl

/-- The second contiguous half of a family indexed by `Fin (2 * m)`. -/
@[expose] def secondHalf {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (finProdFinEquiv ((1 : Fin 2), i))

/-- The second half evaluates the family at the coordinate with block index one. -/
theorem secondHalf_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    secondHalf m f i = f (finProdFinEquiv ((1 : Fin 2), i)) :=
  rfl

/-- The even coordinate map `i ↦ 2 * i` from `Fin m` into `Fin (2 * m)`. -/
@[expose] def evenIndex (m : ℕ) : Fin m → Fin (2 * m) :=
  fun i ↦ (finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (0 : Fin 2)))

/-- The odd coordinate map `i ↦ 2 * i + 1` from `Fin m` into `Fin (2 * m)`. -/
@[expose] def oddIndex (m : ℕ) : Fin m → Fin (2 * m) :=
  fun i ↦ (finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (1 : Fin 2)))

/-- The even-indexed subsequence `f₀, f₂, …, f_(2m-2)` of a family on `Fin (2 * m)`. -/
@[expose] def evenPart {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (evenIndex m i)

/-- The even subsequence evaluates the family at the product coordinate of parity zero. -/
theorem evenPart_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    evenPart m f i =
      f ((finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (0 : Fin 2)))) :=
  rfl

/-- The odd-indexed subsequence `f₁, f₃, …, f_(2m-1)` of a family on `Fin (2 * m)`. -/
@[expose] def oddPart {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (oddIndex m i)

/-- The odd subsequence evaluates the family at the product coordinate of parity one. -/
theorem oddPart_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    oddPart m f i =
      f ((finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (1 : Fin 2)))) :=
  rfl

/-- The coordinate in the first contiguous half has the unshifted value `i`. -/
theorem firstHalfIndex_val (m : ℕ) (i : Fin m) :
    ((finProdFinEquiv ((0 : Fin 2), i)) : ℕ) = i := by
  simp [finProdFinEquiv]

/-- The coordinate in the second contiguous half has value `m + i`. -/
theorem secondHalfIndex_val (m : ℕ) (i : Fin m) :
    ((finProdFinEquiv ((1 : Fin 2), i)) : ℕ) = m + i := by
  simp [finProdFinEquiv, Nat.add_comm]

/-- The even coordinate selected by `i` has value `2 * i`. -/
theorem evenIndex_val (m : ℕ) (i : Fin m) :
    (evenIndex m i : ℕ) = 2 * i := by
  simp [evenIndex, finProdFinEquiv]

/-- The odd coordinate selected by `i` has value `2 * i + 1`. -/
theorem oddIndex_val (m : ℕ) (i : Fin m) :
    (oddIndex m i : ℕ) = 2 * i + 1 := by
  simp [oddIndex, finProdFinEquiv, Nat.add_comm]

/-- A sum over `Fin (2 * m)` in an additive commutative monoid can be reindexed by
pairing the even and odd coordinates at each index of `Fin m`. -/
theorem sum_univ_two_mul {α : Type u} [AddCommMonoid α] (m : ℕ) (g : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), g j = ∑ i : Fin m, (g (evenIndex m i) + g (oddIndex m i)) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    (finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans (finCongr (Nat.mul_comm m 2))
  calc
    ∑ j : Fin (2 * m), g j = ∑ x : Fin m × Fin 2, g (e x) := by
      symm
      exact Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun x ↦ rfl)
    _ = ∑ i : Fin m, ∑ b : Fin 2, g (e (i, b)) :=
      Fintype.sum_prod_type (fun x ↦ g (e x))
    _ = ∑ i : Fin m, (g (evenIndex m i) + g (oddIndex m i)) := by
      simp [Fin.sum_univ_two, e, evenIndex, oddIndex]

end Fin
