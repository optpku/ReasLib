/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Algebra.Ring.Periodic
public import ReasLib.Data.Fin.Periodic

/-!
# Periodic extension of finite vectors

An integer-indexed sequence has period `n` exactly when it is constant on congruence
classes modulo `n`. A vector of positive length `n` extends to such a sequence by
reducing each integer index modulo `n`, and the extension agrees with the vector
on its original range.
-/

public section

universe u

/- vogel | Chap05.Definition_5_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_4.PeriodicExtension
Extend a finite vector to an integer-indexed periodic sequence by reducing indices modulo
its length.
-/
#check (_root_.Function.periodicExtension :
  ∀ {α : Type u} {n : ℕ}, 0 < n → (Fin n → α) → ℤ → α)

#check (_root_.Function.Periodic.eq_of_int_modEq :
  ∀ {α : Type u} {n : ℕ} {t : ℤ → α}, Function.Periodic t (n : ℤ) →
    ∀ {i j : ℤ}, i ≡ j [ZMOD n] → t i = t j)

#check (_root_.Function.periodic_of_int_modEq :
  ∀ {α : Type u} {n : ℕ} {t : ℤ → α},
    (∀ i j, i ≡ j [ZMOD n] → t i = t j) → Function.Periodic t (n : ℤ))

#check (_root_.Fin.periodicIndex :
  ∀ (n : ℕ), 0 < n → ℤ → Fin n)

#check (_root_.Fin.periodicIndex_val :
  ∀ (n : ℕ) (h : 0 < n) (k : ℤ), (Fin.periodicIndex n h k : ℕ) = Int.toNat (k % n))

#check (_root_.Fin.periodicIndex_natCast :
  ∀ {n : ℕ} (h : 0 < n) (i : Fin n), Fin.periodicIndex n h ((i : ℕ) : ℤ) = i)

/- The extension evaluates the vector at the reduced index. -/
#check (_root_.Function.periodicExtension_apply :
  ∀ {α : Type u} {n : ℕ} (h : 0 < n) (t : Fin n → α) (i : ℤ),
    Function.periodicExtension h t i = t (Fin.periodicIndex n h i))

#check (_root_.Function.periodicExtension_apply_natCast :
  ∀ {α : Type u} {n : ℕ} (h : 0 < n) (t : Fin n → α) (i : Fin n),
    Function.periodicExtension h t ((i : ℕ) : ℤ) = t i)

/- Adding one full period leaves the reduced index unchanged. -/
#check (_root_.Fin.periodicIndex_add_period :
  ∀ {n : ℕ} (h : 0 < n) (k : ℤ), Fin.periodicIndex n h (k + n) = Fin.periodicIndex n h k)

#check (_root_.Function.periodicExtension_isPeriodic :
  ∀ {α : Type u} {n : ℕ} (h : 0 < n) (t : Fin n → α),
    Function.Periodic (Function.periodicExtension h t) (n : ℤ))

#check (_root_.Function.periodicExtensionOfNeZero :
  ∀ {α : Type u} {n : ℕ} [NeZero n], (Fin n → α) → ℤ → α)

#check (_root_.Fin.periodicIndexOfNeZero :
  ∀ {n : ℕ} [NeZero n], ℤ → Fin n)

/- For a nonzero period, the natural value of the reduced index is the remainder. -/
#check (_root_.Fin.periodicIndexOfNeZero_val :
  ∀ {n : ℕ} [NeZero n] (k : ℤ),
    (Fin.periodicIndexOfNeZero (n := n) k : ℕ) = Int.toNat (k % n))

/- Reducing an index already in the base window leaves it unchanged. -/
#check (_root_.Fin.periodicIndexOfNeZero_natCast :
  ∀ {n : ℕ} [NeZero n] (i : Fin n), Fin.periodicIndexOfNeZero ((i : ℕ) : ℤ) = i)

/- For a nonzero period, the extension evaluates the vector at the reduced index. -/
#check (_root_.Function.periodicExtensionOfNeZero_apply :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (t : Fin n → α) (i : ℤ),
    Function.periodicExtensionOfNeZero t i = t (Fin.periodicIndexOfNeZero i))

#check (_root_.Function.periodicExtensionOfNeZero_apply_natCast :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (t : Fin n → α) (i : Fin n),
    Function.periodicExtensionOfNeZero t ((i : ℕ) : ℤ) = t i)

#check (_root_.Function.periodicExtensionOfNeZero_isPeriodic :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (t : Fin n → α),
    Function.Periodic (Function.periodicExtensionOfNeZero t) (n : ℤ))

namespace Function

variable {α : Type u}

/-- An integer-periodic sequence takes equal values on congruent indices modulo its period. -/
theorem Periodic.eq_of_modEq {n : ℕ} {t : ℤ → α} (h : Periodic t (n : ℤ))
    {i j : ℤ} (hij : i ≡ j [ZMOD n]) : t i = t j :=
  Periodic.eq_of_int_modEq h hij

/-- A sequence whose values agree on every congruence class modulo `n` is `n`-periodic. -/
theorem periodic_of_modEq {n : ℕ} {t : ℤ → α}
    (h : ∀ i j, i ≡ j [ZMOD n] → t i = t j) : Periodic t (n : ℤ) :=
  periodic_of_int_modEq h

end Function

namespace DiscreteSignal

variable {α : Type u}

/-- Reduce an integer index modulo a positive period to obtain a `Fin n` index. -/
@[expose] def periodicIndex (n : ℕ) (h : 0 < n) (k : ℤ) : Fin n :=
  Fin.periodicIndex n h k

/-- The reduced-value formula for `DiscreteSignal.periodicIndex`. -/
theorem periodicIndex_val (n : ℕ) (h : 0 < n) (k : ℤ) :
    ((periodicIndex n h k : Fin n) : ℕ) = Int.toNat (k % n) :=
  Fin.periodicIndex_val n h k

/-- Reducing an index already in the base `Fin n` window leaves it unchanged. -/
theorem periodicIndex_natCast {n : ℕ} (h : 0 < n) (i : Fin n) :
    periodicIndex n h ((i : ℕ) : ℤ) = i :=
  Fin.periodicIndex_natCast h i

/-- Reduce an integer index modulo a nonzero period to obtain a `Fin n` index. -/
abbrev periodicIndexOfNeZero {n : ℕ} [NeZero n] (k : ℤ) : Fin n :=
  Fin.periodicIndexOfNeZero k

/-- Extend a finite vector to an integer-indexed periodic sequence by reducing indices modulo
its length. -/
@[expose] def periodicExtension {n : ℕ} (h : 0 < n) (t : Fin n → α) : ℤ → α :=
  Function.periodicExtension h t

/-- The periodic extension agrees with the original vector on the base `Fin n` window. -/
theorem periodicExtension_apply_natCast {n : ℕ} (h : 0 < n) (t : Fin n → α) (i : Fin n) :
    periodicExtension h t ((i : ℕ) : ℤ) = t i :=
  Function.periodicExtension_apply_natCast h t i

/-- The periodic extension is periodic with period `n`. -/
theorem periodicExtension_isPeriodic {n : ℕ} (h : 0 < n) (t : Fin n → α) :
    Function.Periodic (periodicExtension h t) (n : ℤ) :=
  Function.periodicExtension_isPeriodic h t

/-- The `[NeZero n]` entry point for `DiscreteSignal.periodicExtension`, hiding the
positivity witness. -/
abbrev periodicExtensionOfNeZero {n : ℕ} [NeZero n] (t : Fin n → α) : ℤ → α :=
  Function.periodicExtensionOfNeZero t

/-- The `[NeZero n]` periodic extension agrees with the original vector on the base window. -/
theorem periodicExtensionOfNeZero_apply_natCast {n : ℕ} [NeZero n]
    (t : Fin n → α) (i : Fin n) : periodicExtensionOfNeZero t ((i : ℕ) : ℤ) = t i :=
  Function.periodicExtensionOfNeZero_apply_natCast t i

/-- The `[NeZero n]` periodic extension is periodic with period `n`. -/
theorem periodicExtensionOfNeZero_isPeriodic {n : ℕ} [NeZero n] (t : Fin n → α) :
    Function.Periodic (periodicExtensionOfNeZero t) (n : ℤ) :=
  Function.periodicExtensionOfNeZero_isPeriodic t

end DiscreteSignal
