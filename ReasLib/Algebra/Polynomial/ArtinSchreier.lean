/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Artin–Schreier operator on polynomials

In prime characteristic `p`, the Artin–Schreier operator on a polynomial
ring is the additive map `f ↦ f ^ p - f`. Its cokernel is the additive
quotient by its range. Mapping coefficients along an algebra map commutes
with the operator, so it induces a map on cokernels.

`Polynomial.pCoprimeDegree` is the additive subgroup of polynomials whose
coefficients in degrees divisible by `p` vanish, including degree zero.
-/

@[expose] public section

noncomputable section

universe u

namespace Polynomial

variable (p : ℕ)

/-- The Artin–Schreier operator `℘ : k[X] →+ k[X]`, `f ↦ f ^ p - f`. -/
def artinSchreier (k : Type u) [CommRing k] [CharP k p] [Fact p.Prime] :
    Polynomial k →+ Polynomial k :=
  (frobenius (Polynomial k) p).toAddMonoidHom - AddMonoidHom.id (Polynomial k)

/-- The additive subgroup of polynomials whose coefficients in every degree divisible
by `p` vanish, including the constant coefficient. -/
def pCoprimeDegree (k : Type u) [CommRing k] : AddSubgroup (Polynomial k) where
  carrier := {f | ∀ n, p ∣ n → f.coeff n = 0}
  add_mem' := by
    intro f g hf hg n hn
    simp only [coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' := by
    intro n hn
    exact coeff_zero n
  neg_mem' := by
    intro f hf n hn
    simp only [coeff_neg, hf n hn, neg_zero]

/-- The cokernel of the Artin–Schreier operator on `k[X]`. -/
abbrev artinSchreierCoker (k : Type u) [CommRing k] [CharP k p] [Fact p.Prime] :=
  Polynomial k ⧸ (artinSchreier p k).range

/-- The map on Artin–Schreier cokernels induced by scalar extension `k → k'`. -/
def artinSchreierCokerMap (k k' : Type u) [CommRing k] [CommRing k']
    [CharP k p] [CharP k' p] [Fact p.Prime] [Algebra k k'] :
    artinSchreierCoker p k →+ artinSchreierCoker p k' :=
  QuotientAddGroup.map (artinSchreier p k).range (artinSchreier p k').range
    (mapRingHom (algebraMap k k')).toAddMonoidHom (by
      intro f hf
      obtain ⟨g, rfl⟩ := hf
      refine ⟨map (algebraMap k k') g, ?_⟩
      change (map (algebraMap k k') g) ^ p - map (algebraMap k k') g =
        map (algebraMap k k') (g ^ p - g)
      simp only [Polynomial.map_sub, Polynomial.map_pow])

end Polynomial
