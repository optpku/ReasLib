/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-!
# A change-of-rings derived tensor counterexample

For `R = k[x, y]`, `A = R/(xy)`, `N = A/(x)`, and `N' = A`, restricting the left
or right factor to `R` produces nonisomorphic objects of `D(A)`.  This leaf owns the explicit
quotient data and the two source comparison objects; the resolution calculations remain proof
obligations.

@stack 08YT
-/

@[expose] public section

noncomputable section

open CategoryTheory
open MvPolynomial Opposite
open scoped DerivedTensorChangeOfRings KoszulComplex

universe u

namespace CategoryTheory.DerivedTensorChangeOfRings.Counterexample

variable (k : Type u) [CommRing k]

add_to_stacks 08YT "polynomial base ring" MvPolynomial

/-- The target ring `A = k[x, y]/(xy)` in the change-of-rings counterexample. -/
@[stacks 08YT "nodal target ring"]
noncomputable abbrev targetRing : Type u :=
  (MvPolynomial (Fin 2) k) ⧸ principalIdeal
    ((X (0 : Fin 2) : (MvPolynomial (Fin 2) k)) * (X (1 : Fin 2) : (MvPolynomial (Fin 2) k)))

/-- The class of the first polynomial variable in `targetRing k`. -/
@[stacks 08YT "first quotient generator"]
noncomputable abbrev x : targetRing k :=
  Ideal.Quotient.mk (principalIdeal
    ((X (0 : Fin 2) : (MvPolynomial (Fin 2) k)) * (X (1 : Fin 2) : (MvPolynomial (Fin 2) k))))
    (X (0 : Fin 2) : (MvPolynomial (Fin 2) k))

/-- The class of the second polynomial variable in `targetRing k`. -/
@[stacks 08YT "second quotient generator"]
noncomputable abbrev y : targetRing k :=
  Ideal.Quotient.mk (principalIdeal
    ((X (0 : Fin 2) : (MvPolynomial (Fin 2) k)) * (X (1 : Fin 2) : (MvPolynomial (Fin 2) k))))
    (X (1 : Fin 2) : (MvPolynomial (Fin 2) k))

/-- The degree-zero object associated with `N = A/(x)`. -/
@[stacks 08YT "quotient derived object"]
noncomputable abbrev quotientObject : DerivedCategory (ModuleCat (targetRing k)) :=
  ModuleCat.single0Functor.obj
    (ModuleCat.of (targetRing k) ((targetRing k) ⧸ principalIdeal (x k)))

/-- The degree-zero object associated with the regular module `N' = A`. -/
@[stacks 08YT "regular derived object"]
noncomputable abbrev regularObject : DerivedCategory (ModuleCat (targetRing k)) :=
  ModuleCat.single0Functor.obj (ModuleCat.of (targetRing k) (targetRing k))

section Nontrivial

variable [Nontrivial k]

end Nontrivial

end CategoryTheory.DerivedTensorChangeOfRings.Counterexample
