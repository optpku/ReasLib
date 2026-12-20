/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.GroupTheory.FoxDerivation
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Fox triangular representation

The differential module is the free left module over the integral
group ring of a free group, with one basis vector `dx` per generator
`x`. The triangular representation sends `x` to `(dx, x)` in the
semidirect product of the additive differential module by the free
group, acting through left multiplication on the coefficients.

For a word `w`, the first coordinate is its universal Fox
differential and the second is `w` itself. Projection to the second
coordinate makes the representation faithful.
-/

noncomputable section
universe u
public section

/-- The canonical left action of `FreeGroup X` on its integral group ring `FreeGroupRing X`. -/
instance foxFreeGroupRingDistribMulAction (X : Type u) :
    DistribMulAction (FreeGroup X) (FreeGroupRing X) :=
  MonoidAlgebra.comapDistribMulActionSelf

/-- The free left `ℤ[FreeGroup X]`-module on formal symbols `dx`, represented by finitely supported coefficient families. -/
abbrev foxDifferentialModule (X : Type u) := X →₀ FreeGroupRing X

/-- The coherent `FreeGroup X` action on the multiplicative wrapper of the Fox differential module, used by the semidirect product. -/
instance foxDifferentialModuleMulDistribMulAction (X : Type u) :
    MulDistribMulAction (FreeGroup X) (Multiplicative (foxDifferentialModule X)) where
  smul g d := Additive.toMul (g • d.toAdd)
  one_smul d := by
    cases d with
    | ofAdd a =>
        change Multiplicative.ofAdd ((1 : FreeGroup X) • a) = Multiplicative.ofAdd a
        exact congrArg Multiplicative.ofAdd (by simp : (1 : FreeGroup X) • a = a)
  mul_smul g h d := by
    cases d with
    | ofAdd a =>
        change Multiplicative.ofAdd ((g * h) • a) = Multiplicative.ofAdd (g • (h • a))
        exact congrArg Multiplicative.ofAdd (by simp [mul_smul] : (g * h) • a = g • (h • a))
  smul_mul g d e := by
    cases d with
    | ofAdd a =>
        cases e with
        | ofAdd b =>
            change Multiplicative.ofAdd (g • (a + b)) = Multiplicative.ofAdd (g • a + g • b)
            exact congrArg Multiplicative.ofAdd (by simp [smul_add] : g • (a + b) = g • a + g • b)
  smul_one g := by
    change Multiplicative.ofAdd (g • (0 : foxDifferentialModule X)) = Multiplicative.ofAdd 0
    exact congrArg Multiplicative.ofAdd (by simp : g • (0 : foxDifferentialModule X) = 0)

/-- The semidirect-product target for the Fox triangular representation, with upper-right coordinate in the Fox differential module. -/
abbrev foxTriangularRepresentationTarget (X : Type u) :=
  Multiplicative (foxDifferentialModule X) ⋊[
    MulDistribMulAction.toMulAut (FreeGroup X) (Multiplicative (foxDifferentialModule X))]
    FreeGroup X

/-- The canonical Fox triangular representation of `FreeGroup X`, constructed from its generator values. -/
def foxTriangularRepresentation (X : Type u) :
    FreeGroup X →* foxTriangularRepresentationTarget X :=
  FreeGroup.lift fun x ↦
    (⟨Additive.toMul (Finsupp.single x (1 : FreeGroupRing X)), FreeGroup.of x⟩ :
      foxTriangularRepresentationTarget X)

/-- The universal Fox differential, obtained as the left coordinate of the triangular representation. -/
def foxUniversalDifferential {X : Type u} (w : FreeGroup X) : foxDifferentialModule X :=
  (foxTriangularRepresentation X w).left.toAdd

private theorem foxTriangularRepresentation_right {X : Type u} (w : FreeGroup X) :
    SemidirectProduct.rightHom (foxTriangularRepresentation X w) = w := by
  change ((SemidirectProduct.rightHom.comp (foxTriangularRepresentation X)) w) = w
  have hcomp : SemidirectProduct.rightHom.comp (foxTriangularRepresentation X) = MonoidHom.id _ := by
    ext x
    simp [foxTriangularRepresentation]
  simp [hcomp]

/-- The Fox representation has pair coordinates `(d w, w)`, where `d` is the universal differential. -/
theorem foxTriangularRepresentation_eq_pair {X : Type u} (w : FreeGroup X) :
    foxTriangularRepresentation X w =
      (⟨Additive.toMul (foxUniversalDifferential w), w⟩ : foxTriangularRepresentationTarget X) := by
  ext
  · rfl
  · exact foxTriangularRepresentation_right w

/-- The Fox triangular representation of a free group is faithful. -/
theorem foxTriangularRepresentation_injective (X : Type u) :
    Function.Injective (foxTriangularRepresentation X) := by
  intro u v h
  have h' := congrArg SemidirectProduct.rightHom h
  rw [foxTriangularRepresentation_right, foxTriangularRepresentation_right] at h'
  exact h'
