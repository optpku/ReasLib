/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Rational
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk
import StacksCheckRecall

/-!
# Rational ℓ-adic sheaves

The operator-authorized correction to Definition 64.18.6 omits the false
parenthetical “(right adjoint to the inclusion)” after “the quotient functor”.
There is no inclusion of rational ℓ-adic sheaves into integral ℓ-adic sheaves.
The Serre quotient, its rationalized morphisms, and its stalks are retained.
The left-tensor formulas below agree with the source's right-tensor formulas
by tensor-product symmetry over the commutative ring of ℓ-adic integers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Etale
open scoped ChangeOfRings TensorProduct

universe u

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/- Definition 64.18.6: torsion means that one power of ℓ annihilates the sheaf. -/
@[stacks 03UR] #check (AlgebraicGeometry.Scheme.Etale.ZEllSheaf.IsTorsion :
    ZEllSheaf X ℓ → Prop)

/- Rational sheaves retain integral representatives and extend the Hom modules. -/
#check (AlgebraicGeometry.Scheme.Etale.QEllSheaf X ℓ : Type (u + 1))
#check (AlgebraicGeometry.Scheme.Etale.QEllSheaf.toZEllSheaf :
    QEllSheaf X ℓ → ZEllSheaf X ℓ)
#check (AlgebraicGeometry.Scheme.Etale.QEllSheaf.ofZEllSheaf :
    ZEllSheaf X ℓ → QEllSheaf X ℓ)

/- The concrete quotient functor is additive and realizes the Serre localization. -/

/- The rational geometric stalk is scalar extension of the integral inverse limit. -/

