/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Etale.ClosedPointFrobenius

/-!
# Geometric Frobenius on adic stalks

The inverse of residue-field arithmetic Frobenius acts on component stalks,
their inverse limit, and its rational scalar extension.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.SchemeOverField
open GrothendieckTopology.Point
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {k : Type u} [Field k] [Fintype k]
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable {X : SchemeOverField k} [Scheme.Hom.FiniteType X.hom] [IsNoetherian X.left]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- Stagewise Galois action of a geometric-point automorphism on a component
stalk of a `ℤ_[ℓ]`-sheaf. -/
def componentStalkGaloisHom (F : ZEllSheaf X.left ℓ) (x : closedPoints X.left)
    (σ : Gal(AlgebraicClosure (X.left.residueField x.1)/X.left.residueField x.1))
    (n : ℕ) :
    F.componentStalk (geometricPointOverClosedPoint X x) n ⟶
      F.componentStalk (geometricPointOverClosedPoint X x) n :=
  (Hom.sheafFiber
      ⟨geometricPointFiberMap (Ω := AlgebraicClosure (X.left.residueField x.1))
        (geometricPointOverClosedPoint X x).hom
        (geometricPointGaloisIsoClosed X x σ)⟩).app (F.stage n)

/-- Stagewise Galois action on a component stalk is the sheaf-fiber map of the
geometric-point automorphism. -/
theorem componentStalkGaloisHom_spec (F : ZEllSheaf X.left ℓ)
    (x : closedPoints X.left)
    (σ : Gal(AlgebraicClosure (X.left.residueField x.1)/X.left.residueField x.1))
    (n : ℕ) :
    F.componentStalkGaloisHom x σ n =
      (Hom.sheafFiber
          ⟨geometricPointFiberMap (Ω := AlgebraicClosure (X.left.residueField x.1))
            (geometricPointOverClosedPoint X x).hom
            (geometricPointGaloisIsoClosed X x σ)⟩).app (F.stage n) := rfl

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
