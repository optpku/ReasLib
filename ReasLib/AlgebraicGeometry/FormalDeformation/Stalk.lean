/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.RingTheory.Henselian.Pair.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion

/-!
# Stalk functor of scheme deformations

A point `p` of a scheme `X` over `k` induces a functor of deformation
categories sending a deformation `(A, Y)` of `X` to the stalk pair
`(A, Y.scheme.presheaf.stalk (schemeHom p))` over `X.presheaf.stalk p`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing RingPairCat
open scoped BasedFunctor

noncomputable section

universe u

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The Artinian base of a pair `(A, Y)` acts on the structure-sheaf stalk at
any point of `Y` via `ΓSpecIso.inv ≫ structureHom.appTop ≫ germ`. -/
@[reducible] def instAlgebra_structureStalk (Y : FlatSchemeCat Λ k) (y : Y.scheme) :
    Algebra Y.base.carrier (Y.scheme.presheaf.stalk y : Type u) :=
  ((Scheme.ΓSpecIso (CommRingCat.of Y.base.carrier)).inv ≫
      Y.structureHom.appTop ≫ Y.scheme.presheaf.germ ⊤ y trivial).hom.toAlgebra

variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
  (p : X)

/-- The structure morphism to the residue field induces a `k`-algebra structure
on the structure-sheaf stalk at `p`. -/
abbrev algebra_presheafStalk :
    Algebra k (X.presheaf.stalk p : Type u) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)).inv ≫
      hX.appTop ≫ X.presheaf.germ ⊤ p trivial).hom.toAlgebra

variable [AlgebraicGeometry.Flat hX]

end FlatSchemeCat

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
variable (p : X)

/-- The structure-sheaf stalk with its algebra structure determined by the structure morphism. -/
def structureStalk : Type u :=
  (fun _ ↦ (X.presheaf.stalk p : Type u)) hX

/-- `structureStalk` is the structure-sheaf stalk at `p`. -/
theorem structureStalk_eq : structureStalk X hX p = X.presheaf.stalk p :=
  rfl

/-- The commutative ring structure on `O_{X, p}`. -/
instance instCommRing_structureStalk : CommRing (structureStalk X hX p) :=
  inferInstanceAs (CommRing (X.presheaf.stalk p))

/-- The structure-sheaf stalk is a local ring. -/
instance instIsLocalRing_structureStalk : IsLocalRing (structureStalk X hX p) :=
  inferInstanceAs (IsLocalRing (X.presheaf.stalk p))

/-- The `k`-algebra structure on `O_{X, p}` induced by the structure morphism
`hX`. -/
instance instAlgebra_k_structureStalk : Algebra k (structureStalk X hX p) :=
  algebra_presheafStalk X hX p

/-- Scalar multiplication of `k` on `O_{X, p}` is the germ of the structure
morphism of `X` over `k`. -/
theorem algebraMap_structureStalk (x : k) :
    algebraMap k (structureStalk X hX p) x =
      ((Scheme.ΓSpecIso (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)).inv ≫
          hX.appTop ≫ X.presheaf.germ ⊤ p trivial).hom x :=
  rfl

/-- On a locally Noetherian scheme, the structure-sheaf stalk is Noetherian. -/
instance instIsNoetherianRing_structureStalk [IsLocallyNoetherian X] :
    IsNoetherianRing (structureStalk X hX p) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk p))

/-- The completion `O_{X, p}^∧` of the local ring at `p`. -/
abbrev completeStalk : Type u :=
  AdicCompletion (maximalIdeal (structureStalk X hX p)) (structureStalk X hX p)

/-- `completeStalk` is the adic completion of `O_{X, p}` along its maximal ideal. -/
theorem completeStalk_eq :
    completeStalk X hX p =
      AdicCompletion (maximalIdeal (structureStalk X hX p)) (structureStalk X hX p) :=
  rfl

/-- Scalar multiplication of `k` on `O_{X, p}^∧` factors through `O_{X, p}`. -/
theorem algebraMap_completeStalk (x : k) :
    algebraMap k (completeStalk X hX p) x =
      algebraMap (structureStalk X hX p) (completeStalk X hX p)
        (algebraMap k (structureStalk X hX p) x) :=
  IsScalarTower.algebraMap_apply k (structureStalk X hX p) (completeStalk X hX p) x

section Henselization

variable [henselianPairInclusion.IsRightAdjoint]

/-- The henselization `O_{X, p}^h` of the local ring at `p`. -/
abbrev henselStalk : Type u :=
  henselizationRing (pairOfIdeal (maximalIdeal (structureStalk X hX p)))

/-- `henselStalk` is the pair henselization of `(O_{X, p}, m_p)`. -/
theorem henselStalk_eq :
    henselStalk X hX p =
      henselizationRing (pairOfIdeal (maximalIdeal (structureStalk X hX p))) :=
  rfl

/-- The `k`-algebra structure on `O_{X, p}^h` via `k → O_{X, p} → O_{X, p}^h`. -/
instance instAlgebra_k_henselStalk : Algebra k (henselStalk X hX p) :=
  (RingHom.comp (toHenselization (pairOfIdeal (maximalIdeal (structureStalk X hX p))))
    (algebraMap k (structureStalk X hX p))).toAlgebra

/-- Scalar multiplication of `k` on `O_{X, p}^h` factors through `O_{X, p}`. -/
theorem algebraMap_henselStalk (x : k) :
    algebraMap k (henselStalk X hX p) x =
      algebraMap (structureStalk X hX p) (henselStalk X hX p)
        (algebraMap k (structureStalk X hX p) x) :=
  rfl

end Henselization

variable [AlgebraicGeometry.Flat hX]

end FlatSchemeCat

end
