/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.FieldTheory.Separable.Generated
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal

/-!
# Nodal local rings

A nodal local ring is Noetherian and reduced, with a two-dimensional cotangent space
over its residue field. In some cotangent basis, a binary quadratic form with nonzero
leading coefficient and nonzero discriminant vanishes in the associated graded ring
of the maximal ideal.

`NodalLocalRing.quadraticAlgebra` is the residue-field algebra obtained by adjoining
a root of the polynomial formed by dehomogenizing a chosen quadratic relation.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing Polynomial

/-- A Noetherian reduced local ring with two-dimensional cotangent space and a nondegenerate
quadratic relation is a nodal local ring. -/
class IsNodalLocalRing (A : Type u) [CommRing A] [IsLocalRing A] : Prop where
  isNoetherianRing : IsNoetherianRing A
  isReduced : IsReduced A
  cotangent_finrank : Module.finrank (ResidueField A) (CotangentSpace A) = 2
  existsPresentation :
    ∃ (e : Module.Basis (Fin 2) (ResidueField A) (CotangentSpace A))
        (a b c : ResidueField A),
      a ≠ 0 ∧ 4 * a * c - b ^ 2 ≠ 0 ∧
        idealConormalAlgebraQuotient (maximalIdeal A)
            (a • SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 0) ^ 2 +
              b • (SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 0) *
                SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 1)) +
              c • SymmetricAlgebra.ι (ResidueField A) (CotangentSpace A) (e 1) ^ 2) = 0

namespace IsNodalLocalRing

/-- A nodal local ring is Noetherian. -/
instance toIsNoetherianRing (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNodalLocalRing A] : IsNoetherianRing A :=
  IsNodalLocalRing.isNoetherianRing

/-- A nodal local ring is reduced. -/
instance toIsReduced (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNodalLocalRing A] : IsReduced A :=
  IsNodalLocalRing.isReduced

end IsNodalLocalRing

namespace NodalLocalRing

/-- The quadratic residue-field algebra canonically attached, up to algebra equivalence, to a
nodal local ring. Its representative is an `AdjoinRoot` of a valid quadratic presentation. -/
@[reducible]
noncomputable def quadraticAlgebra (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNodalLocalRing A] : Type u :=
  let h₀ := IsNodalLocalRing.existsPresentation (A := A)
  let h₁ := Classical.choose_spec h₀
  let a := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let b := Classical.choose h₂
  let h₃ := Classical.choose_spec h₂
  let c := Classical.choose h₃
  AdjoinRoot (C a * X ^ 2 + C b * X + C c)

/-- The canonical commutative-ring structure on the quadratic algebra of a nodal local ring. -/
noncomputable instance quadraticAlgebraCommRing (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNodalLocalRing A] : CommRing (quadraticAlgebra A) :=
  let h₀ := IsNodalLocalRing.existsPresentation (A := A)
  let h₁ := Classical.choose_spec h₀
  let a := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let b := Classical.choose h₂
  let h₃ := Classical.choose_spec h₂
  let c := Classical.choose h₃
  inferInstanceAs (CommRing (AdjoinRoot (C a * X ^ 2 + C b * X + C c)))

/-- The canonical residue-field algebra structure on the quadratic algebra of a nodal local ring. -/
noncomputable instance quadraticAlgebraAlgebra (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNodalLocalRing A] : Algebra (ResidueField A) (quadraticAlgebra A) :=
  let h₀ := IsNodalLocalRing.existsPresentation (A := A)
  let h₁ := Classical.choose_spec h₀
  let a := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  let b := Classical.choose h₂
  let h₃ := Classical.choose_spec h₂
  let c := Classical.choose h₃
  inferInstanceAs
    (Algebra (ResidueField A) (AdjoinRoot (C a * X ^ 2 + C b * X + C c)))

end NodalLocalRing

namespace IsLocalRing

end IsLocalRing
