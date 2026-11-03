/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Spectrum
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.FieldPoints
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.GroupAction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Action

/-!
# The generic point of the affine-line translation quotient

The fppf quotient sheaf of the integer translation action, its generic-point morphism, and
its self-pullback comparison are recorded here.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open IsLocalRing
open AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient
open AlgebraicGeometry.FieldExtension

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineTranslation

/-- The residue field at the generic point of the affine line. -/
abbrev genericResidueField (k : Type u) [Field k] [CharZero k] : Type u :=
  ResidueField ((AffineLineQuotient.cover k).left.presheaf.stalk
    (genericPoint (AffineLineQuotient.cover k).left))

/-- The structure morphism of the generic residue-field spectrum to the base. -/
def genericStructure (k : Type u) [Field k] [CharZero k] :
    Spec (CommRingCat.of (genericResidueField k)) ⟶ AffineLineQuotient.base k :=
  (AffineLineQuotient.cover k).left.fromSpecResidueField
      (genericPoint (AffineLineQuotient.cover k).left) ≫ (AffineLineQuotient.cover k).hom

/-- The algebra structure induced on the generic residue field by the structure morphism. -/
instance instAlgebra_genericResidueField (k : Type u) [Field k] [CharZero k] :
    Algebra k (genericResidueField k) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (genericStructure k).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (genericResidueField k))).hom).hom.toAlgebra

/-- The generic residue-field spectrum as an object over the base. -/
abbrev genericOver (k : Type u) [Field k] [CharZero k] :
    Over (AffineLineQuotient.base k) :=
  specOver (genericStructure k)

/-- The generic point of the affine line as a morphism over the base. -/
def genericToCover (k : Type u) [Field k] [CharZero k] :
    genericOver k ⟶ AffineLineQuotient.cover k :=
  Over.homMk ((AffineLineQuotient.cover k).left.fromSpecResidueField
    (genericPoint (AffineLineQuotient.cover k).left)) rfl

/-- The underlying scheme map of the generic point morphism. -/
theorem genericToCover_left (k : Type u) [Field k] [CharZero k] :
    (genericToCover k).left =
      (AffineLineQuotient.cover k).left.fromSpecResidueField
        (genericPoint (AffineLineQuotient.cover k).left) := by rfl

/-- The coproduct of generic residue-field spectra indexed by the acting group. -/
def genericCoproduct (k : Type u) [Field k] [CharZero k] :
    Over (AffineLineQuotient.base k) :=
  ∐ fun _ : group ↦ genericOver k

/-- The second projection from the indexed coproduct to the generic spectrum. -/
def genericCoproductSnd (k : Type u) [Field k] [CharZero k] :
    genericCoproduct k ⟶ genericOver k :=
  Sigma.desc fun _ : group ↦ 𝟙 (genericOver k)

end AlgebraicGeometry.AlgebraicSpace.AffineLineTranslation
