/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.GradedObject
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Graded algebra sheaves

This leaf owns algebra objects graded by a small additive monoid in sheaves of modules over a
commutative ring sheaf on an arbitrary site.  It is deliberately stated for ringed sites rather
than ringed spaces, so it can be reused by both geometric and non-geometric applications.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

/-- An `ι`-graded algebra sheaf over `𝒪` consists of degreewise
`𝒪`-module sheaves, sectionwise multiplication, and a degree-zero unit compatible with
restriction, associativity, and the unit laws.  The default grading monoid is `ℤ`. -/
@[stacks 0FQW "graded algebra sheaves"]
structure GradedAlgebraSheaf (𝒪 : Sheaf J CommRingCat.{max u v})
    (ι : Type := ℤ) [AddMonoid ι] where
  /-- The degreewise family of `𝒪`-module sheaves. -/
  obj : ι → SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)
  /-- The degree-zero unit section. -/
  one : ∀ U : Cᵒᵖ, (obj 0).val.obj U
  /-- The degreewise multiplication on local sections. -/
  mul :
    ∀ (U : Cᵒᵖ) (n m : ι),
      letI : CommRing ((Sheaf.ringSheafOfComm 𝒪).obj.obj U) :=
        inferInstanceAs (CommRing (𝒪.obj.obj U))
      (obj n).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U]
        (obj m).val.obj U →ₗ[(Sheaf.ringSheafOfComm 𝒪).obj.obj U] (obj (n + m)).val.obj U
  /-- The unit section commutes with restriction maps. -/
  map_one :
    ∀ {U V : Cᵒᵖ} (f : U ⟶ V),
      ((obj 0).val.map f).hom (one U) = one V
  /-- The multiplication maps commute with restriction maps. -/
  map_mul :
    ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (n m : ι)
      (a : (obj n).val.obj U) (b : (obj m).val.obj U),
      ((obj (n + m)).val.map f).hom (mul U n m a b) =
        mul V n m (((obj n).val.map f).hom a) (((obj m).val.map f).hom b)
  /-- Multiplication is associative on local sections. -/
  mul_assoc :
    ∀ (U : Cᵒᵖ) (i j k : ι)
      (a : (obj i).val.obj U) (b : (obj j).val.obj U) (c : (obj k).val.obj U),
      HEq (mul U (i + j) k (mul U i j a b) c)
        (mul U i (j + k) a (mul U j k b c))
  /-- The unit acts as a left identity. -/
  one_mul :
    ∀ (U : Cᵒᵖ) (n : ι) (a : (obj n).val.obj U),
      HEq (mul U 0 n (one U) a) a
  /-- The unit acts as a right identity. -/
  mul_one :
    ∀ (U : Cᵒᵖ) (n : ι) (a : (obj n).val.obj U),
      HEq (mul U n 0 a (one U)) a

/-- A graded algebra sheaf evaluates to its degreewise module-sheaf family. -/
instance gradedAlgebraSheafCoeFun :
    CoeFun (GradedAlgebraSheaf 𝒪 ι)
      fun _ ↦ ι → SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪) where
  coe 𝒜 := 𝒜.obj

namespace GradedAlgebraSheaf

/-- The underlying graded object of module sheaves of a graded algebra sheaf. -/
abbrev toGradedObject (𝒜 : GradedAlgebraSheaf 𝒪 ι) :
    GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪)) :=
  𝒜.obj

/-- A graded algebra sheaf coerces to its underlying graded object. -/
instance instCoeOut :
    CoeOut (GradedAlgebraSheaf 𝒪 ι)
      (GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (Sheaf.ringSheafOfComm 𝒪))) where
  coe 𝒜 := 𝒜.toGradedObject

/-- The degree-`n` local sections of a graded algebra sheaf over an object of the site. -/
abbrev sections
    (𝒜 : GradedAlgebraSheaf 𝒪 ι)
    (U : Cᵒᵖ) (n : ι) : Type (max u v) :=
  (𝒜 n).val.obj U

/-- A homomorphism of graded algebra sheaves is a degreewise family of
`𝒪`-module sheaf morphisms compatible with the unit and multiplication. -/
structure Hom {𝒪 : Sheaf J CommRingCat.{max u v}}
    {ι : Type} [AddMonoid ι] (𝒜 ℬ : GradedAlgebraSheaf 𝒪 ι) where
  /-- The degreewise module-sheaf maps. -/
  hom : ∀ n : ι, 𝒜 n ⟶ ℬ n
  /-- The degree-zero map preserves the unit section. -/
  map_one :
    ∀ U : Cᵒᵖ,
      (((hom 0).val.app U).hom) (𝒜.one U) = ℬ.one U
  /-- The degreewise maps commute with multiplication on local sections. -/
  map_mul :
    ∀ (U : Cᵒᵖ) (n m : ι) (a : (𝒜 n).val.obj U) (b : (𝒜 m).val.obj U),
      (((hom (n + m)).val.app U).hom) (𝒜.mul U n m a b) =
        ℬ.mul U n m ((((hom n).val.app U).hom) a) ((((hom m).val.app U).hom) b)

/-- A graded algebra sheaf homomorphism evaluates degreewise. -/
instance gradedAlgebraSheafHomCoeFun {𝒪 : Sheaf J CommRingCat.{max u v}}
    (𝒜 ℬ : GradedAlgebraSheaf 𝒪 ι) :
    CoeFun (Hom 𝒜 ℬ) fun _ ↦ ∀ n : ι, 𝒜 n ⟶ ℬ n where
  coe f := f.hom

namespace Hom

end Hom

end GradedAlgebraSheaf

end

end SheafOfModules.RingedSite
