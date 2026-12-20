/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation
public import ReasLib.CategoryTheory.Linear.Functor

/-!
# Obstruction theories for categories fibred in groupoids

An obstruction theory on a category fibred in groupoids over `(Sch/S)_fppf`
is additional data: `A`-linear functors of obstruction modules, functoriality
maps along change of rings/modules/restriction, and obstruction classes for
deformation situations, subject to functoriality, naturality, and the lifting
criterion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

/-- A triple `(x, A, M)` consisting of an object over `Spec(A) → S` and an
`A`-module. -/
structure ObstructionTriple (X : GroupoidsOver S) extends ObjectOverSpec X where
  /-- The `A`-module `M`. -/
  M : ModuleCat.{u} toCommRingCat

namespace ObstructionTriple

variable {X : GroupoidsOver S}

/-- Package an object over `Spec(A)` with an `A`-module as an obstruction
triple. -/
def of (ξ : ObjectOverSpec X) (M : ModuleCat.{u} ξ.carrier) : ObstructionTriple X where
  toObjectOverSpec := ξ
  M := M

/-- A morphism of triples along `A → B`: a morphism of objects over spectra
together with an `A`-linear map `M → N` after restriction of scalars. -/
structure Hom (ξ η : ObstructionTriple X)
    extends ObjectOverSpec.Hom ξ.toObjectOverSpec η.toObjectOverSpec where
  /-- The `A`-linear map `M → N` after restriction of scalars along `A → B`. -/
  toModule : ξ.M ⟶ (ModuleCat.restrictScalars toRingHom).obj η.M

/-- Package a morphism of objects over spectra and an `A`-linear module map as
a morphism of obstruction triples. -/
def Hom.of {ξ η : ObstructionTriple X}
    (toHom : ObjectOverSpec.Hom ξ.toObjectOverSpec η.toObjectOverSpec)
    (toModule : ξ.M ⟶ (ModuleCat.restrictScalars toHom.toRingHom).obj η.M) :
    Hom ξ η where
  toHom := toHom
  toModule := toModule

end ObstructionTriple

namespace DeformationSituation

variable {X : GroupoidsOver S}

end DeformationSituation

namespace ObstructionTheory

variable {X : GroupoidsOver S}

end ObstructionTheory

end AlgebraicGeometry.GroupoidsOver
