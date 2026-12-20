/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled epi and mono simplex morphisms

This file owns the coefficient-free indexing types of epimorphisms and monomorphisms in the
simplex category.  They are independent of any skeleton, coskeleton, or additive coefficient
category, so combinatorial consumers can import them without importing Kan extensions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace SimplexCategory

/-- Epimorphisms between two fixed objects of the simplex category. -/
@[stacks 0190 "epic simplex morphisms"]
abbrev EpiHom (X Y : SimplexCategory) := { f : X ⟶ Y // Epi f }

namespace EpiHom

/-- The underlying simplex morphism of a bundled epimorphism. -/
@[stacks 0190 "underlying epic simplex morphism"]
abbrev hom {X Y : SimplexCategory} (f : EpiHom X Y) : X ⟶ Y := f.1

/-- The underlying morphism of an `EpiHom` is an epimorphism. -/
@[stacks 0190 "epic simplex morphism instance"]
instance epi {X Y : SimplexCategory} (f : EpiHom X Y) : Epi f.hom := f.2

/-- Reverse an epic simplex morphism along the covariant simplex involution. -/
@[stacks 0192 "reversal of an epic simplex morphism"]
def rev {X Y : SimplexCategory} (f : EpiHom X Y) : EpiHom X Y :=
  ⟨SimplexCategory.rev.map f.hom, Functor.map_epi SimplexCategory.rev f.hom⟩

/-- Epic simplex morphisms between fixed endpoints form a finite type. -/
@[stacks 0190 "finiteness of epic simplex morphisms"]
noncomputable instance fintype (X Y : SimplexCategory) : Fintype (EpiHom X Y) :=
  Fintype.ofFinite _

/-- Precompose a bundled epimorphism when the composite is still epic. -/
@[stacks 0190 "partial precomposition of epic simplex morphisms"]
noncomputable def precomp {X Y Z : SimplexCategory} (a : EpiHom Y Z)
    (f : X ⟶ Y) : Option (EpiHom X Z) :=
  @dite _ (Epi (f ≫ a.hom)) (Classical.propDecidable _)
    (fun h ↦ some ⟨f ≫ a.hom, h⟩) (fun _ ↦ none)

end EpiHom

/-- Monomorphisms between two fixed objects of the simplex category. -/
@[stacks 0190 "monic simplex morphisms"]
abbrev MonoHom (X Y : SimplexCategory) := { f : X ⟶ Y // Mono f }

namespace MonoHom

/-- The underlying simplex morphism of a bundled monomorphism. -/
@[stacks 0190 "underlying monic simplex morphism"]
abbrev hom {X Y : SimplexCategory} (f : MonoHom X Y) : X ⟶ Y := f.1

/-- The underlying morphism of a `MonoHom` is a monomorphism. -/
@[stacks 0190 "monic simplex morphism instance"]
instance mono {X Y : SimplexCategory} (f : MonoHom X Y) : Mono f.hom := f.2

/-- Monic simplex morphisms between fixed endpoints form a finite type. -/
@[stacks 0190 "finiteness of monic simplex morphisms"]
noncomputable instance fintype (X Y : SimplexCategory) : Fintype (MonoHom X Y) :=
  Fintype.ofFinite _

/-- Postcompose a bundled monomorphism when the composite is still monic. -/
@[stacks 0190 "partial postcomposition of monic simplex morphisms"]
noncomputable def postcomp {X Y Z : SimplexCategory} (b : MonoHom X Y)
    (f : Y ⟶ Z) : Option (MonoHom X Z) :=
  @dite _ (Mono (b.hom ≫ f)) (Classical.propDecidable _)
    (fun h ↦ some ⟨b.hom ≫ f, h⟩) (fun _ ↦ none)

end MonoHom

end SimplexCategory
