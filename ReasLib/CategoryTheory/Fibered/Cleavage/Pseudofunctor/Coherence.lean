/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso

@[expose] public section

/-!
# Coherence for the pseudofunctor associated to a cleavage

These are the three proof-valued obligations needed to assemble the chosen reindexing
functors and their canonical comparison isomorphisms into a pseudofunctor.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

/- Proof strategy: use `Cat.Hom₂.ext` objectwise and postcompose with the chosen cartesian
arrow. Successively rewrite with `Reindex.compIsoApp.hom.fac`, its inverse orientation, and
`reindexMap.fac`; the remaining equality is transport along `Category.assoc`. -/

/- Proof strategy: use `Cat.Hom₂.ext` and `cartesianHom.ext`; after postcomposition,
`reindexMap.fac`, `Reindex.idIsoApp.inv.eq_cartesianHom`, and
`Reindex.compIsoApp.hom.fac` identify both sides with the same chosen pullback arrow. -/

/- Proof strategy: argue as for the left unit, now using the right-whiskered unit component.
The factorization API reduces both sides to the cartesian arrow over
`𝟙 (unop V) ≫ f.unop`, and `Category.comp_id` supplies the final transport. -/

end Functor.Cleavage

end CategoryTheory
