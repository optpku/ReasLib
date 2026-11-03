/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Enriched

/-!
# Derived enriched representable functors for algebra-sheaf complexes

This leaf specializes the coefficient-generic enriched representable construction to the
canonical derived category of modules over a sheaf of commutative `R`-algebras.  It owns the
right-derived functor with its `endDGA K`-module structure and its comparison unit.  Constructing
the tensor-representable adjunction additionally uses the sectionwise currying equivalence owned by
the sibling `TensorWithObject.Adjunction` leaf; the derived adjunction itself is exported by
`TensorWithObject.Derived.Adjunction`.
-/

@[expose] public section

noncomputable section

universe r u v w z g

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject.Derived

-- Use the existing standard localization for the actual underlying ring-sheaf carrier.

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

section Checks

variable (K : Complex.{r, u, v, w, max u z} O) 

end Checks

end SheafOfModules.CommAlg.TensorWithObject.Derived
