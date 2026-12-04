/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenSquare
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

/-!
# Affine restriction of relative dualizing complexes

This module brings together affine open squares, relative dualizing complexes,
derived global sections, and pullback for complexes with quasicoherent
cohomology. The setup considers a flat, locally finitely presented morphism
whose diagonal is a closed immersion into an open of the fiber square.
Affine restriction is the setting for comparing the geometry of this diagonal
with the corresponding constructions for rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

variable {X S : Scheme.{u}} {f : X ⟶ S}
variable [Flat f] [LocallyOfFinitePresentation f]

variable {W : (pullback f f).Opens} {δ : X ⟶ W.toScheme} [IsClosedImmersion δ]
variable {hδ : δ ≫ W.ι = pullback.diagonal f}
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable [MonoidalCategory (RingedSpace.ModuleDerived W.toScheme.toRingedSpace)]

variable {H : MonoidalClosed (RingedSpace.ModuleDerived W.toScheme.toRingedSpace)}

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
