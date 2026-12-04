/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.SectionsComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Category.Ring.Commutative

/-!
# Imports for scalar comparison of derived global sections

This module gathers the imports for comparing derived module global sections
along a morphism of ringed topoi with change of scalars along the induced
homomorphism of global section rings. It re-exports the derived adjunction
interfaces for sheaves of modules and for extension and restriction of scalars
over commutative rings.
-/

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace RingedSite.ToposHom

-- Local instance justification (defeq pin): scalar comparisons must retain the canonical Hom.ModuleDerived localization used by the derived adjunction.

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.ToposHom
