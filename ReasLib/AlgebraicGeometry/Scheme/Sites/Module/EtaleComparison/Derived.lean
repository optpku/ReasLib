/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.EtaleComparison

/-!
# Derived comparison for modules on étale sites

This module brings together the comparison machinery for derived categories
of modules on ringed sites and the étale comparison for schemes. The latter
includes the map on module sections obtained by pulling an étale object
back along a morphism of base schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.StandardTopology
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.ModuleComparison

end AlgebraicGeometry.Scheme.Etale.ModuleComparison

