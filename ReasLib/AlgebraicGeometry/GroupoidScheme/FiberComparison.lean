/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.LocalIsomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.RepresentedBy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small

/-!
# Imports for fiber comparisons in groupoid schemes

This module re-exports scheme fibers, groupoid schemes, and the small
standard sites of schemes. It also brings together the APIs for local
isomorphisms, flatness, and representatives of morphisms of scheme germs.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

end AlgebraicGeometry.GroupoidScheme
