/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.CohenMacaulay
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian

/-!
# Cohen–Macaulay morphisms of algebraic spaces

Pointwise Cohen–Macaulayness is flatness together with Cohen–Macaulay fibre
stalks on an étale scheme square. Global Cohen–Macaulayness is the corresponding
pointwise property and can be characterized by geometric fibre rings.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MorphismProperty
open Scheme.Germ.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CohenMacaulayAt

end CohenMacaulayAt

namespace CohenMacaulay

end CohenMacaulay

namespace fibersCohenMacaulay

end fibersCohenMacaulay

end AlgebraicGeometry.AlgebraicSpace
