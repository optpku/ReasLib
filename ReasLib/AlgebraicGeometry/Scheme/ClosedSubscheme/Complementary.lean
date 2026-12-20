/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union

/-!
# Complementary closures of closed subschemes

The complementary closure of a closed subscheme is the scheme-theoretic closure
of its open complement. This module defines its canonical closed immersion into
the ambient scheme and describes its scheme-theoretic intersection with the original
closed subscheme. The sum of the two defining ideals gives the intersection's
structure module on the ambient scheme, and pulling back the ideals gives the
intersection ideal on either closed subscheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The scheme-theoretic closure in `X` of the open complement of a closed immersion. -/
noncomputable abbrev complementaryClosure {X Y : Scheme.{u}} (i : Y ⟶ X) : Scheme.{u} :=
  schemeTheoreticClosure (i.ker.openComplement)

/-- The canonical closed immersion of the complementary closure into the ambient scheme. -/
noncomputable abbrev complementaryClosureι {X Y : Scheme.{u}}
    (i : Y ⟶ X) : complementaryClosure i ⟶ X :=
  schemeTheoreticClosureι (i.ker.openComplement)

/-- The structure module on the scheme-theoretic intersection of a closed immersion and its
complementary closure, pushed forward to the ambient scheme. -/
noncomputable abbrev complementaryIntersectionStructureSheaf
    {X Y : Scheme.{u}} (i : Y ⟶ X) : X.Modules :=
  closedSubschemeStructureSheafOn
    (i.ker ⊔ (complementaryClosureι i).ker)

/-- The ideal sheaf of the intersection in the complementary closure. -/
noncomputable abbrev idealOnComplementaryClosure {X Y : Scheme.{u}} (i : Y ⟶ X) :
    (complementaryClosure i).IdealSheafData :=
  i.ker.comap (complementaryClosureι i)

/-- The ideal sheaf of the intersection in the original closed subscheme. -/
noncomputable abbrev idealOnClosedSubscheme {X Y : Scheme.{u}} (i : Y ⟶ X) :
    Y.IdealSheafData :=
  (complementaryClosureι i).ker.comap i

/-- The complementary closure inclusion is a canonical closed immersion. -/
instance complementaryClosure_isClosedImmersion {X Y : Scheme.{u}} (i : Y ⟶ X) :
    IsClosedImmersion (complementaryClosureι i) :=
  inferInstanceAs (IsClosedImmersion
    (schemeTheoreticClosureIdeal (i.ker.openComplement)).subschemeι)

end AlgebraicGeometry.Scheme

end
