/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

open CategoryTheory Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

#check (AlgebraicGeometry.Scheme.Over.liftPair :
    {S : Scheme.{u}} → {F G : (Over S)ᵒᵖ ⥤ Type v} → (F ⟶ G) →
      {T T' : Over S} → (T ⟶ T') → F.obj (op T') → F.obj (op T) × G.obj (op T'))

#check (AlgebraicGeometry.Scheme.Over.FormallySmooth :
    {S : Scheme.{u}} → {F G : (Over S)ᵒᵖ ⥤ Type v} → (F ⟶ G) → Prop)

#check (AlgebraicGeometry.Scheme.Over.FormallyEtale :
    {S : Scheme.{u}} → {F G : (Over S)ᵒᵖ ⥤ Type v} → (F ⟶ G) → Prop)

#check (AlgebraicGeometry.Scheme.Over.FormallyUnramified :
    {S : Scheme.{u}} → {F G : (Over S)ᵒᵖ ⥤ Type v} → (F ⟶ G) → Prop)

end AlgebraicGeometry.Scheme.Over
