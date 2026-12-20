/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Quasi-finite morphisms of algebraic spaces

A quasi-finite morphism is of finite type and chartwise locally quasi-finite.
The chartwise locally quasi-finite predicate alone does not require local finite
type; the finite-type condition supplies this requirement and quasi-compactness.
The conjunction of local finite type and chartwise local quasi-finiteness has an
étale scheme-square characterization. Quasi-finiteness at a point means that
this conjunction holds after restriction to an open neighbourhood of the point.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is quasi-finite if it is of finite type and
locally quasi-finite. -/
class QuasiFinite {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop
    extends FiniteType f where
  /-- A quasi-finite morphism is locally quasi-finite. -/
  [locallyQuasiFinite : LocallyQuasiFinite f]

/-- A morphism of algebraic spaces is quasi-finite if and only if it is of
finite type and locally quasi-finite. -/
theorem quasiFinite_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : QuasiFinite f ↔ FiniteType f ∧ LocallyQuasiFinite f :=
  ⟨fun h ↦ ⟨h.toFiniteType, h.locallyQuasiFinite⟩,
    fun ⟨hft, hlq⟩ ↦ { toFiniteType := hft, locallyQuasiFinite := hlq }⟩

namespace QuasiFinite

/-- A finite type locally quasi-finite morphism of algebraic spaces is
quasi-finite. -/
instance instOfFiniteTypeLocallyQuasiFinite {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [FiniteType f]
    [LocallyQuasiFinite f] : QuasiFinite f where
  toFiniteType := inferInstance
  locallyQuasiFinite := inferInstance

end QuasiFinite

namespace FiniteType

namespace QuasiFiniteAt

end QuasiFiniteAt

end FiniteType

end AlgebraicGeometry.AlgebraicSpace
