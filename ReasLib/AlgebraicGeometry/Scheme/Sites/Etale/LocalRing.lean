/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Topology.Category.TopCat.OpenNhds

/-!
# Local rings on the small étale site

`Etale.stalkRing` takes the stalk of the small étale structure sheaf at a
point valued in a separably closed field, using the ring of global functions
on each étale neighborhood. `etaleLocalRing` specializes this construction
to a geometric point by using the separable closedness of its algebraically
closed field.
-/

open CategoryTheory Limits Opposite
open AlgebraicGeometry
open TopologicalSpace

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace Etale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The stalk ring of the small étale structure sheaf at a separably closed field-valued point. -/
noncomputable abbrev stalkRing (point : Spec (.of Ω) ⟶ S) : Type u :=
  ((@pointSmallEtale S Ω inferInstance inferInstance point).presheafFiber :
      (S.Etaleᵒᵖ ⥤ RingCat) ⥤ RingCat).obj
    ((Scheme.smallEtaleToScheme S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat)

end Etale

/-- The étale local ring of a scheme at a geometric point is its small-étale stalk ring. -/
noncomputable abbrev etaleLocalRing (S : Scheme.{u}) (s : GeometricPoint S) : Type u :=
  @Etale.stalkRing S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom

namespace Etale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

end Etale

end AlgebraicGeometry.Scheme
