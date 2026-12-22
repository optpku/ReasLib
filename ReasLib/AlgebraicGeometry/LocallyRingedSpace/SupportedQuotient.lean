/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Kernel
public import ReasLib.Topology.Sheaf.Support
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally ringed spaces carried by supported quotient sheaves

For a locally surjective map `𝒪_X ⟶ 𝒜`, the quotient is restricted to its
closed support. The carrier, sheaf, and morphism are explicit data; local-ring
and functoriality assertions are isolated as proof obligations.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient

/-- A locally surjective quotient presentation of the structure sheaf of a locally ringed
space. -/
@[stacks 01HM "supported quotient presentation"]
structure Presentation (X : LocallyRingedSpace.{u}) where
  /-- The quotient sheaf of commutative rings. -/
  sheaf : TopCat.Sheaf CommRingCat.{u} X.toTopCat
  /-- The quotient map from the structure sheaf. -/
  projection : X.𝒪 ⟶ sheaf
  /-- The quotient map is locally surjective. -/
  [locallySurjective : Sheaf.IsLocallySurjective projection]

/-- The underlying sheaf of rings whose support carries the quotient. -/
@[stacks 01HM "supported quotient underlying ring sheaf"]
abbrev underlyingRingSheaf {X : LocallyRingedSpace.{u}} (Q : Presentation X) :=
  CategoryTheory.Sheaf.ringSheafOfComm (J := Opens.grothendieckTopology X.toTopCat) Q.sheaf

/-- The support of a quotient sheaf. -/
@[stacks 01HM "support of a quotient sheaf"]
abbrev support {X : LocallyRingedSpace.{u}} (Q : Presentation X) : Set X :=
  TopCat.Sheaf.ringSheafSupport (underlyingRingSheaf Q)

/-- The support equipped with its subspace topology. -/
@[stacks 01HM "supported quotient support carrier"]
abbrev carrier {X : LocallyRingedSpace.{u}} (Q : Presentation X) : TopCat.{u} :=
  TopCat.of (support Q)

/-- The inclusion of the support into the ambient topological space. -/
@[stacks 01HM "inclusion of the quotient support"]
def inclusion {X : LocallyRingedSpace.{u}} (Q : Presentation X) :
    carrier Q ⟶ X.toTopCat :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The quotient sheaf restricted to its support. -/
@[stacks 01HM "structure sheaf on the quotient support"]
abbrev structureSheaf {X : LocallyRingedSpace.{u}} (Q : Presentation X) :
    TopCat.Sheaf CommRingCat.{u} (carrier Q) :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (inclusion Q)).obj Q.sheaf

/-- The canonical map from a quotient sheaf to the pushforward of its restriction to the
support. -/
@[stacks 01HM "quotient sheaf support comparison"]
noncomputable def pushforwardComparison
    {X : LocallyRingedSpace.{u}} (Q : Presentation X) :
    Q.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} (inclusion Q)).obj
        (structureSheaf Q) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (inclusion Q)).unit.app Q.sheaf

end AlgebraicGeometry.LocallyRingedSpace.SupportedQuotient
