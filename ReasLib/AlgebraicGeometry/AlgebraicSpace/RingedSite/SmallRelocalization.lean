/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.CategoryTheory.Sites.Over.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SmallLocalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Relocalization
public import ReasLib.CategoryTheory.Equivalence.TransferSquare
public import ReasLib.CategoryTheory.Sites.Localization.Subcanonical

/-!
# Relocalization and the small étale site of an algebraic space

This module reexports the small étale localization and spaces-étale relocalization modules
for algebraic spaces. It also gathers the categorical ingredients for comparing direct images
on slice sites, including mates of adjunctions and the transport of commutative squares
along equivalences.
-/

public section

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open RingedSite.ToposHom
open CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {U V : Over S} {X Y : AlgebraicSpace S}
variable (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
variable [Etale p] [Etale q]

end AlgebraicGeometry.AlgebraicSpace

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace.Relocalization

variable {S : Scheme.{u}}

variable {X : AlgebraicSpace S} {U : Over S} (p : ofOver U ⟶ X) [Etale p]

variable {V : Over S} {Y : AlgebraicSpace S}
variable (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y) [Etale q]

end AlgebraicGeometry.AlgebraicSpace.Relocalization

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.AlgebraicSpace.Relocalization

variable {S : Scheme.{u}}

variable {U V : Over S} {X Y : AlgebraicSpace S}
variable (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
variable [Etale p] [Etale q]

end AlgebraicGeometry.AlgebraicSpace.Relocalization

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace.Relocalization

variable {S : Scheme.{u}} {U V : Over S} {X Y : AlgebraicSpace S}
variable (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
variable [Etale p] [Etale q]
variable (hcomm : p ≫ f = g ≫ q)

end AlgebraicGeometry.AlgebraicSpace.Relocalization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.GrothendieckTopology
open RingedSite.ToposHom

namespace AlgebraicGeometry.AlgebraicSpace.Relocalization

variable {S : Scheme.{u}} {U V : Over S} {X Y : AlgebraicSpace S}
variable (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
variable [Etale p] [Etale q]
variable (hcomm : p ≫ f = g ≫ q)

end AlgebraicGeometry.AlgebraicSpace.Relocalization

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {U V : Over S} {X Y : AlgebraicSpace S}
variable (p : ofOver U ⟶ X) (g : ofOver U ⟶ ofOver V) (f : X ⟶ Y) (q : ofOver V ⟶ Y)
variable [Etale p] [Etale q]

end AlgebraicGeometry.AlgebraicSpace
