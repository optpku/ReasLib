/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InvertiblePullback

/-!
# Pullback of meromorphic sections

A morphism of locally ringed spaces that preserves meromorphic denominators induces pullback on
meromorphic functions and on meromorphic sections. The comparison with extension of scalars also
shows that regular meromorphic sections of invertible modules remain regular after pullback.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open Opposite
open SheafOfModules.RingedSite
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{u}}

namespace Hom

end Hom

namespace IsRegularMeromorphicSection

end IsRegularMeromorphicSection

end AlgebraicGeometry.LocallyRingedSpace
