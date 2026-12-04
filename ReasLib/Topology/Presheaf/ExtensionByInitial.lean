/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.ExtensionByInitial.Basic
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Functor
public import ReasLib.Topology.Presheaf.ExtensionByInitial.Properties

/-!
# Presheaf extension by an initial object

This module re-exports the construction of extension along an open inclusion. On an
open contained in the subspace, the extension uses the original sections, and on
every other open it takes the initial object. The imports also cover the presheaf
functor notation and the properties of extension along the inclusion.
-/
