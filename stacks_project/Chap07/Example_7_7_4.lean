/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.Topology.Category.TopCat.GenericPoint

@[expose] public section

/-
Example 7.7.4: adjoining a generic point to `X` produces the space
`TopCat.GenericPoint.extension X`, whose nonempty opens are the basic opens
`U ∪ {none}`. Its opens basis presents the corresponding modified site.
-/

