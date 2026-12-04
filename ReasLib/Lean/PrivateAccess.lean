/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Referring to private Lean declarations by name

The term macro `target_private%` turns a string containing a fully qualified
internal Lean name into an identifier. It splits the string at dots and
builds a `Lean.Name`, using numeric components for parts that parse as
natural numbers.
-/
