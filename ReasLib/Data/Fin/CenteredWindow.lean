/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

/-!
# Centered windows and circulant indexing

For positive `n`, `Fin.centeredWindowIndex` maps the signed offsets from
`-(n - 1)` to `n - 1` into a window of length `2 * n - 1`. It returns
`none` outside that range and for all offsets when `n = 0`.

On the doubled grid, `Fin.circulantEmbeddingIndex` places the nonnegative
offsets first and the wrapped negative offsets last. The intervening index
`n` returns `none` to mark the zero-padding position.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

namespace Fin

/-- Look up a signed offset in a centered window of length `2 * n - 1`.
For `n > 0`, offsets in `[-(n - 1), n - 1]` map to their position after adding
`n - 1`. The lookup returns `none` outside that range and for every offset when `n = 0`. -/
@[expose] def centeredWindowIndex (n : ℕ) (d : ℤ) : Option (Fin (2 * n - 1)) :=
  let k := d + (n - 1 : ℤ)
  if hk : 0 ≤ k ∧ k < 2 * n - 1 then
    some ⟨Int.toNat k, by
      have hk0 : 0 ≤ k := hk.1
      have hk1 : k < 2 * n - 1 := hk.2
      have hcast : (Int.toNat k : ℤ) = k := Int.toNat_of_nonneg hk0
      omega⟩
  else
    none

/-- Look up the centered-window coordinate at an index of the doubled circulant grid.
Indices below `n` represent nonnegative offsets, index `n` returns `none` for zero padding,
and indices above `n` represent negative offsets wrapped to the end of the grid. -/
@[expose] def circulantEmbeddingIndex (n : ℕ) (i : Fin (2 * n)) :
    Option (Fin (2 * n - 1)) :=
  if hi : (i : ℕ) < n then
    some ⟨i.1 + (n - 1), by
      omega⟩
  else if hmid : (i : ℕ) = n then
    none
  else
    some ⟨i.1 - (n + 1), by
      omega⟩

end Fin
