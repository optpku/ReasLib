/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import Lean

/-! An elaboration command for naming the exact entries of a finite rational
table. Evaluation supplies the rational literals, and each emitted theorem
is proved by `rfl`. -/

public meta section

open Lean Elab Command Meta

namespace ADMM.FiniteMemory.Reconstruction

private inductive LookupIndex where
  | scalar (size : Nat)
  | paired (size : Nat)
  | optional (size : Nat)

private def LookupIndex.cardinality : LookupIndex → Nat
  | .scalar n => n
  | .paired n => 2 * n
  | .optional n => n + 1

private def numeral (n : Nat) : Term :=
  ⟨Syntax.mkNumLit (toString n)⟩

private def LookupIndex.argument (shape : LookupIndex) (index : Nat) : MacroM Term :=
  match shape with
  | .scalar _ => pure (numeral index)
  | .paired _ => `(($(numeral (index / 2)), $(numeral (index % 2))))
  | .optional _ =>
    match index with
    | 0 => `(none)
    | n + 1 => `(some $(numeral n))

private def LookupIndex.display (shape : LookupIndex) (index : Nat) : String :=
  match shape with
  | .scalar _ => toString index
  | .paired _ => s!"({index / 2}, {index % 2})"
  | .optional _ => if index == 0 then "none" else s!"some {index - 1}"

private def readSize (e : Expr) : MetaM Nat := do
  let some n ← getNatValue? (← whnf e)
    | throwError "expected a concrete finite index size, got {e}"
  pure n

private def lookupIndex (type : Expr) : MetaM LookupIndex := do
  match_expr (← whnf type) with
  | Fin n => .scalar <$> readSize n
  | Prod a b =>
    let_expr Fin n := a | throwError "expected a paired finite index, got {type}"
    unless ← isDefEq b (mkApp (mkConst ``Fin) (mkNatLit 2)) do
      throwError "expected a paired index with two scalar coordinates, got {type}"
    .paired <$> readSize n
  | Option a =>
    let_expr Fin n := a | throwError "expected an optional finite index, got {type}"
    .optional <$> readSize n
  | _ => throwError "unsupported lookup index type {type}"

private def rationalLiteral (q : Rat) : MacroM Term := do
  let magnitude := numeral q.num.natAbs
  let numerator ← if q.num < 0 then `(-$magnitude) else pure magnitude
  if q.den == 1 then pure numerator else `($numerator / $(numeral q.den))

/-- Generate named lemmas for a finite rational vector or matrix.
The index types determine the scalar order. The stem and first index are
separated by an underscore unless `joined` is specified. Each displayed
value is proved by kernel reduction. -/
elab "generate_rational_lookups " stem:ident joined:(" joined")? " from " table:term
    " with_doc " documentation:str : command => do
  let ns ← getCurrNamespace
  let separator := if joined.isSome then "" else "_"
  liftTermElabM do
    let fn ← Term.elabTermAndSynthesize table none
    let rat := mkConst ``Rat
    -- Elaborate each coordinate only once, sharing it across the whole table.
    let coordinates (type : Expr) := do
      let shape ← lookupIndex type
      let args ← (Array.range shape.cardinality).mapM fun i => do
        Term.elabTermAndSynthesize (← liftMacroM (shape.argument i)) (some type)
      return (shape, args)
    let (rowShape, rows, columnShape, columns) ←
      forallBoundedTelescope (← inferType fn) (some 2) (whnfType := true) fun args result => do
        let some first := args[0]?
          | throwErrorAt table "expected a rational table with an index"
        unless ← isDefEq result rat do
          throwErrorAt table "expected rational entries, got {result}"
        let (shape, rows) ← coordinates (← inferType first)
        if let some second := args[1]? then
          let (cols, indices) ← coordinates (← inferType second)
          return (shape, rows, some cols, indices)
        return (shape, rows, none, #[])
    let entries := rows.flatMap fun row =>
      let f := mkApp fn row
      if columnShape.isSome then columns.map (mkApp f) else #[f]
    let values ← unsafe Meta.evalExpr (Array Rat)
      (mkApp (mkConst ``Array [Level.zero]) rat) (← mkArrayLit rat entries.toList)
    let width := max 1 columns.size
    for index in [:entries.size] do
      let i := index / width
      let j := index % width
      let suffix := if columnShape.isSome then s!"{i}_{j}" else toString i
      let name := ns ++ Name.mkSimple s!"{stem.getId}{separator}{suffix}"
      let lhs := entries[index]!
      let rhs ← Term.elabTermAndSynthesize (← liftMacroM (rationalLiteral values[index]!)) (some rat)
      -- The kernel checks every literal against the original table by reflexivity.
      addDecl (.thmDecl { name, levelParams := [], type := ← mkEq lhs rhs, value := ← mkEqRefl lhs })
      let doc := documentation.getString.replace "{row}" (rowShape.display i)
      let doc := match columnShape with
        | none => doc
        | some shape => doc.replace "{column}" (shape.display j)
      addDocStringCore name doc

end ADMM.FiniteMemory.Reconstruction
