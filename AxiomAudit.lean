/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List Name := [`DiscreteEntropy, `Entropy, `SPLP, `Foundations]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    if roots.contains modName.getRoot then
      if info.isUnsafe then
        throwError "Unsafe project declaration: {name}"
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      checked := checked + 1
      match info with
      | .thmInfo _ => theorems := theorems + 1
      | _ => pure ()
  if checked = 0 then
    throwError "No project declarations were audited"
  logInfo m!"AXIOM AUDIT PASS: {checked} project declarations, {theorems} theorem declarations; allowed axioms only: {allowed}"
