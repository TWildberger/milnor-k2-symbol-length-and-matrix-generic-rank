/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Compile-time axiom and kernel `Expr` parity audit (`Challenge` vs `Solution`,
`0 sorryAx`, `0 Lean.ofReduceBool`).
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge,
    ``Arxiv.«0805.3777».isGenericRank_matrix
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let envS ← getEnv
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := `Challenge }] {}
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    let some ciS := envS.find? thm
      | throwError m!"Missing {thm} in Solution environment"
    let some ciC := envC.find? thm
      | throwError m!"Missing {thm} in Challenge environment"
    if ciC.levelParams != ciS.levelParams then
      throwError m!"LevelParams mismatch for {thm}: {ciC.levelParams} vs {ciS.levelParams}"
    if !(ciC.type == ciS.type) then
      throwError m!"Kernel Expr type mismatch for {thm}:\nChallenge: {ciC.type}\nSolution:  {ciS.type}"
  logInfo "[AUDIT PASS] Both theorems verified: exact Challenge/Solution kernel Expr type parity and standard axioms only."

#check SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge
#check Arxiv.«0805.3777».isGenericRank_matrix
#print axioms SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge
#print axioms Arxiv.«0805.3777».isGenericRank_matrix
