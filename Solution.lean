/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Complete, zero-`sorry`, zero-`native_decide` proofs over stock Mathlib `v4.36.0` for:
  1. `SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge`
     (Becher–Hoffmann 2004, Proposition 4.5)
  2. `Arxiv.«0805.3777».isGenericRank_matrix`
     (Friedland 2012, generic CP-rank of 2-tensors / matrices)
-/
module

public import UpstreamDefs
import MilnorK2Proof
import MatrixGenericRankProof

@[expose] public section

open MilnorK

namespace SymbolLengthMilnorKTheory

theorem symbol_length_problem.variants.degree_two_ge (m : ℕ) (hm : 1 ≤ m) (p : ℕ)
    (hp : p.Prime) :
    ∀ k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p 2, m - 1 ≤ k :=
  MilnorK2Proof.degree_two_ge_proof m hm p hp

end SymbolLengthMilnorKTheory

namespace Arxiv.«0805.3777»

theorem isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n) :=
  MatrixGenericRankProof.isGenericRank_matrix_proof m n

end Arxiv.«0805.3777»
