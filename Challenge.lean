module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 59: the Erdős–Frankl–Rödl theorem

Erdős, Frankl and Rödl (*The asymptotic number of graphs not containing a fixed subgraph and a
problem for hypergraphs having no exponent*, Graphs Combin. 2 (1986), 113–121) proved that if `H`
is not bipartite, the number of labelled graphs on `n` vertices which do not contain `H` is at most
`2 ^ ((1 + o(1)) ex(n, H))` (erdosproblems.com/59).

The statement is `Erdos59.erdos_59.variants.erdos_frankl_rodl` of
google-deepmind/formal-conjectures, with that repository's `Erdos59.numFree` repeated below so that
it depends on Mathlib only.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos59EFR

/-- `numFree H n` is the number of labelled graphs on the vertex set `Fin n` which do not
contain `H` as a subgraph. -/
noncomputable def numFree {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) | H.Free G}.ncard

/-- **Erdős–Frankl–Rödl (1986).** If `H` is not bipartite, the number of `H`-free graphs on
`Fin n` is at most `2 ^ ((1 + ε) ex(n, H))` for every `ε > 0` and all large `n`. -/
theorem erdos_frankl_rodl {k : ℕ} (H : SimpleGraph (Fin k)) (hH : ¬ H.IsBipartite) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (numFree H n : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (extremalNumber n H : ℝ)) := by
  sorry

end Erdos59EFR
