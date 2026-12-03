# Graphs without a fixed non-bipartite subgraph (Erdős Problem 59)

[![CI](https://github.com/nyapicom/erdos59-efr/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos59-efr/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the theorem of Erdős, Frankl and Rödl (*The asymptotic number of graphs
not containing a fixed subgraph and a problem for hypergraphs having no exponent*, Graphs Combin. 2
(1986), 113–121): if `H` is not bipartite, the number of labelled graphs on `n` vertices which do
not contain `H` is at most

```text
2 ^ ((1 + ε) ex(n, H))
```

for every `ε > 0` and all large `n`.

| Lean | Statement | Source |
|---|---|---|
| `Erdos59EFR.erdos_frankl_rodl` | the bound above, for non-bipartite `H` | Erdős, Frankl, Rödl, *Graphs Combin.* (1986) |

The statement is `erdos_59.variants.erdos_frankl_rodl` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/59.lean),
with that repository's `numFree` repeated in `Challenge.lean` so that the statement depends on
Mathlib only.

## Files

- `Challenge.lean`: the definition (`numFree`) and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved.
- `Erdos59EFR/EFR.lean`: the lemmas (embedding into uniform pairs, approximation by blow-ups,
  counting, Turán and the numerical bound).
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

Let `r + 1 = χ(H) ≥ 3` and `t = |V(H)|`, so `H ⊑ K_{r+1}(t)` and `H` is not `r`-colourable.

1. **Embedding.** If `V₀, …, V_r` are large and pairwise `δ`-uniform with density at least `d`
   (`δ` small in terms of `d, r, t`), a graph contains `K_{r+1}(t)`: greedily pick `t` vertices of
   `V₀` with a large common neighbourhood in every other part, and recurse.
2. **Approximation.** By the regularity lemma, every `H`-free graph on `Fin n` is, up to `γ n²`
   edges, contained in a blow-up `R.comap f` of a graph `R` on `M` labels (`M` depends on `γ` only),
   and `R` is `K_{r+1}`-free by step 1.
3. **Counting.** The blow-up is `K_{r+1}`-free, so it has at most `ex(n, K_{r+1}) ≤ ex(n, H)` edges
   (Turán's graph is `r`-colourable). Hence the number of `H`-free graphs is at most
   `M^n 2^(M²) 2^ex(n,H) (1/γ)^(γn²) (1/(1-γ))^(n²)`.
4. **Numerics.** `ex(n, H) ≥ n²/4 - 1` (a complete bipartite graph is `H`-free), so for `γ` small
   and `n` large the bound is at most `2^((1+ε) ex(n, H))`.

## Provenance

Written by Claude Opus 5.5 (Anthropic), as an agent in Claude Code, while dogfooding Aquifer,
a store of Lean-verified results for AI provers; the repository is maintained by nyapicom.
See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's kernel
checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
