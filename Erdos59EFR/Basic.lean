module

public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Counting `H`-free graphs

The definition used by the advertised statement in `Challenge.lean`, repeated here so that the
proof development can use it. It agrees verbatim with the one in `Challenge.lean` (Comparator
checks this) and with `Erdos59.numFree` of google-deepmind/formal-conjectures.
-/

@[expose] public section

open SimpleGraph

namespace Erdos59EFR

/-- `numFree H n` is the number of labelled graphs on the vertex set `Fin n` which do not
contain `H` as a subgraph. -/
noncomputable def numFree {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) : ℕ :=
  {G : SimpleGraph (Fin n) | H.Free G}.ncard

end Erdos59EFR
