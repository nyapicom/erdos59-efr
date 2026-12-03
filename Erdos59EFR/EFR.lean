module

public import Erdos59EFR.Basic
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Finset.CastCard

/-!
# The Erdős–Frankl–Rödl bound: lemmas

Proof sketch (Erdős–Frankl–Rödl 1986, via Szemerédi's regularity lemma).
Let `r + 1 = χ(H) ≥ 3` (`H` is not bipartite) and `t = k`, so `H ⊑ K := K_{r+1}(t)`
(`completeEquipartiteGraph (r+1) t`) and `H` is not `r`-colourable.

* (A) Key lemma: if `V₀, …, V_r` are large and pairwise `δ`-uniform with density `≥ d` (`δ` small
  in terms of `d, r, t`), then `G` contains `K_{r+1}(t)`. Greedy: pick `t` vertices of `V₀` whose
  common neighbourhood in every other `Vⱼ` has size `≥ (d - δ)^t |Vⱼ|` (few bad vertices, A1),
  then recurse on the common neighbourhoods, which are still uniform and dense (A2).
* (B) For `H`-free `G` on `Fin n`: a regularity partition `P` (`≤ M` parts) and the reduced graph
  `G'` (uniform, dense pairs only) misses `≤ γ n²` edges of `G`. Label the parts by
  `f : Fin n → Fin M` and let `R` join two labels when their parts are uniform and dense. `R` is
  `K_{r+1}`-free by (A), and `G' ≤ R.comap f`.
* (C) `R.comap f` is `K_{r+1}`-free, so it has `≤ ex(n, K_{r+1})` edges.
* (D) So `numFree H n ≤ M^n · 2^(M²) · 2^ex(n,K_{r+1}) · ∑_{j ≤ γn²} C(n², j)`.
* (E) `∑_{j ≤ q} C(N, j) ≤ (1/γ)^q (1/(1-γ))^N` for `γ ≤ 1/2`.
* (F) `ex(n, K_{r+1}) = e(Turán(n, r)) ≤ ex(n, H)` (Turán's graph is `r`-colourable), and
  `ex(n, H) ≥ n²/4 - 1` (a complete bipartite graph is `H`-free).
* (G) `n log M + M² + (γ log(1/γ) + log(1/(1-γ))) n² ≤ ε (n²/4 - 1)` for `γ` small, `n` large.

Written with Claude (Anthropic) in the Aquifer project (2026-12).
-/

public section

namespace Erdos59EFR

open Finset Filter SimpleGraph

/-! ### (A) Embedding a complete equipartite graph into uniform dense pairs -/

/-- The number of edges between `s` and `t` is the sum over `x ∈ s` of the number of
neighbours of `x` in `t`. -/
lemma card_interedges_eq_sum {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (s t : Finset α) : #(G.interedges s t) = ∑ x ∈ s, #{y ∈ t | G.Adj x y} := by
  rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- (A1) Few bad vertices: if `(X, Y)` is `δ`-uniform with density at least `d` and `Y' ⊆ Y` has
at least `δ |Y|` elements, at most `δ |X|` vertices of `X` have fewer than `(d - δ) |Y'|`
neighbours in `Y'`. -/
lemma card_bad_lt {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y Y' : Finset α} {δ d : ℝ} (hδ : 0 < δ) (hu : G.IsUniform δ X Y)
    (hd : d ≤ G.edgeDensity X Y) (hY' : Y' ⊆ Y) (hcard : δ * #Y ≤ #Y') :
    (#{x ∈ X | (#{y ∈ Y' | G.Adj x y} : ℝ) < (d - δ) * #Y'} : ℝ) ≤ δ * #X := by
  set B := {x ∈ X | (#{y ∈ Y' | G.Adj x y} : ℝ) < (d - δ) * #Y'} with hBdef
  by_contra h
  rw [not_le] at h
  have hBX : B ⊆ X := filter_subset _ _
  have hB := hu hBX hY' (by linarith) (by linarith)
  have hBpos : (0 : ℝ) < #B := lt_of_le_of_lt (by positivity) h
  have hBne : B.Nonempty := card_pos.1 (by exact_mod_cast hBpos)
  obtain ⟨x₀, hx₀⟩ := hBne
  have hx₀' := (mem_filter.1 hx₀).2
  have hY'pos : (0 : ℝ) < #Y' := by
    rcases (Nat.cast_nonneg (α := ℝ) #Y').lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hx₀'
      exact absurd hx₀' (not_lt.2 (Nat.cast_nonneg _))
  have hsum : (∑ x ∈ B, (#{y ∈ Y' | G.Adj x y} : ℝ)) < ∑ _x ∈ B, (d - δ) * #Y' :=
    sum_lt_sum_of_nonempty ⟨x₀, hx₀⟩ (fun x hx => (mem_filter.1 hx).2)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hdens : (G.edgeDensity B Y' : ℝ) =
      (∑ x ∈ B, (#{y ∈ Y' | G.Adj x y} : ℝ)) / (#B * #Y') := by
    rw [← card_interedges_div_card, card_interedges_eq_sum]
    push_cast
    rfl
  have hlt : (G.edgeDensity B Y' : ℝ) < d - δ := by
    rw [hdens, div_lt_iff₀ (by positivity)]
    linarith
  have := (abs_sub_lt_iff.1 hB).2
  linarith

/-- (A2) Uniformity passes to large subsets: if `(X, Y)` is `δ`-uniform with density at least
`d`, and `X' ⊆ X`, `Y' ⊆ Y` have at least `β |X|`, `β |Y|` elements with `δ ≤ β ≤ 1`, then
`(X', Y')` is `2δ/β`-uniform with density at least `d - δ`. -/
lemma isUniform_subset {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {X Y X' Y' : Finset α} {δ d β : ℝ} (hδ : 0 < δ) (hδβ : δ ≤ β) (hβ : β ≤ 1)
    (hu : G.IsUniform δ X Y) (hd : d ≤ G.edgeDensity X Y) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hXc : β * #X ≤ #X') (hYc : β * #Y ≤ #Y') :
    G.IsUniform (2 * δ / β) X' Y' ∧ d - δ ≤ G.edgeDensity X' Y' := by
  have hβ0 : 0 < β := hδ.trans_le hδβ
  have hX0 : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ #Y := Nat.cast_nonneg _
  have hXδ : (#X : ℝ) * δ ≤ #X' := by nlinarith
  have hYδ : (#Y : ℝ) * δ ≤ #Y' := by nlinarith
  have h1 := hu hX' hY' hXδ hYδ
  refine ⟨?_, by linarith [(abs_sub_lt_iff.1 h1).2]⟩
  intro X'' hX'' Y'' hY'' hXc'' hYc''
  have key : ∀ (A A' A'' : Finset α), β * #A ≤ #A' →
      (#A' : ℝ) * (2 * δ / β) ≤ #A'' → (#A : ℝ) * δ ≤ #A'' := by
    intro A A' A'' hA hA''
    have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
    have : (#A' : ℝ) * (2 * δ / β) ≥ β * #A * (2 * δ / β) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have e : β * #A * (2 * δ / β) = 2 * δ * #A := by field_simp
    nlinarith
  have h2 := hu (hX''.trans hX') (hY''.trans hY') (key X X' X'' hXc hXc'')
    (key Y Y' Y'' hYc hYc'')
  have hle : 2 * δ ≤ 2 * δ / β := by
    rw [le_div_iff₀ hβ0]; nlinarith
  rw [abs_sub_lt_iff] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- (A3') Greedy step, by induction on the number `m ≤ k` of chosen vertices. -/
lemma exists_common_nbhd_aux {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {s : ℕ} (V : Fin s → Finset α) (X : Finset α) {δ d : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hδd : δ ≤ d) (hβ : δ ≤ (d - δ) ^ k)
    (hu : ∀ j, G.IsUniform δ X (V j) ∧ d ≤ G.edgeDensity X (V j))
    (hX : s * δ * #X + k < #X) (m : ℕ) (hm : m ≤ k) :
    ∃ T ⊆ X, #T = m ∧ ∀ j, (d - δ) ^ m * #(V j) ≤ #{y ∈ V j | ∀ x ∈ T, G.Adj x y} := by
  induction m with
  | zero => exact ⟨∅, empty_subset _, rfl, fun j => by simp⟩
  | succ m ih =>
    obtain ⟨T, hTX, hTc, hT⟩ := ih (by omega)
    set Y' : Fin s → Finset α := fun j => {y ∈ V j | ∀ x ∈ T, G.Adj x y} with hY'
    have hlarge : ∀ j, δ * #(V j) ≤ #(Y' j) := by
      intro j
      have hd1 : d ≤ 1 := (hu j).2.trans (by exact_mod_cast G.edgeDensity_le_one _ _)
      have : (d - δ) ^ k ≤ (d - δ) ^ m :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
      have h0 : (0 : ℝ) ≤ #(V j) := Nat.cast_nonneg _
      calc δ * #(V j) ≤ (d - δ) ^ m * #(V j) := by gcongr; linarith
        _ ≤ _ := hT j
    set B : Fin s → Finset α :=
      fun j => {x ∈ X | (#{y ∈ Y' j | G.Adj x y} : ℝ) < (d - δ) * #(Y' j)} with hB
    have hBc : ∀ j, (#(B j) : ℝ) ≤ δ * #X := fun j =>
      card_bad_lt G hδ (hu j).1 (hu j).2 (filter_subset _ _) (hlarge j)
    set S := T ∪ univ.biUnion B with hS
    have hSc : (#S : ℝ) ≤ m + s * δ * #X := by
      have h1 : #S ≤ #T + ∑ j, #(B j) :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have h2 : (∑ j, (#(B j) : ℝ)) ≤ ∑ _j : Fin s, δ * #X := sum_le_sum fun j _ => hBc j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h1' : (#S : ℝ) ≤ #T + ∑ j, (#(B j) : ℝ) := by exact_mod_cast h1
      rw [hTc] at h1'
      linarith
    obtain ⟨x, hxX, hxS⟩ : ∃ x ∈ X, x ∉ S := by
      by_contra hne
      push Not at hne
      have := card_le_card (fun x hx => hne x hx)
      have : (#X : ℝ) ≤ #S := by exact_mod_cast this
      have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
      linarith
    have hxT : x ∉ T := fun h => hxS (mem_union_left _ h)
    have hxB : ∀ j, x ∉ B j := fun j h =>
      hxS (mem_union_right _ (mem_biUnion.2 ⟨j, mem_univ _, h⟩))
    refine ⟨insert x T, insert_subset hxX hTX, by rw [card_insert_of_notMem hxT, hTc], ?_⟩
    intro j
    have heq : ({y ∈ V j | ∀ z ∈ insert x T, G.Adj z y} : Finset α) =
        {y ∈ Y' j | G.Adj x y} := by
      ext y
      simp only [hY', mem_filter, forall_mem_insert]
      tauto
    rw [heq]
    have hnb : (d - δ) * #(Y' j) ≤ (#{y ∈ Y' j | G.Adj x y} : ℝ) := by
      have := hxB j
      simp only [hB, mem_filter, not_and, not_lt] at this
      exact this hxX
    calc (d - δ) ^ (m + 1) * #(V j) = (d - δ) * ((d - δ) ^ m * #(V j)) := by ring
      _ ≤ (d - δ) * #(Y' j) := mul_le_mul_of_nonneg_left (hT j) (by linarith)
      _ ≤ _ := hnb

/-- (A3) Greedy step: if `X` is `δ`-uniform with density at least `d` towards every `V j`, and
`X` is large, there are `k` vertices of `X` whose common neighbourhood in every `V j` has at least
`(d - δ)^k |V j|` elements. -/
lemma exists_common_nbhd {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {s : ℕ} (V : Fin s → Finset α) (X : Finset α) {δ d : ℝ} (k : ℕ) (hδ : 0 < δ) (hδd : δ ≤ d)
    (hβ : δ ≤ (d - δ) ^ k) (hu : ∀ j, G.IsUniform δ X (V j) ∧ d ≤ G.edgeDensity X (V j))
    (hX : s * δ * #X + k < #X) :
    ∃ T ⊆ X, #T = k ∧ ∀ j, (d - δ) ^ k * #(V j) ≤ #{y ∈ V j | ∀ x ∈ T, G.Adj x y} :=
  exists_common_nbhd_aux G V X k hδ hδd hβ hu hX k le_rfl

/-- (A4') Located form of the key lemma, stated for all `d > 0` so that it can be proved by
induction on the number `s` of classes. -/
lemma exists_embedding_of_uniform_aux (t s : ℕ) : ∀ d : ℝ, 0 < d →
    ∃ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj] (V : Fin s → Finset α), (∀ i, N₀ ≤ #(V i)) →
      (∀ i j, i ≠ j → G.IsUniform δ (V i) (V j) ∧ d ≤ G.edgeDensity (V i) (V j)) →
      ∃ f : Fin s × Fin t → α, Function.Injective f ∧ (∀ p, f p ∈ V p.1) ∧
        ∀ p q, p.1 ≠ q.1 → G.Adj (f p) (f q) := by
  induction s with
  | zero =>
    intro d hd
    refine ⟨1, one_pos, 0, fun G _ V _ _ => ⟨fun p => p.1.elim0, fun p => p.1.elim0,
      fun p => p.1.elim0, fun p => p.1.elim0⟩⟩
  | succ s ih =>
    intro d hd
    set e : ℝ := min d 1 / 2 with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 / 2 := by have := min_le_right d 1; rw [he]; linarith
    have hed : 2 * e ≤ d := by have := min_le_left d 1; rw [he]; linarith
    obtain ⟨δ', hδ', N', hN'⟩ := ih e he0
    set β : ℝ := e ^ t with hβ
    have hβ0 : 0 < β := by positivity
    have hβ1 : β ≤ 1 := pow_le_one₀ he0.le (by linarith)
    set δ : ℝ := min (min e (β / 2 * δ')) (min β (1 / (2 * (s + 1)))) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδe : δ ≤ e := (min_le_left _ _).trans (min_le_left _ _)
    have hδβ' : δ ≤ β / 2 * δ' := (min_le_left _ _).trans (min_le_right _ _)
    have hδβ : δ ≤ β := (min_le_right _ _).trans (min_le_left _ _)
    have hδs : δ ≤ 1 / (2 * (s + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hde : e ≤ d - δ := by linarith
    refine ⟨δ, hδ0, max (2 * t + 1) ⌈N' / β⌉₊, ?_⟩
    intro α _ _ G _ V hV hu
    have hsδ : (s : ℝ) * δ ≤ 1 / 2 := by
      calc (s : ℝ) * δ ≤ (s : ℝ) * (1 / (2 * (s + 1))) := by gcongr
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hXc : (2 * t + 1 : ℝ) ≤ #(V (Fin.last s)) := by
      exact_mod_cast (le_max_left _ _).trans (hV (Fin.last s))
    have hX : (s : ℝ) * δ * #(V (Fin.last s)) + t < #(V (Fin.last s)) := by
      have := mul_le_mul_of_nonneg_right hsδ (Nat.cast_nonneg (α := ℝ) #(V (Fin.last s)))
      linarith
    have hδdt : δ ≤ (d - δ) ^ t := hδβ.trans (pow_le_pow_left₀ he0.le hde t)
    obtain ⟨T, hTX, hTc, hW⟩ := exists_common_nbhd G (fun j : Fin s => V j.castSucc)
      (V (Fin.last s)) t hδ0 (by linarith) hδdt
      (fun j => hu _ _ (Fin.castSucc_lt_last j).ne') hX
    set W : Fin s → Finset α := fun j => {y ∈ V j.castSucc | ∀ x ∈ T, G.Adj x y} with hWdef
    have hWβ : ∀ j, β * #(V j.castSucc) ≤ #(W j) := fun j => by
      convert (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he0.le hde t) (Nat.cast_nonneg _)).trans
        (hW j) using 3
      rw [hWdef]; dsimp only; congr
    have hWN : ∀ j, N' ≤ #(W j) := by
      intro j
      have h1 : (N' : ℝ) ≤ β * ⌈N' / β⌉₊ := by
        rw [← div_le_iff₀' hβ0]; exact Nat.le_ceil _
      have h2 : (⌈N' / β⌉₊ : ℝ) ≤ #(V j.castSucc) := by
        exact_mod_cast (le_max_right _ _).trans (hV j.castSucc)
      have : (N' : ℝ) ≤ #(W j) :=
        h1.trans ((mul_le_mul_of_nonneg_left h2 hβ0.le).trans (hWβ j))
      exact_mod_cast this
    have hWu : ∀ i j, i ≠ j → G.IsUniform δ' (W i) (W j) ∧ e ≤ G.edgeDensity (W i) (W j) := by
      intro i j hij
      have hij' : i.castSucc ≠ j.castSucc := Fin.castSucc_injective _ |>.ne hij
      have h := isUniform_subset G hδ0 hδβ hβ1 (hu _ _ hij').1 (hu _ _ hij').2
        (filter_subset _ _) (filter_subset _ _) (hWβ i) (hWβ j)
      refine ⟨h.1.mono ?_, by linarith [h.2]⟩
      rw [div_le_iff₀ hβ0]; linarith
    obtain ⟨f', hinj', hmem', hadj'⟩ := hN' G W hWN hWu
    set g : Fin t → α := fun b => ((Finset.equivFinOfCardEq hTc).symm b : α) with hg
    have hgT : ∀ b, g b ∈ T := fun b => ((Finset.equivFinOfCardEq hTc).symm b).2
    have hginj : Function.Injective g :=
      Subtype.val_injective.comp (Finset.equivFinOfCardEq hTc).symm.injective
    set F : Fin (s + 1) × Fin t → α :=
      fun p => Fin.lastCases (motive := fun _ => Fin t → α) g (fun i b => f' (i, b)) p.1 p.2
      with hF
    have hFadj : ∀ p q, p.1 ≠ q.1 → G.Adj (F p) (F q) := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j =>
          simp only [hF, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (mem_filter.1 (hmem' (j, c))).2 _ (hgT b)
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [hF, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ((mem_filter.1 (hmem' (i, b))).2 _ (hgT c)).symm
        | cast j =>
          simp only [hF, Fin.lastCases_castSucc]
          exact hadj' (i, b) (j, c) fun h => hij (congrArg Fin.castSucc h)
    refine ⟨F, ?_, ?_, hFadj⟩
    · rintro ⟨i, b⟩ ⟨j, c⟩ hEq
      by_cases hij : i = j
      · subst hij
        induction i using Fin.lastCases with
        | last =>
          simp only [hF, Fin.lastCases_last] at hEq
          rw [hginj hEq]
        | cast i =>
          simp only [hF, Fin.lastCases_castSucc] at hEq
          have := hinj' hEq
          simp only [Prod.mk.injEq] at this
          rw [this.2]
      · exact absurd hEq (G.ne_of_adj (hFadj (i, b) (j, c) hij))
    · rintro ⟨i, b⟩
      induction i using Fin.lastCases with
      | last => simpa [hF] using hTX (hgT b)
      | cast i => simpa [hF] using (filter_subset _ _ : W i ⊆ _) (hmem' (i, b))

/-- (A4) Located form of the key lemma: the `i`-th class of the copy of `K_s(t)` lies in `V i`. -/
lemma exists_embedding_of_uniform (s t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj] (V : Fin s → Finset α), (∀ i, N₀ ≤ #(V i)) →
      (∀ i j, i ≠ j → G.IsUniform δ (V i) (V j) ∧ d ≤ G.edgeDensity (V i) (V j)) →
      ∃ f : Fin s × Fin t → α, Function.Injective f ∧ (∀ p, f p ∈ V p.1) ∧
        ∀ p q, p.1 ≠ q.1 → G.Adj (f p) (f q) :=
  exists_embedding_of_uniform_aux t s d hd

/-- (A) Key lemma (Komlós–Simonovits form): for every `s`, `t` and density `d > 0` there are
`δ > 0` and `N₀` such that any `s` sets of size at least `N₀`, pairwise `δ`-uniform with density
at least `d`, contain a copy of `K_s(t)`. -/
lemma exists_completeEquipartite_of_uniform (s t : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj] (V : Fin s → Finset α), (∀ i, N₀ ≤ #(V i)) →
      (∀ i j, i ≠ j → G.IsUniform δ (V i) (V j) ∧ d ≤ G.edgeDensity (V i) (V j)) →
      completeEquipartiteGraph s t ⊑ G := by
  obtain ⟨δ, hδ, N₀, h⟩ := exists_embedding_of_uniform s t hd
  refine ⟨δ, hδ, N₀, fun G _ V hV hu => ?_⟩
  obtain ⟨f, hinj, -, hadj⟩ := h G V hV hu
  exact ⟨⟨⟨f, fun {p q} hpq => hadj p q (completeEquipartiteGraph_adj.1 hpq)⟩, hinj⟩⟩

/-! ### (B), (C) Regularity: approximation by a blow-up of a clique-free graph -/

/-- (C) The blow-up of a `K_m`-free graph is `K_m`-free. -/
lemma comap_cliqueFree {α β : Type*} (f : α → β) {R : SimpleGraph β} {m : ℕ}
    (hR : R.CliqueFree m) : (R.comap f).CliqueFree m := by
  classical
  intro s hs
  have hinj : Set.InjOn f s := fun x hx y hy hxy => by
    by_contra hne
    have := hs.isClique hx hy hne
    simp [hxy] at this
  apply hR (s.image f)
  constructor
  · intro a ha b hb hab
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := by rintro rfl; exact hab rfl
    exact hs.isClique hx hy hxy
  · rw [card_image_of_injOn hinj, hs.card_eq]

/-- Mathlib's `SimpleGraph.unreduced_edges_subset` with independent uniformity `ε` and density
`δ` in place of `ε / 8`, `ε / 4` (proof copied from Mathlib, Apache-2.0). -/
lemma unreduced_edges_subset' {α : Type*} [DecidableEq α] {A : Finset α}
    {P : Finpartition A} (G : SimpleGraph α) [DecidableRel G.Adj] {ε δ : ℝ} :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P ε δ).Adj x y) ⊆
      (P.nonUniforms G ε).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ε U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

/-- (B1) Edges lost by the reduced graph, with independent uniformity `ε₁`, density `d` and
partition size `η` (Mathlib's `regularityReduced_edges_card_aux` ties them as `ε/8`, `ε/4`, `ε`). -/
lemma card_unreduced_lt {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {P : Finpartition (univ : Finset α)} {ε₁ d η : ℝ}
    (hε₁ : 0 < ε₁) (hd : 0 < d) (hη : 0 < η) (hP : P.IsEquipartition)
    (hPu : P.IsUniform G ε₁) (hP' : 4 / η ≤ #P.parts) :
    2 * (#G.edgeFinset - #(G.regularityReduced P ε₁ d).edgeFinset : ℝ) <
      (4 * ε₁ + η / 2 + 4 * d) * (Fintype.card α ^ 2 : ℕ) := by
  -- proof adapted from Mathlib's `SimpleGraph.regularityReduced_edges_card_aux` (Apache-2.0)
  let A := (P.nonUniforms G ε₁).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G d).biUnion fun (U, V) ↦ G.interedges U V
  calc
    _ = (#((univ ×ˢ univ).filter fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P ε₁ d).Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · congr 1 <;> norm_cast <;> convert two_mul_card_edgeFinset _
      · gcongr with xy _
        exact fun hxy ↦ regularityReduced_le hxy
    _ ≤ #(A ∪ B ∪ C) := by gcongr; exact unreduced_edges_subset' G
    _ ≤ #(A ∪ B) + #C := mod_cast (card_union_le _ _)
    _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
    _ < 4 * ε₁ * Fintype.card α ^ 2 + _ + _ := by
      gcongr; exact hP.sum_nonUniforms_lt univ_nonempty hε₁ hPu
    _ ≤ _ + η / 2 * Fintype.card α ^ 2 + 4 * d * Fintype.card α ^ 2 := by
      gcongr
      · exact hP.card_biUnion_offDiag_le hη hP'
      · exact hP.card_interedges_sparsePairs_le (G := G) (ε := d) hd.le
    _ = _ := by push_cast; ring

/-- `n < 2 k ⌊n / k⌋` for `0 < k ≤ n` (copied from Mathlib's private
`SimpleGraph.aux` in `Triangle/Removal.lean`, Apache-2.0). -/
lemma Nat.lt_two_mul_div_mul {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by
  rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
    Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
  apply (Nat.mod_lt n hk).trans_le
  simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn)

/-- (B2) Parts of an equipartition have at least `|α| / (2 |P|)` elements. -/
lemma div_le_card_part {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
    (hP : P.IsEquipartition) {s : Finset α} (hs : s ∈ P.parts) :
    (Fintype.card α : ℝ) / (2 * #P.parts) ≤ #s := by
  -- proof adapted from Mathlib's private `SimpleGraph.card_bound` (Apache-2.0)
  have := Finset.Nonempty.card_pos ⟨_, hs⟩
  calc
    _ ≤ ↑(Fintype.card α / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 <|
        mod_cast (Nat.lt_two_mul_div_mul ‹_› P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hP.average_le_card_part hs

/-- (B) Every `K_{r+1}(t)`-free graph on `Fin n` is, up to `γ n²` edges, contained in a blow-up
of a `K_{r+1}`-free graph on at most `M` vertices (`M` depends on `r`, `t`, `γ` only). -/
lemma exists_blowup_approx (r t : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (completeEquipartiteGraph (r + 1) t).Free G →
      ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M), R.CliqueFree (r + 1) ∧
        ((G.edgeSet \ (R.comap f).edgeSet).ncard : ℝ) ≤ γ * n ^ 2 := by
  classical
  obtain ⟨δ, hδ, N₀, hA⟩ := exists_completeEquipartite_of_uniform (r + 1) t
    (d := γ / 8) (by positivity)
  set ε₁ : ℝ := min (γ / 4) δ with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) hδ
  have hε₁γ : ε₁ ≤ γ / 4 := min_le_left _ _
  have hε₁δ : ε₁ ≤ δ := min_le_right _ _
  set l : ℕ := ⌈4 / γ⌉₊ with hl
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 (by
    rw [hl, Ne, Nat.ceil_eq_zero, not_le]; positivity)
  set M : ℕ := SzemerediRegularity.bound ε₁ l with hM
  refine ⟨M, eventually_atTop.2 ⟨max l (2 * M * N₀), fun n hn G hG => ?_⟩⟩
  have hln : l ≤ n := (le_max_left _ _).trans hn
  have hMn : 2 * M * N₀ ≤ n := (le_max_right _ _).trans hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨P, hPe, hlP, hPM, hPu⟩ := szemeredi_regularity G hε₁0 (l := l)
    (by simpa using hln)
  have hcardP : ∀ U ∈ P.parts, N₀ ≤ #U := by
    intro U hU
    have h1 := div_le_card_part hPe hU
    rw [Fintype.card_fin] at h1
    have hP0 : (0 : ℝ) < #P.parts := by exact_mod_cast (hl1.trans hlP)
    have hPM' : (#P.parts : ℝ) ≤ M := by exact_mod_cast hPM
    have hMn' : (2 * M * N₀ : ℝ) ≤ n := by exact_mod_cast hMn
    have : (N₀ : ℝ) ≤ #U := by
      refine le_trans ?_ h1
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    exact_mod_cast this
  set e : P.parts → Fin M := fun U => Fin.castLE hPM (Finset.equivFinOfCardEq rfl U) with he
  have heinj : Function.Injective e := fun U V h =>
    (Finset.equivFinOfCardEq rfl).injective (Fin.castLE_injective hPM h)
  have : Nonempty P.parts := by
    obtain ⟨U, hU, -⟩ := P.exists_mem (mem_univ (⟨0, by omega⟩ : Fin n))
    exact ⟨⟨U, hU⟩⟩
  set W : Fin M → Finset (Fin n) := fun i => ((Function.invFun e i : P.parts) : Finset (Fin n)) with hW
  have hWmem : ∀ i, W i ∈ P.parts := fun i => (Function.invFun e i).2
  have hWe : ∀ U, W (e U) = U := fun U => by
    simp only [hW, Function.leftInverse_invFun heinj U]
  set R : SimpleGraph (Fin M) := SimpleGraph.fromRel fun i j =>
    G.IsUniform ε₁ (W i) (W j) ∧ γ / 8 ≤ G.edgeDensity (W i) (W j) with hR
  set f : Fin n → Fin M := fun v => e ⟨P.part v, P.part_mem.2 (mem_univ v)⟩ with hf
  refine ⟨f, R, ?_, ?_⟩
  · rw [cliqueFree_iff_isEmpty_copy_top_fin]
    refine ⟨fun φ => hG ?_⟩
    refine hA G (fun i => W (φ i)) (fun i => hcardP _ (hWmem _)) ?_
    intro i j hij
    have := φ.toHom.map_adj ((top_adj _ _).2 hij)
    rcases ((fromRel_adj _ _ _).1 this).2 with h | h
    · exact ⟨h.1.mono hε₁δ, h.2⟩
    · exact ⟨(IsUniform.symm h.1).mono hε₁δ, by rw [edgeDensity_comm]; exact h.2⟩
  · set G' := G.regularityReduced P ε₁ (γ / 8) with hG'
    have hle : G' ≤ R.comap f := by
      intro a b h
      rw [hG', regularityReduced_adj] at h
      obtain ⟨-, U, hU, V, hV, ha, hb, hUV, hu, hd⟩ := h
      have hfa : f a = e ⟨U, hU⟩ := congrArg e (Subtype.ext ((P.part_eq_iff_mem hU).2 ha))
      have hfb : f b = e ⟨V, hV⟩ := congrArg e (Subtype.ext ((P.part_eq_iff_mem hV).2 hb))
      rw [comap_adj, hfa, hfb, hR, fromRel_adj, hWe, hWe]
      refine ⟨fun h => hUV ?_, Or.inl ⟨hu, hd⟩⟩
      exact congrArg Subtype.val (heinj h)
    have hB1 := card_unreduced_lt G hε₁0 (by positivity : (0 : ℝ) < γ / 8) hγ hPe hPu
      (le_trans (Nat.le_ceil _) (by exact_mod_cast hlP))
    rw [Fintype.card_fin] at hB1
    push_cast at hB1
    have hcount : ((G.edgeSet \ G'.edgeSet).ncard : ℝ) =
        #G.edgeFinset - #G'.edgeFinset := by
      rw [← coe_edgeFinset G, ← coe_edgeFinset G', ← coe_sdiff, Set.ncard_coe_finset,
        cast_card_sdiff (edgeFinset_mono regularityReduced_le)]
    have hle' : (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ (G.edgeSet \ G'.edgeSet).ncard :=
      Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (edgeSet_mono hle)) (Set.toFinite _)
    have hle'' : ((G.edgeSet \ (R.comap f).edgeSet).ncard : ℝ) ≤
        ((G.edgeSet \ G'.edgeSet).ncard : ℝ) := by exact_mod_cast hle'
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith

/-! ### (D), (E) Counting -/

/-- The number of sets of at most `q` edges of a graph on `Fin n` is at most
`∑_{j ≤ q} C(n², j)`. -/
lemma card_finset_sym2_le (n q : ℕ) :
    #{B : Finset (Sym2 (Fin n)) | #B ≤ q} ≤ ∑ j ∈ range (q + 1), (n ^ 2).choose j := by
  classical
  have hS : Fintype.card (Sym2 (Fin n)) ≤ n ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin n))
    simpa [sq] using this
  calc #{B : Finset (Sym2 (Fin n)) | #B ≤ q}
      ≤ #((range (q + 1)).biUnion fun j => powersetCard j (univ : Finset (Sym2 (Fin n)))) := by
        apply card_le_card
        intro B hB
        simp only [mem_filter, mem_univ, true_and] at hB
        simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
        exact ⟨#B, by omega, rfl⟩
    _ ≤ ∑ j ∈ range (q + 1), #(powersetCard j (univ : Finset (Sym2 (Fin n)))) := card_biUnion_le
    _ ≤ ∑ j ∈ range (q + 1), (n ^ 2).choose j := by
        gcongr with j
        rw [card_powersetCard, card_univ]
        exact Nat.choose_le_choose j hS

/-- For a fixed blow-up `R.comap f` of a `K_{r+1}`-free `R`, the graphs on `Fin n` with at most
`q` edges outside it are at most `2^ex(n, K_{r+1}) · ∑_{j ≤ q} C(n², j)`. -/
lemma card_approx_fixed_le (n M r q : ℕ) (f : Fin n → Fin M) (R : SimpleGraph (Fin M))
    (hR : R.CliqueFree (r + 1)) :
    #{G : SimpleGraph (Fin n) | (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q} ≤
      2 ^ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) *
        ∑ j ∈ range (q + 1), (n ^ 2).choose j := by
  classical
  set E := (R.comap f).edgeFinset with hEdef
  have hE : #E ≤ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) := by
    have := card_edgeFinset_le_extremalNumber (comap_cliqueFree f hR).free_top_fin
    convert this using 1
    simp
  let φ : SimpleGraph (Fin n) → Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) :=
    fun G => (G.edgeFinset ∩ E, G.edgeFinset \ E)
  have hinj : Function.Injective φ := by
    intro G H h
    simp only [φ, Prod.mk.injEq] at h
    have : G.edgeFinset = H.edgeFinset := by
      rw [← sdiff_union_inter G.edgeFinset E, ← sdiff_union_inter H.edgeFinset E, h.1, h.2]
    exact edgeFinset_inj.1 this
  calc #{G : SimpleGraph (Fin n) | (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q}
      ≤ #(E.powerset ×ˢ (univ.filter fun B : Finset (Sym2 (Fin n)) => #B ≤ q)) := by
        refine card_le_card_of_injOn φ (fun G hG => ?_) hinj.injOn
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hG
        simp only [φ, mem_coe, mem_product, mem_powerset, inter_subset_right, true_and,
          mem_filter, mem_univ]
        convert hG using 1
        rw [← Set.ncard_coe_finset]
        congr 1
        simp [hEdef]
    _ = 2 ^ #E * #(univ.filter fun B : Finset (Sym2 (Fin n)) => #B ≤ q) := by
        rw [card_product, card_powerset]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hE) (card_finset_sym2_le n q)

/-- (D) Graphs on `Fin n` that are, up to `q` edges, contained in a blow-up of a `K_{r+1}`-free
graph on `Fin M`, are at most `M^n · 2^(M²) · 2^ex(n, K_{r+1}) · ∑_{j ≤ q} C(n², j)`. -/
lemma ncard_approx_le (n M r q : ℕ) :
    ({G : SimpleGraph (Fin n) | ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M),
        R.CliqueFree (r + 1) ∧ (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q}.ncard : ℝ) ≤
      (M : ℝ) ^ n * 2 ^ (M ^ 2) * 2 ^ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) *
        ∑ j ∈ range (q + 1), ((n ^ 2).choose j : ℝ) := by
  classical
  set B := 2 ^ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) *
    ∑ j ∈ range (q + 1), (n ^ 2).choose j with hB
  have hcardR : Fintype.card (SimpleGraph (Fin M)) ≤ 2 ^ (M ^ 2) := by
    have := Fintype.card_le_of_injective (fun G : SimpleGraph (Fin M) => G.Adj)
      (fun G H h => SimpleGraph.ext h)
    simpa [Fintype.card_fun, ← pow_mul, sq] using this
  let T : (Fin n → Fin M) × SimpleGraph (Fin M) → Finset (SimpleGraph (Fin n)) := fun p =>
    univ.filter fun G => p.2.CliqueFree (r + 1) ∧
      (G.edgeSet \ (p.2.comap p.1).edgeSet).ncard ≤ q
  have hT : ∀ p, #(T p) ≤ B := by
    rintro ⟨f, R⟩
    by_cases hR : R.CliqueFree (r + 1)
    · refine (card_le_card ?_).trans (card_approx_fixed_le n M r q f R hR)
      intro G hG
      simp only [T, mem_filter, mem_univ, true_and] at hG ⊢
      exact hG.2
    · simp [T, hR]
  have hsub : {G : SimpleGraph (Fin n) | ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M),
      R.CliqueFree (r + 1) ∧ (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q} ⊆
      ↑((univ : Finset ((Fin n → Fin M) × SimpleGraph (Fin M))).biUnion T) := by
    rintro G ⟨f, R, hR, hq⟩
    simp only [coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, mem_coe]
    exact ⟨(f, R), by simp only [T, mem_filter, mem_univ, true_and]; exact ⟨hR, hq⟩⟩
  have hN : {G : SimpleGraph (Fin n) | ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M),
      R.CliqueFree (r + 1) ∧ (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q}.ncard ≤
      M ^ n * 2 ^ (M ^ 2) * 2 ^ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) *
        ∑ j ∈ range (q + 1), (n ^ 2).choose j := by
    refine (Set.ncard_le_ncard hsub (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_biUnion_le.trans ((sum_le_sum fun p _ => hT p).trans ?_)
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, mul_assoc (M ^ n * 2 ^ (M ^ 2)), ← hB]
    gcongr
  exact_mod_cast hN

/-- (E) Binomial tail: `∑_{j ≤ q} C(N, j) ≤ (1/γ)^q (1/(1-γ))^N` for `0 < γ ≤ 1/2`. -/
lemma sum_choose_le (N q : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    ∑ j ∈ range (q + 1), (N.choose j : ℝ) ≤ (1 / γ) ^ q * (1 / (1 - γ)) ^ N := by
  have hγ1 : 0 < 1 - γ := by linarith
  set c : ℝ := γ ^ q * (1 - γ) ^ N with hc
  have hc0 : 0 < c := by positivity
  set f : ℕ → ℝ := fun j => γ ^ j * (1 - γ) ^ (N - j) * (N.choose j : ℝ) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have hfz : ∀ j, N < j → f j = 0 := fun j hj => by simp [hf, Nat.choose_eq_zero_of_lt hj]
  have hsum : ∑ j ∈ range (N + 1), f j = 1 := by
    rw [hf]; simp only
    rw [← add_pow]; simp
  have hterm : ∀ j ∈ range (q + 1), (N.choose j : ℝ) * c ≤ f j := by
    intro j hj
    rw [mem_range] at hj
    rcases le_or_gt j N with hjN | hjN
    · rw [hf, hc]; simp only
      have h1 : γ ^ q ≤ γ ^ j := pow_le_pow_of_le_one hγ.le (by linarith) (by omega)
      have h2 : (1 - γ) ^ N ≤ (1 - γ) ^ (N - j) :=
        pow_le_pow_of_le_one hγ1.le (by linarith) (Nat.sub_le N j)
      have := mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) (N.choose j)]
    · simp [Nat.choose_eq_zero_of_lt hjN, hfz j hjN]
  have hle : (∑ j ∈ range (q + 1), (N.choose j : ℝ)) * c ≤ 1 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← hsum]
    calc ∑ j ∈ range (q + 1), f j ≤ ∑ j ∈ range (q + 1) ∪ range (N + 1), f j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun j _ _ => hf0 j)
      _ = ∑ j ∈ range (N + 1), f j := by
          refine (Finset.sum_subset Finset.subset_union_right ?_).symm
          intro j _ hj
          exact hfz j (by simpa using hj)
  have : (1 / γ) ^ q * (1 / (1 - γ)) ^ N = 1 / c := by
    rw [hc, div_pow, div_pow, one_pow, one_pow, one_div_mul_one_div]
  rw [this, le_div_iff₀ hc0]
  exact hle

/-! ### (F) Extremal numbers -/

/-- (F1) If `H` is not `r`-colourable, `ex(n, K_{r+1}) ≤ ex(n, H)`. -/
lemma extremalNumber_top_le {k : ℕ} (H : SimpleGraph (Fin k)) {r : ℕ} (hr : ¬ H.Colorable r)
    (n : ℕ) : extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) ≤ extremalNumber n H := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have key := (extremalNumber_le_iff (V := Fin n) (⊤ : SimpleGraph (Fin 1))
      (extremalNumber n H)).2 ?_
    · simpa using key
    intro G _ hG
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)).trans_le (Nat.zero_le _)
    · exact absurd ⟨⟨⟨fun _ => ⟨0, hn⟩, fun {a b} h => absurd (Subsingleton.elim a b) h⟩,
        fun a b _ => Subsingleton.elim a b⟩⟩ hG
  · have : NeZero r := ⟨hr0.ne'⟩
    rw [extremalNumber_top (α := Fin (r + 1))]
    have := card_edgeFinset_le_extremalNumber (free_of_colorable hr (Colorable.turanGraph n r))
    rw [Fintype.card_fin, Nat.add_sub_cancel]
    simpa using this

/-- The complete bipartite graph `K_{a,b}` has `a * b` edges. (Proof copied from
formal-conjectures `Erdos742.complete_bipartite_edge_count`, Apache-2.0.) -/
lemma card_edgeFinset_completeBipartiteGraph (a b : ℕ)
    [Fintype (completeBipartiteGraph (Fin a) (Fin b)).edgeSet] :
    #(completeBipartiteGraph (Fin a) (Fin b)).edgeFinset = a * b := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  let φ : Fin a × Fin b → Sym2 (Fin a ⊕ Fin b) :=
    fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hedge : (completeBipartiteGraph (Fin a) (Fin b)).edgeSet = φ '' Set.univ := by
    ext e
    simp only [φ, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hadj
      induction e using Quot.ind
      rename_i p
      cases p with | mk a b =>
      cases a <;> cases b <;> simp_all [completeBipartiteGraph]
    · rintro ⟨⟨i, j⟩, rfl⟩
      simp [completeBipartiteGraph]
  have hinj : Function.Injective φ := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [φ, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  rw [hedge, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- (F2) A non-bipartite `H` has `ex(n, H) ≥ n²/4 - 1`. -/
lemma extremalNumber_ge_of_not_bipartite {k : ℕ} (H : SimpleGraph (Fin k))
    (hH : ¬ H.IsBipartite) (n : ℕ) : (n : ℝ) ^ 2 / 4 - 1 ≤ extremalNumber n H := by
  classical
  have hfree : H.Free (completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))) :=
    free_of_colorable hH (by simpa using (CompleteBipartiteGraph.bicoloring _ _).colorable)
  have h1 : n / 2 * (n - n / 2) ≤
      extremalNumber (Fintype.card (Fin (n / 2) ⊕ Fin (n - n / 2))) H := by
    convert card_edgeFinset_le_extremalNumber hfree using 1
    convert (card_edgeFinset_completeBipartiteGraph _ _).symm
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  rw [Nat.add_sub_cancel' (Nat.div_le_self n 2)] at h1
  have h2 : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n / 2 * (n - n / 2) : ℕ) : ℝ) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m / 2 = m by omega, show 2 * m - m = m by omega]
      push_cast; nlinarith
    · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega]
      push_cast; nlinarith
  exact h2.trans (by exact_mod_cast h1)

/-! ### (G) The final estimate -/

/-- For `δ > 0` there is `γ ∈ (0, 1/2]` with `γ log(1/γ) + log(1/(1-γ)) ≤ δ`
(the entropy-type term tends to `0` as `γ → 0⁺`). -/
lemma exists_small_entropy {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > (0 : ℝ), γ ≤ 1 / 2 ∧ γ * Real.log (1 / γ) + Real.log (1 / (1 - γ)) ≤ δ := by
  have hc : ContinuousAt (fun γ : ℝ => -(γ * Real.log γ) - Real.log (1 - γ)) 0 :=
    (Real.continuous_mul_log.continuousAt).neg.sub
      ((continuousAt_const.sub continuousAt_id).log (by change (1 : ℝ) - 0 ≠ 0; norm_num))
  have hev : ∀ᶠ γ in nhds (0 : ℝ), -(γ * Real.log γ) - Real.log (1 - γ) < δ ∧ γ < 1 / 2 :=
    (hc.eventually (Iio_mem_nhds (show _ < δ by simpa using hδ))).and
      (Iio_mem_nhds (by norm_num))
  have hev' : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (-(γ * Real.log γ) - Real.log (1 - γ) < δ ∧ γ < 1 / 2) ∧ γ ∈ Set.Ioi 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ := hev'.exists
  refine ⟨γ, h3, h2.le, ?_⟩
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  linarith

/-- (G) For `ε > 0` there is `γ ∈ (0, 1/2]` such that for every `M`, eventually
`M^n · 2^(M²) · 2^X · (1/γ)^(γn²) · (1/(1-γ))^(n²) ≤ 2^((1+ε) X)` whenever `X ≥ n²/4 - 1`. -/
lemma real_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > (0 : ℝ), γ ≤ 1 / 2 ∧ ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ X : ℝ, (n : ℝ) ^ 2 / 4 - 1 ≤ X →
      (M : ℝ) ^ n * 2 ^ (M ^ 2) * (2 : ℝ) ^ X * (1 / γ) ^ (γ * n ^ 2) *
          (1 / (1 - γ)) ^ ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 + ε) * X) := by
  obtain ⟨γ, hγ, hγ2, hc⟩ := exists_small_entropy (δ := Real.log 2 * (ε / 8))
    (by positivity)
  refine ⟨γ, hγ, hγ2, fun M => ?_⟩
  have hA := tendsto_natCast_atTop_atTop (R := ℝ).eventually_ge_atTop
    (8 * ((M : ℝ) + (M : ℝ) ^ 2 + ε) / ε + 1)
  filter_upwards [hA] with n hn X hX
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1γ : 0 < 1 - γ := by linarith
  -- each factor as a power of `2`
  have hM : (M : ℝ) ^ n ≤ (2 : ℝ) ^ ((M : ℝ) * n) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    gcongr
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hM2 : (2 : ℝ) ^ (M ^ 2) = (2 : ℝ) ^ ((M : ℝ) ^ 2) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hγn : (1 / γ) ^ (γ * (n : ℝ) ^ 2) * (1 / (1 - γ)) ^ ((n : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (ε / 8 * (n : ℝ) ^ 2) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg (n : ℝ))
    nlinarith
  calc (M : ℝ) ^ n * 2 ^ (M ^ 2) * (2 : ℝ) ^ X * (1 / γ) ^ (γ * n ^ 2) *
          (1 / (1 - γ)) ^ ((n : ℝ) ^ 2)
      = (M : ℝ) ^ n * 2 ^ (M ^ 2) * (2 : ℝ) ^ X * ((1 / γ) ^ (γ * n ^ 2) *
          (1 / (1 - γ)) ^ ((n : ℝ) ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ ((M : ℝ) * n) * (2 : ℝ) ^ ((M : ℝ) ^ 2) * (2 : ℝ) ^ X *
          (2 : ℝ) ^ (ε / 8 * (n : ℝ) ^ 2) := by
        rw [hM2]; gcongr
    _ = (2 : ℝ) ^ ((M : ℝ) * n + (M : ℝ) ^ 2 + X + ε / 8 * (n : ℝ) ^ 2) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((1 + ε) * X) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hn' : 8 * ((M : ℝ) + (M : ℝ) ^ 2 + ε) ≤ ε * n := by
          have := (div_le_iff₀ hε).1 (le_trans (le_add_of_nonneg_right zero_le_one) hn)
          linarith
        have hn1 : (1 : ℝ) ≤ n := by
          have : 0 ≤ 8 * ((M : ℝ) + (M : ℝ) ^ 2 + ε) / ε := by positivity
          linarith
        have hM0 : (0 : ℝ) ≤ M := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hn' (by linarith : (0 : ℝ) ≤ n),
          mul_le_mul_of_nonneg_left hX hε.le, sq_nonneg (M : ℝ)]

end Erdos59EFR
