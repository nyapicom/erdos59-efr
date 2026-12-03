module

public import Erdos59EFR

/-!
# Proof of the statement in `Challenge.lean`

Let `r + 1 = χ(H)` and `X = ex(n, H)`. Every `H`-free graph on `Fin n` is, up to `γ n²` edges,
a blow-up of a `K_{r+1}`-free graph on `M` labels (`exists_blowup_approx`, from the regularity
lemma and the embedding lemma). Counting these (`ncard_approx_le`) and bounding
`ex(n, K_{r+1}) ≤ ex(n, H)` (`extremalNumber_top_le`) and the binomial sum (`sum_choose_le`)
gives `numFree H n ≤ M^n 2^(M²) 2^X (1/γ)^(γn²) (1/(1-γ))^(n²)`, which is at most
`2^((1+ε)X)` for large `n` since `X ≥ n²/4 - 1` (`real_bound`).
-/

public section

namespace Erdos59EFR

open Finset Filter SimpleGraph

/-- Erdős–Frankl–Rödl: for non-bipartite `H`, the number of labelled `H`-free graphs on `n`
vertices is at most `2^((1+ε) ex(n, H))` for large `n`. -/
theorem erdos_frankl_rodl {k : ℕ} (H : SimpleGraph (Fin k)) (hH : ¬ H.IsBipartite) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (numFree H n : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (extremalNumber n H : ℝ)) := by
  classical
  intro ε hε
  -- the chromatic number `r + 1`
  have hex : ∃ c, H.Colorable c := ⟨_, H.colorable_of_fintype⟩
  have hc3 : 3 ≤ Nat.find hex := by
    by_contra h
    exact hH ((Nat.find_spec hex).mono (by omega))
  set r := Nat.find hex - 1 with hr
  have hcol : H.Colorable (r + 1) := by
    rw [hr, Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hex
  have hnr : ¬ H.Colorable r := Nat.find_min hex (by omega)
  -- `H ⊑ K_{r+1}(k)`
  have hHK : H ⊑ completeEquipartiteGraph (r + 1) k := by
    obtain ⟨C⟩ := hcol
    refine isContained_completeEquipartiteGraph_of_colorable C k fun i => ?_
    simpa using Fintype.card_subtype_le (fun v => v ∈ C.colorClass i)
  obtain ⟨γ, hγ, hγ2, hreal⟩ := real_bound hε
  obtain ⟨M, hM⟩ := exists_blowup_approx r k hγ
  filter_upwards [hM, hreal M] with n hn hrn
  set X : ℝ := (extremalNumber n H : ℝ)
  set q : ℕ := ⌊γ * (n : ℝ) ^ 2⌋₊
  have hq : (q : ℝ) ≤ γ * n ^ 2 := Nat.floor_le (by positivity)
  -- `H`-free graphs are approximated by blow-ups
  have hsub : {G : SimpleGraph (Fin n) | H.Free G} ⊆
      {G : SimpleGraph (Fin n) | ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M),
        R.CliqueFree (r + 1) ∧ (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q} := by
    intro G hG
    have hK : (completeEquipartiteGraph (r + 1) k).Free G := fun hK => hG (hHK.trans hK)
    obtain ⟨f, R, hR, hcard⟩ := hn G hK
    exact ⟨f, R, hR, Nat.le_floor hcard⟩
  have h1 : (numFree H n : ℝ) ≤
      ({G : SimpleGraph (Fin n) | ∃ f : Fin n → Fin M, ∃ R : SimpleGraph (Fin M),
        R.CliqueFree (r + 1) ∧ (G.edgeSet \ (R.comap f).edgeSet).ncard ≤ q}.ncard : ℝ) := by
    unfold numFree
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  refine h1.trans ((ncard_approx_le n M r q).trans ?_)
  refine le_trans ?_ (hrn X (extremalNumber_ge_of_not_bipartite H hH n))
  have h2 : (2 : ℝ) ^ extremalNumber n (⊤ : SimpleGraph (Fin (r + 1))) ≤ (2 : ℝ) ^ X := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simp only [X]; exact_mod_cast extremalNumber_top_le H hnr n)
  have h3 : ∑ j ∈ range (q + 1), ((n ^ 2).choose j : ℝ) ≤
      (1 / γ) ^ (γ * n ^ 2) * (1 / (1 - γ)) ^ ((n : ℝ) ^ 2) := by
    refine (sum_choose_le (n ^ 2) q hγ hγ2).trans ?_
    have hγ1 : (1 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    have e : (1 / (1 - γ)) ^ (n ^ 2) = (1 / (1 - γ)) ^ ((n : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (div_nonneg zero_le_one (by linarith)) _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hγ1 hq
  have h0 : (0 : ℝ) ≤ (M : ℝ) ^ n * 2 ^ (M ^ 2) := by positivity
  calc _ ≤ (M : ℝ) ^ n * 2 ^ (M ^ 2) * (2 : ℝ) ^ X *
        ((1 / γ) ^ (γ * n ^ 2) * (1 / (1 - γ)) ^ ((n : ℝ) ^ 2)) := by
        gcongr
    _ = _ := by ring

end Erdos59EFR
