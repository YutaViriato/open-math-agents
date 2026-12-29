import OMAStatements.S_oeis_a166872

-- OEIS A166872: values occurring exactly three times have the conjectured g.f.
-- Credit: @Squee451 (original proof).

open OMA.S_oeis_a166872 PowerSeries

private def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | j => ((j + 7) ^ 2 - 1) / 16

theorem OMA.solution : type_of% @OMA.S_oeis_a166872.main := by
  let s (k : ℕ) := Nat.sqrt (16 * k)
  let L (k : ℕ) := 2 * k + s k + 1
  have hL (n k : ℕ) (hn : 1 ≤ n) : (k : ℤ) ≤ a n ↔ L k ≤ n := by
    rw [a, Int.le_floor, Int.cast_natCast]
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 17 / 4 + 2 * n by positivity)
    have hp := Real.sqrt_nonneg (17 / 4 + 2 * (n : ℝ))
    have hs : (s k : ℝ) ^ 2 ≤ 16 * k := by exact_mod_cast Nat.sqrt_le' (16 * k)
    have ht : 16 * (k : ℝ) + 1 ≤ (s k + 1 : ℝ) ^ 2 := by
      exact_mod_cast (show 16 * k + 1 ≤ (s k + 1) ^ 2 from Nat.lt_succ_sqrt' (16 * k))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk' : (0 : ℝ) ≤ k := by positivity
    have hz : (0 : ℝ) ≤ s k := by positivity
    constructor
    · intro h
      have h1 : 17 / 4 + 2 * (n : ℝ) ≤ (n / 2 + 2 - k) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) < Real.sqrt (17 / 4 + 2 * n) := by nlinarith
      have hlt : (s k : ℝ) + 2 * k < n := by nlinarith
      have : s k + 2 * k < n := by exact_mod_cast hlt
      dsimp [L]; omega
    · intro h
      have h' : (2 * k + s k + 1 : ℝ) ≤ n := by exact_mod_cast h
      have hsq : (s k + 1 : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * k) ^ 2 := by nlinarith
      by_contra hc
      have hc' := not_le.mp hc
      have : ((n : ℝ) / 2 + 2 - k) ^ 2 < 17 / 4 + 2 * n := by nlinarith
      linarith
  have hmult (k : ℕ) : S_oeis_a166872.multiplicity k = L (k + 1) - L k := by
    have he : {n : ℕ | 1 ≤ n ∧ a n = (k : ℤ)} = (Finset.Ico (L k) (L (k + 1)) : Set ℕ) := by
      ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
      constructor
      · rintro ⟨hn, ha⟩
        exact ⟨(hL n k hn).1 (by omega), not_le.1 fun h => by have := (hL n (k + 1) hn).2 h; omega⟩
      · rintro ⟨h1, h2⟩
        have hn : 1 ≤ n := by dsimp [L] at h1; omega
        have := (hL n k hn).2 h1
        have := mt (hL n (k + 1) hn).1 (not_le.2 h2)
        exact ⟨hn, by omega⟩
    rw [S_oeis_a166872.multiplicity, he, Set.ncard_coe_finset, Nat.card_Ico]
  have hb2 (j : ℕ) (hj : 2 ≤ j) : b j = ((j + 7) ^ 2 - 1) / 16 := by
    rcases j with _ | _ | j <;> [omega; omega; rfl]
  refine ⟨b, strictMono_nat_of_lt_succ fun j => ?_, fun k => ?_, ?_⟩
  · rcases j with _ | _ | j
    · decide
    · decide
    · rw [hb2 _ (by omega), hb2 _ (by omega)]
      have h1 : (j + 1 + 1 + 1 + 7) ^ 2 = (j + 1 + 1 + 7) ^ 2 + 2 * j + 19 := by ring
      have h2 : 1 ≤ (j + 1 + 1 + 7) ^ 2 := by nlinarith
      omega
  · rw [hmult]
    have hmono : s k ≤ s (k + 1) := Nat.sqrt_le_sqrt (by omega)
    have h3 : L (k + 1) - L k = 3 ↔ s (k + 1) = s k + 1 := by dsimp [L]; omega
    rw [h3]
    by_cases hk : k < 4
    · constructor
      · rintro ⟨j, hj⟩
        rcases j with _ | _ | j
        · rw [← hj]; decide +kernel
        · rw [← hj]; decide +kernel
        · rw [hb2 _ (by omega)] at hj
          have : 81 ≤ (j + 1 + 1 + 7) ^ 2 := Nat.pow_le_pow_left (by omega : 9 ≤ _) 2
          omega
      · interval_cases k
        · intro h; exact absurd h (by decide +kernel)
        · intro _; exact ⟨0, rfl⟩
        · intro _; exact ⟨1, rfl⟩
        · intro h; exact absurd h (by decide +kernel)
    · constructor
      · rintro ⟨j, hj⟩
        rcases j with _ | _ | j
        · simp [b] at hj; omega
        · simp [b] at hj; omega
        · rw [hb2 _ (by omega)] at hj
          set m := j + 1 + 1 + 7
          have hm9 : 9 ≤ m := by omega
          have hm : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
          have hlo : (m - 1) ^ 2 ≤ 16 * k := by
            have : m ^ 2 + 1 = (m - 1) ^ 2 + 2 * m := by zify [show 1 ≤ m by omega]; ring
            omega
          have hhi : 16 * (k + 1) < (m + 1) ^ 2 := by
            have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
            omega
          have h1 : s k = m - 1 := (Nat.eq_sqrt'.mpr ⟨hlo, by
            rw [show m - 1 + 1 = m by omega]; omega⟩).symm
          have h2 : s (k + 1) = m := (Nat.eq_sqrt'.mpr ⟨by omega, hhi⟩).symm
          omega
      · intro h
        have hs8 : 8 ≤ s k := Nat.le_sqrt'.mpr (by omega)
        refine ⟨s (k + 1) - 7, ?_⟩
        rw [hb2 _ (by omega), show s (k + 1) - 7 + 7 = s (k + 1) by omega]
        have h1 : s (k + 1) ^ 2 ≤ 16 * (k + 1) := Nat.sqrt_le' (16 * (k + 1))
        have h2 : 16 * k < (s k + 1) ^ 2 := Nat.lt_succ_sqrt' (16 * k)
        rw [← h] at h2
        have h3 : 1 ≤ s (k + 1) ^ 2 := by nlinarith
        omega
  · ext n
    simp only [two_mul, mul_sub, mul_add, mul_one, map_add, map_sub,
      show ∀ f : PowerSeries ℤ, f * X = f * X ^ 1 from fun _ => by rw [pow_one],
      coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
    by_cases hn : n < 12
    · interval_cases n <;> norm_num [b]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 12 ≤ n)
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
      have hsh (j : ℕ) (hj : 2 ≤ j) : b (j + 8) = b j + j + 11 := by
        rw [hb2 _ (by omega), hb2 _ hj]
        have : 1 ≤ (j + 7) ^ 2 := by nlinarith
        have : (j + 8 + 7) ^ 2 - 1 = (j + 7) ^ 2 - 1 + (j + 11) * 16 := by grind
        omega
      have h1 := hsh (k + 2) (by omega)
      have h2 := hsh (k + 3) (by omega)
      have h3 := hsh (k + 4) (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
      omega
