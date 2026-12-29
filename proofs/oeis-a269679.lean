import OMAStatements.S_oeis_a269679

-- Source: https://oeis.org/A269679
-- Credit: @etaubman

open OMA.S_oeis_a269679 PowerSeries Finset

namespace OMA_A269679

private def prev {n : ℕ} (a : Alphabet n) : Alphabet n :=
  if h : 0 < a.val then ⟨a.val - 1, by omega⟩ else ⟨n, by omega⟩

private lemma prev_iff {n : ℕ} (a c : Alphabet n) : a = cyclicNext c ↔ c = prev a := by
  have ha := a.2; have hc := c.2
  constructor <;> intro h <;> have hv := congrArg Fin.val h <;> ext <;>
    simp only [cyclicNext, prev] at hv ⊢ <;>
    by_cases h1 : c.val < n <;> by_cases h2 : 0 < a.val <;>
    simp only [h1, h2, ↓reduceDIte, Fin.val_zero] at hv ⊢ <;> omega

private lemma cyc_ne {n : ℕ} (hn : 2 ≤ n) (a : Alphabet n) :
    cyclicNext a ≠ a ∧ prev a ≠ a ∧ cyclicNext a ≠ prev a := by
  have ha := a.2
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    (have := congrArg Fin.val h; simp only [cyclicNext, prev] at this; split_ifs at this <;> simp at this <;> omega)

private lemma notallowed_card (n : ℕ) (hn : 2 ≤ n) :
    ((univ : Finset (Word n)).filter fun w => ¬allowed w).card = (n + 1) * (3 * n - 1) := by
  rw [card_filter]
  simp only [Fintype.sum_prod_type]
  have inner (a : Alphabet n) :
      ∑ b : Alphabet n, ∑ c : Alphabet n, ∑ d : Alphabet n, (if ¬allowed (a, b, c, d) then 1 else 0) =
        3 * n - 1 := by
    have hneq := cyc_ne hn a
    have hba (b : Alphabet n) (hb : b ≠ a) :
        ∑ c : Alphabet n, ∑ d : Alphabet n, (if ¬allowed (a, b, c, d) then 1 else 0) = 1 := by
      have eq1 : ∀ c d : Alphabet n, ¬allowed (a, b, c, d) ↔ c = b ∧ d = b := fun c d => by
        simp [allowed, two, allowedPair, hb.symm]; grind
      simp [eq1, ite_and]
    have haa : ∑ c : Alphabet n, ∑ d : Alphabet n, (if ¬allowed (a, a, c, d) then 1 else 0) =
        (n + 1) + (n - 2) := by
      rw [← add_sum_erase _ _ (mem_univ a)]
      have h1 : ∑ d : Alphabet n, (if ¬allowed (a, a, a, d) then 1 else 0) = n + 1 := by
        have : ∀ d : Alphabet n, ¬allowed (a, a, a, d) := fun d => by
          simp [allowed, two, allowedPair, hneq.1.symm]
        simp [this]
      have h2 : ∑ c ∈ univ.erase a, ∑ d : Alphabet n, (if ¬allowed (a, a, c, d) then 1 else 0) = n - 2 := by
        have eq2 : ∀ c ∈ univ.erase a,
            ∑ d : Alphabet n, (if ¬allowed (a, a, c, d) then 1 else 0) =
              if c ≠ cyclicNext a ∧ c ≠ prev a then 1 else 0 := fun c hc => by
          have hca : c ≠ a := ne_of_mem_erase hc
          have heq : ∀ d : Alphabet n, ¬allowed (a, a, c, d) ↔ d = c ∧ c ≠ cyclicNext a ∧ c ≠ prev a :=
            fun d => by simp [allowed, two, allowedPair, hca.symm, prev_iff, eq_comm]; tauto
          simp [heq, ite_and]
        rw [sum_congr rfl eq2, ← card_filter]
        have hs : (univ.erase a).filter (fun c => c ≠ cyclicNext a ∧ c ≠ prev a) =
            ((univ.erase a).erase (cyclicNext a)).erase (prev a) := by
          ext c; simp [and_comm, and_left_comm]
        rw [hs, card_erase_of_mem (by simp [hneq.2.1, hneq.2.2.symm]),
          card_erase_of_mem (by simp [hneq.1]), card_erase_of_mem (mem_univ a)]
        simp; omega
      rw [h1, h2]
    rw [← add_sum_erase _ _ (mem_univ a), haa, sum_congr rfl fun b hb => hba b (ne_of_mem_erase hb)]
    simp; omega
  simp only [inner, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma term_eq (n : ℕ) (hn : 2 ≤ n) :
    terms n = (n : ℤ) ^ 4 + 4 * n ^ 3 + 3 * n ^ 2 + 2 * n + 2 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Word n))) allowed
  rw [notallowed_card n hn] at h1
  have hu : (univ : Finset (Word n)).card = (n + 1) ^ 4 := by simp [Word, Alphabet]; ring
  rw [hu] at h1
  have ht : terms n = (count n : ℤ) := by cases n with | zero => omega | succ n => rfl
  have hz : (count n : ℤ) + ((n + 1) * (3 * n - 1) : ℕ) = ((n + 1) ^ 4 : ℕ) := by exact_mod_cast h1
  rw [ht]; push_cast [Nat.cast_sub (show 1 ≤ 3 * n by omega)] at hz; linarith

end OMA_A269679

open OMA_A269679 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269679.main := by
  have hrec (n : ℕ) : terms (n + 7) =
      5 * terms (n + 6) - 10 * terms (n + 5) + 10 * terms (n + 4) - 5 * terms (n + 3) + terms (n + 2) := by
    rw [term_eq (n + 7) (by omega), term_eq (n + 6) (by omega), term_eq (n + 5) (by omega),
      term_eq (n + 4) (by omega), term_eq (n + 3) (by omega), term_eq (n + 2) (by omega)]
    push_cast; ring
  refine ⟨fun n => by simpa using term_eq (n + 2) (by omega), hrec, ?_⟩
  have h0 : terms 0 = 0 := rfl
  have h1 : terms 1 = 10 := by decide +kernel
  obtain ⟨h2, h3, h4, h5, h6⟩ :
      terms 2 = 66 ∧ terms 3 = 224 ∧ terms 4 = 570 ∧ terms 5 = 1212 ∧ terms 6 = 2282 := by
    simp [term_eq]
  let F : PowerSeries ℤ := PowerSeries.mk terms
  have hL : (1 - X : PowerSeries ℤ) ^ 5 * F =
      F - C (5 : ℤ) * (X ^ 1 * F) + C (10 : ℤ) * (X ^ 2 * F) -
      C (10 : ℤ) * (X ^ 3 * F) + C (5 : ℤ) * (X ^ 4 * F) - X ^ 5 * F := by
    simp only [map_ofNat]; ring
  have hR : (2 * X * (5 + 8 * X - 3 * X ^ 2 + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) : PowerSeries ℤ) =
      C 10 * X ^ 1 + C 16 * X ^ 2 - C 6 * X ^ 3 + C 10 * X ^ 4 - C 8 * X ^ 5 + C 2 * X ^ 6 := by
    simp only [map_ofNat]; ring
  change (1 - X : PowerSeries ℤ) ^ 5 * F = _
  rw [hL, hR]
  ext d
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  by_cases hd : d < 7
  · interval_cases d <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ d by omega)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
    linarith [hrec m]
