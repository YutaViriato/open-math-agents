import OMAStatements.S_oeis_a142248

-- Problem: A142248 (Wu's recurrence for the odd numbers in A138123).
-- Credit: @bnb9001

namespace OMA_A142248_Proof

open OMA.S_oeis_a142248 Finset

lemma A_eq (n : ℕ) : A138123 n =
    (if 2 ∣ n + 1 then (L ((n + 1) / 2) : ℤ) else 0) +
    (if 3 ∣ n + 1 then (-1) ^ ((n + 1) / 3 + 1) else 0) := by
  have h : ∀ m ∈ Icc 1 n, T (n + 1 - m) m =
      (if 2 * m = n + 1 then (L m : ℤ) else 0) +
      (if 3 * m = 2 * (n + 1) then (-1) ^ (n + 1 - m + 1) else 0) := by
    intro m hm; simp only [mem_Icc] at hm; unfold T
    split_ifs <;> first | omega | (simp only [add_zero]; congr 2; omega)
  rw [A138123, sum_congr rfl h, sum_add_distrib]
  congr 1
  · by_cases hd : 2 ∣ n + 1
    · rw [if_pos hd, sum_eq_single ((n + 1) / 2)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · simp [mem_Icc]; omega
    · rw [if_neg hd, sum_eq_zero]; intro m _; rw [if_neg (by omega)]
  · by_cases hd : 3 ∣ n + 1
    · rw [if_pos hd, sum_eq_single (2 * (n + 1) / 3)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro b _ hb; rw [if_neg (by omega)]
      · simp [mem_Icc]; omega
    · rw [if_neg hd, sum_eq_zero]; intro m _; rw [if_neg (by omega)]

lemma L_rec (k : ℕ) : L (k + 3) = L (k + 2) + L (k + 1) := by
  simp [L, Nat.fib_add_two]; ring

lemma L_ge (k : ℕ) (hk : 2 ≤ k) : 2 ≤ L k := by
  have := Nat.fib_mono (show 3 ≤ k + 1 by omega)
  have : Nat.fib 3 = 2 := rfl
  unfold L; omega

lemma L_mod (k : ℕ) : L (k + 1) % 2 = if 3 ∣ k + 1 then 0 else 1 := by
  induction k using Nat.twoStepInduction with
  | zero | one => decide
  | more n h0 h1 =>
    rw [L_rec, Nat.add_mod, h0, h1]
    split_ifs <;> omega

def w (k : ℕ) : ℕ := L k - if 3 ∣ k then 1 else 0

lemma w_cast (k : ℕ) (hk : 1 ≤ k) : (w k : ℤ) = L k - if 3 ∣ k then 1 else 0 := by
  have : 1 ≤ L k := by
    rcases eq_or_lt_of_le hk with rfl | h
    · decide
    · have := L_ge k h; omega
  unfold w; split_ifs <;> omega

def g : ℕ → ℕ
  | 0 => 1
  | j + 1 => w (j + 3)

lemma g_strictMono : StrictMono g :=
  strictMono_nat_of_lt_succ fun j => by
    rcases j with _ | j
    · decide
    · have h1 := L_rec (j + 1); have h2 := L_ge (j + 2) (by omega)
      simp only [g, w, Nat.add_assoc, Nat.reduceAdd] at h1 ⊢; split_ifs <;> omega

lemma isTerm_iff (v : ℕ) : IsTerm v ↔ ∃ j, g j = v := by
  constructor
  · rintro ⟨hodd, n, hn, hA⟩
    rw [A_eq] at hA
    by_cases h2 : 2 ∣ n + 1
    · rw [if_pos h2] at hA
      set k := (n + 1) / 2
      have hwc := w_cast k (by omega)
      have hv : v = w k := by
        by_cases h3 : 3 ∣ n + 1
        · have ho : ((-1 : ℤ)) ^ ((n + 1) / 3 + 1) = -1 := Odd.neg_one_pow ⟨(n + 1) / 6, by omega⟩
          rw [if_pos h3, ho] at hA; rw [if_pos (by omega)] at hwc; omega
        · rw [if_neg h3] at hA; rw [if_neg (by omega)] at hwc; omega
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with hk | hk | hk
      · exact ⟨0, by rw [hv, hk]; decide⟩
      · exact ⟨1, by rw [hv, hk]; decide⟩
      · exact ⟨k - 2, by rw [show k - 2 = (k - 3) + 1 by omega, g, show k - 3 + 3 = k by omega, hv]⟩
    · rw [if_neg h2, zero_add] at hA
      refine ⟨0, ?_⟩
      split_ifs at hA
      · rcases neg_one_pow_eq_or ℤ ((n + 1) / 3 + 1) with h | h <;> (rw [h] at hA; simp [g]; omega)
      · rcases hodd with ⟨m, hm⟩; omega
  · rintro ⟨_ | j, rfl⟩
    · exact ⟨by decide, 1, le_rfl, by rw [A_eq]; decide⟩
    · refine ⟨?_, 2 * (j + 3) - 1, by omega, ?_⟩
      · have hm : L (j + 3) % 2 = if 3 ∣ j + 3 then 0 else 1 := L_mod (j + 2)
        have := L_ge (j + 3) (by omega)
        rw [Nat.odd_iff]; simp only [g, w]; split_ifs at hm ⊢ <;> omega
      · rw [A_eq, show 2 * (j + 3) - 1 + 1 = 2 * (j + 3) by omega, if_pos (by omega),
          show 2 * (j + 3) / 2 = j + 3 by omega, g, w_cast (j + 3) (by omega)]
        by_cases h3 : 3 ∣ j + 3
        · have ho : ((-1 : ℤ)) ^ (2 * (j + 3) / 3 + 1) = -1 := Odd.neg_one_pow ⟨(j + 3) / 3, by omega⟩
          rw [if_pos (by omega), if_pos h3, ho]; ring
        · rw [if_neg (by omega), if_neg h3]; ring

lemma nth_eq : Nat.nth IsTerm = g := by
  have hr : Set.ofPred IsTerm = Set.range g := Set.ext isTerm_iff
  have hi : (Set.ofPred IsTerm).Infinite := hr ▸ Set.infinite_range_of_injective g_strictMono.injective
  exact ((Nat.nth_strictMono hi).range_inj g_strictMono).mp ((Nat.range_nth_of_infinite hi).trans hr)

end OMA_A142248_Proof

open OMA.S_oeis_a142248 OMA_A142248_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a142248.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have ha : ∀ k ≥ 2, (a k : ℤ) = L (k + 1) - if 3 ∣ k + 1 then 1 else 0 := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simpa [a, nth_eq, g] using w_cast (j + 3) (by omega)
  have h1 := L_rec (m + 5); have h2 := L_rec (m + 2)
  simp (disch := omega) only [ha, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd] at *
  split_ifs <;> omega
