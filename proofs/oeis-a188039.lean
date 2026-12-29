import OMAStatements.S_oeis_a188039

namespace OMA.S_oeis_a188039

open Real

lemma r_sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)

lemma r_gt : 1 < √2 := by nlinarith [r_sq, sqrt_nonneg 2]

lemma r_lt : √2 < 3 / 2 := by nlinarith [r_sq, sqrt_nonneg 2]

lemma fl2r : ⌊2 * √2⌋ = 2 := by
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [r_gt, r_lt]

lemma zero_iff (n : ℕ) : (1 ≤ n ∧ s n = 0) ↔ ∃ k, f k = n := by
  constructor
  · rintro ⟨hn, hs⟩
    set q := ⌊(n : ℝ) * √2⌋
    have hq1 : (n : ℝ) * √2 < q + 1 := Int.lt_floor_add_one _
    have hq2 : (q : ℝ) - 2 ≤ (n : ℝ) * √2 - 2 * √2 := by
      have hf : ⌊(n : ℝ) * √2 - 2 * √2⌋ = q - 2 := by unfold s at hs; rw [fl2r] at hs; omega
      have hle := Int.floor_le ((n : ℝ) * √2 - 2 * √2); rw [hf] at hle; push_cast at hle; linarith
    have hk0 : 0 ≤ 3 * (n : ℤ) - 2 * q - 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (-1 : ℝ) < 3 * (n : ℝ) - 2 * q - 2 := by nlinarith [r_gt, r_lt]
      have : (-1 : ℤ) < 3 * (n : ℤ) - 2 * q - 2 := by exact_mod_cast this
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hk0
    have hkr : (k : ℝ) = 3 * (n : ℝ) - 2 * q - 2 := by simpa using congrArg (Int.cast (R := ℝ)) hk.symm
    have hkey : (k : ℝ) * √2 - (3 * (q : ℝ) - 4 * n + 2) =
        (3 + 2 * √2) * ((n : ℝ) * √2 - q - 2 * √2 + 2) := by
      rw [hkr]; linear_combination (-2 * (n : ℝ) + 4) * r_sq
    have hlo : 0 ≤ (k : ℝ) * √2 - (3 * (q : ℝ) - 4 * n + 2) := by
      rw [hkey]; exact mul_nonneg (by linarith [r_gt]) (by linarith)
    have hhi : (k : ℝ) * √2 - (3 * (q : ℝ) - 4 * n + 2) < 1 := by
      rw [hkey]
      have : (3 + 2 * √2) * (3 - 2 * √2) = 1 := by nlinarith [r_sq]
      nlinarith [r_gt]
    have hp0 : 0 ≤ 3 * q - 4 * (n : ℤ) + 2 := by
      have : (-1 : ℝ) < 3 * (q : ℝ) - 4 * n + 2 := by nlinarith [r_gt, Nat.cast_nonneg (α := ℝ) k]
      have : (-1 : ℤ) < 3 * q - 4 * (n : ℤ) + 2 := by exact_mod_cast this
      omega
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hp0
    have hpr : (p : ℝ) = 3 * (q : ℝ) - 4 * n + 2 := by simpa using congrArg (Int.cast (R := ℝ)) hp.symm
    have hfl : ⌊(k : ℝ) * √2⌋₊ = p := by
      rw [Nat.floor_eq_iff (by positivity), hpr]; constructor <;> linarith
    exact ⟨k, by unfold f; rw [hfl]; omega⟩
  · rintro ⟨k, rfl⟩
    refine ⟨by unfold f; omega, ?_⟩
    set p := ⌊(k : ℝ) * √2⌋₊
    have hp0 : (p : ℝ) ≤ k * √2 := Nat.floor_le (by positivity)
    have hp1 : (k : ℝ) * √2 < p + 1 := Nat.lt_floor_add_one _
    have h1 : ⌊(f k : ℝ) * √2⌋ = 4 * (k : ℤ) + 2 + 3 * p := by
      rw [Int.floor_eq_iff]; unfold f; push_cast
      have e : (3 * (k : ℝ) + 2 + 2 * p) * √2 - (4 * k + 2 + 3 * p) =
          (3 - 2 * √2) * ((k : ℝ) * √2 - p) + (2 * √2 - 2) := by
        linear_combination (2 * (k : ℝ)) * r_sq
      constructor <;> nlinarith [r_gt, r_lt]
    have h2 : ⌊(f k : ℝ) * √2 - 2 * √2⌋ = 4 * (k : ℤ) + 3 * p := by
      rw [Int.floor_eq_iff]; unfold f; push_cast
      have e : (3 * (k : ℝ) + 2 + 2 * p) * √2 - 2 * √2 - (4 * k + 3 * p) =
          (3 - 2 * √2) * ((k : ℝ) * √2 - p) := by
        linear_combination (2 * (k : ℝ)) * r_sq
      constructor <;> nlinarith [r_gt, r_lt]
    unfold s; rw [h1, h2, fl2r]; ring

lemma f_strictMono : StrictMono f :=
  strictMono_nat_of_lt_succ fun k => by
    unfold f
    have := Nat.floor_le_floor (show (k : ℝ) * √2 ≤ ((k + 1 : ℕ) : ℝ) * √2 by push_cast; nlinarith [r_gt])
    omega

end OMA.S_oeis_a188039

open OMA.S_oeis_a188039 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188039.main := by
  have hr : Set.ofPred (fun n => 1 ≤ n ∧ s n = 0) = Set.range f := Set.ext zero_iff
  have hi : (Set.ofPred (fun n => 1 ≤ n ∧ s n = 0)).Infinite :=
    hr ▸ Set.infinite_range_of_injective f_strictMono.injective
  have hnth : Nat.nth (fun n => 1 ≤ n ∧ s n = 0) = f :=
    ((Nat.nth_strictMono hi).range_inj f_strictMono).mp ((Nat.range_nth_of_infinite hi).trans hr)
  intro n _
  simp [a, hnth]
