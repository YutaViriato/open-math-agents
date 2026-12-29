import OMAStatements.S_oeis_a027483

-- Problem: A027483: Second subdiagonal of triangle A027478, constructed from the Stirling numbers of the first kind.
-- Upstream: formal-conjectures statements/oeis-a027483.lean:0 (declaration OMA.S_oeis_a027483.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)

open OMA.S_oeis_a027483 PowerSeries

private lemma s1 (n : ℕ) : (Nat.stirlingFirst (n + 1) n : ℚ) = (n + 1 : ℚ) * n / 2 := by
  rw [Nat.stirlingFirst_succ_self_left, Nat.cast_choose_two, Nat.cast_add_one]; ring

private lemma s2 (n : ℕ) :
    (Nat.stirlingFirst (n + 2) n : ℚ) = (n + 2 : ℚ) * (n + 1) * n * (3 * n + 5) / 24 := by
  induction n with
  | zero => simp [Nat.stirlingFirst]
  | succ k ih =>
    rw [Nat.stirlingFirst_succ_succ (k + 2) k]
    push_cast; rw [s1 (k + 1), ih]; push_cast; ring

private def P (m : ℕ) : ℚ :=
  let q : ℚ := m
  (q + 3) * (q + 2) * (q + 1) * (3 * q + 8) / 24 * (1 + (q + 3) * (q + 2) + ((q + 3) * (q + 2)) ^ 2) +
    (q + 3) * (q + 2) ^ 2 * (q + 1) / 4 * ((q + 3) + (q + 3) ^ 2 + (q + 3) ^ 2 * (q + 2))

private lemma ac (m : ℕ) : a (m + 3) = P m := by
  have az (i k : ℕ) (h : i < k) : A i k = 0 := by
    simp [A, Nat.stirlingFirst_eq_zero_of_lt h]
  have s3 (g : ℕ → ℚ) (h : ∀ l ≤ m, g l = 0) :
      ∑ l ∈ Finset.Icc 1 (m + 3), g l = g (m + 1) + g (m + 2) + g (m + 3) := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_eq_zero fun l hl => h l (Finset.mem_Icc.mp hl).2]
    ring
  change ((m + 3).factorial : ℚ) ^ 3 *
    ∑ k ∈ Finset.Icc 1 (m + 3), ∑ l ∈ Finset.Icc 1 (m + 3), A (m + 3) k * A k l * A l (m + 1) = P m
  have hinner (k : ℕ) : ∑ l ∈ Finset.Icc 1 (m + 3), A (m + 3) k * A k l * A l (m + 1) =
      A (m + 3) k * A k (m + 1) * A (m + 1) (m + 1) +
      A (m + 3) k * A k (m + 2) * A (m + 2) (m + 1) +
      A (m + 3) k * A k (m + 3) * A (m + 3) (m + 1) :=
    s3 _ fun l hl => by rw [az l (m + 1) (by omega), mul_zero]
  simp_rw [hinner]
  rw [s3 _ fun k hk => by
    rw [az k (m + 1) (by omega), az k (m + 2) (by omega), az k (m + 3) (by omega)]; ring]
  rw [az (m + 1) (m + 2) (by omega), az (m + 1) (m + 3) (by omega), az (m + 2) (m + 3) (by omega)]
  simp only [mul_zero, zero_mul, add_zero, A, P, s1 (m + 1), s1 (m + 2), s2 (m + 1),
    Nat.stirlingFirst_self, Nat.factorial_succ]
  push_cast; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a027483.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, ac]
    dsimp [P]; push_cast; ring
  · rw [mul_assoc]; congr 1
    rw [show (fun n => a (n + 3)) = P from funext ac]
    rw [show mk P * (1 - X) ^ 9 = mk P - C 9 * (mk P * X ^ 1) + C 36 * (mk P * X ^ 2) -
          C 84 * (mk P * X ^ 3) + C 126 * (mk P * X ^ 4) - C 126 * (mk P * X ^ 5) +
          C 84 * (mk P * X ^ 6) - C 36 * (mk P * X ^ 7) + C 9 * (mk P * X ^ 8) - mk P * X ^ 9
        by simp only [map_ofNat]; ring,
      show (X ^ 5 + 112 * X ^ 4 + 1072 * X ^ 3 + 2312 * X ^ 2 + 1367 * X + 176 : PowerSeries ℚ) =
          C 176 + C 1367 * X ^ 1 + C 2312 * X ^ 2 + C 1072 * X ^ 3 + C 112 * X ^ 4 + X ^ 5
        by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
    rcases Nat.lt_or_ge n 9 with hn | hn
    · interval_cases n <;> norm_num [P]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub]
      dsimp [P]; push_cast; ring
