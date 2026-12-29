import OMAStatements.S_oeis_a194959

namespace OMA.S_oeis_a194959

def L (r : ℕ) : List ℕ :=
  (List.range r).map fun j => if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * (r - j)

lemma g_eq (r : ℕ) : g r = L r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [g, ih, show p (r + 1) - 1 = (r + 1) / 2 by simp [p]]
    apply List.ext_getElem?
    intro j
    rcases lt_trichotomy j ((r + 1) / 2) with h | rfl | h
    · rw [List.getElem?_insertIdx_of_lt h]
      simp [L, show j < r by omega, show j < r + 1 by omega]; split_ifs <;> omega
    · rw [List.getElem?_insertIdx_self, if_pos (by simp [L]; omega)]
      simp [L, show (r + 1) / 2 < r + 1 by omega]
      split_ifs <;> omega
    · rw [List.getElem?_insertIdx_of_gt h]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      by_cases hi : i < r
      · simp [L, hi, show i + 1 < r + 1 by omega]; split_ifs <;> omega
      · simp [L, hi, show ¬ i + 1 < r + 1 by omega]

lemma flat_len (s : ℕ) : (((List.range s).map fun i => g (i + 1)).flatten).length = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.length_append, ih, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [g_eq]; simp only [L, List.length_map, List.length_range]
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

lemma A_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    A k (n + 1 - k) = if n + 1 ≤ 2 * k then 2 * n + 1 - 2 * k else 2 * k := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  set j := s + 1 + 1 - k
  have hj : 1 ≤ j ∧ j ≤ s + 1 := by omega
  have hlen : s + 1 ≤ s * (s + 1) / 2 + j := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · omega
    · have : 2 * s ≤ s * (s + 1) := by nlinarith
      omega
  unfold A a
  rw [show k + j - 1 = s + 1 by omega, show k + j - 2 = s by omega,
    show (s + 1) * s / 2 + j = s + 1 + (s * (s + 1) / 2 + j - (s + 1)) by rw [mul_comm]; omega,
    List.range_add, List.map_append, List.flatten_append,
    List.range_succ, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.getD_eq_getElem?_getD]
  rw [show s + 1 + (s * (s + 1) / 2 + j - (s + 1)) - 1 =
      (((List.range s).map fun i => g (i + 1)).flatten).length + (j - 1) by rw [flat_len]; omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [g_eq, L]; simp; omega), g_eq]
  simp [L, show j - 1 < s + 1 by omega]
  split_ifs <;> omega

lemma geom (m : ℕ) : (∑ j ∈ Finset.range m, 2 ^ (j + 1)) + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ 2 (m + 1)]; omega

end OMA.S_oeis_a194959

open OMA.S_oeis_a194959 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194959.main := by
  intro n hn
  have step1 : ∑ k ∈ Finset.Icc 1 n, A k (n + 1 - k) * pow2 k =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 ^ Nat.log 2 k = k),
        if n + 1 ≤ 2 * k then 2 * n + 1 - 2 * k else 2 * k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [A_eq n k hk.1 hk.2, pow2]; split_ifs <;> simp
  set m := Nat.log 2 n
  have hle : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hfil : (Finset.Icc 1 n).filter (fun k => 2 ^ Nat.log 2 k = k) =
      (Finset.range (m + 1)).image (2 ^ ·) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨Nat.log 2 k, Nat.lt_succ_of_le (Nat.log_mono_right h2), h3⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    exact ⟨⟨Nat.one_le_two_pow, (Nat.pow_le_pow_right (by decide) (by omega)).trans hle⟩,
      by rw [Nat.log_pow (by decide)]⟩
  rw [step1, hfil, Finset.sum_image (fun _ _ _ _ h => Nat.pow_right_injective le_rfl h),
    Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range m, (if n + 1 ≤ 2 * 2 ^ j then 2 * n + 1 - 2 * 2 ^ j else 2 * 2 ^ j) =
      ∑ j ∈ Finset.range m, 2 ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj)
    rw [if_neg (by rw [pow_succ'] at this; omega), pow_succ']
  rw [hsum, if_pos (by rw [← pow_succ']; omega)]
  have := geom m
  rw [← pow_succ']; omega
