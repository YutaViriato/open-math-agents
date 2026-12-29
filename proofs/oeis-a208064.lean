import OMAStatements.S_oeis_a208064

-- Original proof by @marcusbuffett in #33226, statement by @clementtrecourt.
-- Credit: @clementtrecourt, @marcusbuffett

namespace OMA.A208064

open OMA.S_oeis_a208064 PowerSeries Finset

abbrev Row := Fin 3 → Fin 2
abbrev LegalRow := {r : Row // r ≠ (fun _ => 0) ∧ r ≠ (fun _ => 1)}
def RowLE (a b : LegalRow) : Prop := ∀ c : Fin 3, a.val c ≤ b.val c
instance (a b : LegalRow) : Decidable (RowLE a b) := by unfold RowLE; infer_instance

def ChainCond {m : ℕ} (rows : Fin m → LegalRow) : Prop :=
  ∀ i j : Fin m, i ≤ j → RowLE (rows j) (rows i)
instance {m : ℕ} : DecidablePred (@ChainCond m) := fun _ => by unfold ChainCond; infer_instance

abbrev Chain (m : ℕ) := {rows : Fin m → LegalRow // ChainCond rows}

private def Good {n : ℕ} (x : Fin n → Row) : Prop :=
  (∀ i, x i ≠ (fun _ => 0) ∧ x i ≠ (fun _ => 1)) ∧
  ∀ (i : ℕ) (hi : i + 2 < n) (c : Fin 3), x ⟨i + 2, hi⟩ c ≤ x ⟨i, by omega⟩ c

private lemma dec_rules :
    (∀ r : Row, (((r 0 : ℕ), (r 1 : ℕ), (r 2 : ℕ)) ≠ (0, 0, 0) ∧
      ((r 0 : ℕ), (r 1 : ℕ), (r 2 : ℕ)) ≠ (1, 1, 1)) ↔ r ≠ (fun _ => 0) ∧ r ≠ (fun _ => 1)) ∧
    (∀ a b c : Fin 2, (((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 0, 1) ∧
      ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ (0, 1, 1)) ↔ c ≤ a) := by decide

private lemma avoids_iff {n : ℕ} (x : Fin n → Row) : avoids x = true ↔ Good x := by
  simp only [avoids, decide_eq_true_eq, Good]
  refine ⟨fun ⟨hor, ver⟩ => ⟨fun i => (dec_rules.1 _).mp (by simpa [S_oeis_a208064.get, i.2] using hor i i.2 0 (by decide)),
      fun i hi j => (dec_rules.2 _ (x ⟨i + 1, by omega⟩ j) _).mp
        (by simpa [S_oeis_a208064.get, show i < n by omega, show i + 1 < n by omega, hi, j.2] using ver i (by omega) j j.2)⟩,
    fun ⟨hor, ver⟩ => ⟨fun i hi j hj => by
        obtain rfl : j = 0 := by omega
        simpa [S_oeis_a208064.get, hi] using (dec_rules.1 _).mpr (hor ⟨i, hi⟩),
      fun i hi j hj => by
        simpa [S_oeis_a208064.get, show i < n by omega, show i + 1 < n by omega, show i + 2 < n by omega, hj] using
          (dec_rules.2 _ (x ⟨i + 1, by omega⟩ ⟨j, hj⟩) _).mpr (ver i (by omega) ⟨j, hj⟩)⟩⟩

private def rowsAt {n m : ℕ} (x : {x : Fin n → Row // Good x}) (e : ℕ)
    (h : ∀ i : Fin m, 2 * i.1 + e < n) : Chain m :=
  ⟨fun i => ⟨x.1 ⟨2 * i.1 + e, h i⟩, x.2.1 _⟩, by
    cases m with
    | zero => intro i; exact i.elim0
    | succ m =>
      intro i j hij c
      apply ((Fin.antitone_iff_succ_le (f := fun k : Fin (m + 1) => x.1 ⟨2 * k.1 + e, h k⟩ c)).mpr fun k => ?_) hij
      have hs : 2 * k.1 + e + 2 < n := by have := h k.succ; simp at this; omega
      have he : (⟨2 * (k.succ : ℕ) + e, h k.succ⟩ : Fin n) = ⟨2 * k.1 + e + 2, hs⟩ := Fin.ext (by simp; omega)
      change x.1 ⟨2 * (k.succ : ℕ) + e, h k.succ⟩ c ≤ x.1 ⟨2 * k.1 + e, h k.castSucc⟩ c
      rw [he]; exact x.2.2 _ hs c⟩

private def parityEquiv (n : ℕ) :
    {x : Fin n → Row // Good x} ≃ Chain (n / 2 + n % 2) × Chain (n / 2) where
  toFun x := (rowsAt x 0 fun i => by have := i.2; omega, rowsAt x 1 fun i => by have := i.2; omega)
  invFun p :=
    let mix (i : Fin n) : LegalRow :=
      if h : i.1 % 2 = 0 then p.1.1 ⟨i.1 / 2, by have := i.2; omega⟩ else p.2.1 ⟨i.1 / 2, by have := i.2; omega⟩
    ⟨fun i => (mix i).1, ⟨fun i => (mix i).2, fun i hi c => by
      by_cases hp : i % 2 = 0
      · simp only [mix, dif_pos hp, dif_pos (show (i + 2) % 2 = 0 by omega)]
        exact p.1.2 _ _ (show i / 2 ≤ (i + 2) / 2 by omega) c
      · simp only [mix, dif_neg hp, dif_neg (show (i + 2) % 2 ≠ 0 by omega)]
        exact p.2.2 _ _ (show i / 2 ≤ (i + 2) / 2 by omega) c⟩⟩
  left_inv x := Subtype.ext <| funext fun i => by
    by_cases h : i.1 % 2 = 0
    · simp only [dif_pos h, rowsAt]; exact congrArg x.1 (Fin.ext (by dsimp; omega))
    · simp only [dif_neg h, rowsAt]; exact congrArg x.1 (Fin.ext (by dsimp; omega))
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> apply Subtype.ext
    · simp (disch := omega) only [rowsAt, dif_pos]; exact congrArg (fun j => (p.1.1 j).1) (Fin.ext (by dsimp; omega))
    · simp (disch := omega) only [rowsAt, dif_neg]; exact congrArg (fun j => (p.2.1 j).1) (Fin.ext (by dsimp; omega))

private def W : ℕ → LegalRow → ℕ
  | 0, _ => 1
  | k + 1, r => ∑ s : LegalRow, if RowLE s r then W k s else 0

private def wt (r : LegalRow) : ℕ := (r.1 0 : ℕ) + (r.1 1 : ℕ) + (r.1 2 : ℕ)

private lemma W_steps :
    (∀ r : LegalRow, (∑ _s ∈ univ.filter (RowLE · r), (1 : ℕ)) = if wt r = 1 then 1 else 3) ∧
    (∀ r : LegalRow, (∑ s ∈ univ.filter (RowLE · r), (if wt s = 1 then (0 : ℕ) else 1)) =
      if wt r = 1 then 0 else 1) ∧
    (∑ _r : LegalRow, (1 : ℕ)) = 6 ∧
    (∑ r : LegalRow, if wt r = 1 then (0 : ℕ) else 1) = 3 := by decide +kernel

private lemma W_eq (k : ℕ) (r : LegalRow) : W k r = 1 + 2 * k * (if wt r = 1 then 0 else 1) := by
  induction k generalizing r with
  | zero => simp [W]
  | succ k ih =>
    simp only [W, ← sum_filter, ih, sum_add_distrib, ← mul_sum, W_steps.1, W_steps.2.1]
    split_ifs <;> omega

private lemma count_chain (k : ℕ) (r : LegalRow) :
    (∑ v : Fin k → LegalRow, if ChainCond (Fin.cons r v) then 1 else 0) = W k r := by
  induction k generalizing r with
  | zero =>
    simp only [W, Fintype.sum_unique]
    exact if_pos (show ChainCond (Fin.cons r default) from fun i j _ _ => by fin_cases i; fin_cases j; exact le_rfl)
  | succ k ih =>
    have hc (s : LegalRow) (v : Fin k → LegalRow) :
        ChainCond (Fin.cons r (Fin.cons s v)) ↔ RowLE s r ∧ ChainCond (Fin.cons s v) := by
      constructor
      · intro h; exact ⟨h 0 (Fin.succ 0) (Fin.zero_le _), fun i j hij => h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)⟩
      · rintro ⟨hs, hv⟩ i
        induction i using Fin.cases with
        | zero =>
          intro j; induction j using Fin.cases with
          | zero => exact fun _ _ => le_rfl
          | succ j' => exact fun _ c => (hv 0 j' (Fin.zero_le _) c).trans (hs c)
        | succ i' =>
          intro j; induction j using Fin.cases with
          | zero => intro hij; simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hij; omega
          | succ j' => exact fun hij => hv i' j' (Fin.succ_le_succ_iff.mp hij)
    rw [W, ← (Fin.consEquiv fun _ => LegalRow).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : RowLE s r
    · simpa [Fin.consEquiv, hc, h] using ih s
    · simp [Fin.consEquiv, hc, h]

private lemma chain_card (m : ℕ) : Fintype.card (Chain m) = if m = 0 then 1 else 6 * m := by
  cases m with
  | zero => decide
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k), Fintype.card_subtype, card_filter,
      ← (Fin.consEquiv fun _ => LegalRow).sum_comp, Fintype.sum_prod_type]
    have hsum : ∑ r : LegalRow, ∑ v : Fin k → LegalRow,
        (if ChainCond (Fin.cons r v) then 1 else 0) = ∑ r : LegalRow, W k r :=
      sum_congr rfl fun r _ => count_chain k r
    rw [show (∑ r : LegalRow, ∑ v : Fin k → LegalRow,
        if ChainCond ((Fin.consEquiv fun _ => LegalRow) (r, v)) then 1 else 0) = _ from hsum]
    simp only [W_eq, sum_add_distrib, ← mul_sum, W_steps.2.2.1, W_steps.2.2.2]; omega

private lemma a_card (n : ℕ) :
    a n = ((if n / 2 + n % 2 = 0 then 1 else 6 * (n / 2 + n % 2)) *
      (if n / 2 = 0 then 1 else 6 * (n / 2)) : ℕ) := by
  let e := (Equiv.subtypeEquivRight fun x : Fin n → Row =>
    show x ∈ univ.filter (fun x => avoids x) ↔ Good x by simp [avoids_iff]).trans (parityEquiv n)
  have h := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_prod, chain_card, chain_card] at h
  unfold a; exact_mod_cast h

end OMA.A208064

open OMA.A208064 OMA.S_oeis_a208064 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208064.main := by
  have form (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = 9 * (n : ℚ) ^ 2 - 9 * (n % 2 : ℕ) := by
    rw [a_card, if_neg (by omega), if_neg (by omega)]
    change (((6 * (n / 2 + n % 2)) * (6 * (n / 2)) : ℕ) : ℚ) = _
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have e : (n : ℚ) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by exact_mod_cast (show n = 2 * (n / 2) + n % 2 by omega)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hp | hp <;> rw [hp] at e ⊢ <;> rw [e] <;> ring
  refine ⟨?_, fun n hn he => by simp [form n hn, Nat.even_iff.mp he],
    fun n hn ho => by simp [form n hn, Nat.odd_iff.mp ho]⟩
  let b : ℕ → ℚ := fun n => if n < 1 then 0 else (a n : ℚ)
  let A : PowerSeries ℚ := PowerSeries.mk b
  have hL : A * ((1 - X) ^ 3 * (1 + X)) = A - C (2 : ℚ) * (X ^ 1 * A) + C (2 : ℚ) * (X ^ 3 * A) - X ^ 4 * A := by
    simp only [map_ofNat]; ring
  have hR : (6 * X * (1 + 4 * X + 2 * X ^ 3 - X ^ 4) : PowerSeries ℚ) =
      C (6 : ℚ) * X ^ 1 + C (24 : ℚ) * X ^ 2 + C (12 : ℚ) * X ^ 4 - C (6 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  change A * _ = _
  rw [hL, hR]
  ext d
  simp only [A, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
  by_cases hd : d < 6
  · interval_cases d <;> norm_num [b, a_card]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ d by omega)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, b, form,
      show (k + 6) % 2 = (k + 2) % 2 by omega, show (k + 5) % 2 = (k + 3) % 2 by omega]
    push_cast; ring
