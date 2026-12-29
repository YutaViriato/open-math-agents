import OMAStatements.S_oeis_a251293
import Mathlib

-- Source: https://oeis.org/A251293.
-- Original proof by @physbuzz.

namespace OMA.P_oeis_a251293

open OMA.S_oeis_a251293 Real PowerSeries Finset

abbrev R := Fin 2 → Fin 4

def adj (r s : R) : Prop := (r 0 : ℕ) + r 1 + s 0 + s 1 ∈ ({3, 6, 9} : Finset ℕ)
instance (r s : R) : Decidable (adj r s) := by unfold adj; infer_instance

def c0 (r : R) : ℕ := if (r 0 : ℕ) + r 1 = 0 ∨ (r 0 : ℕ) + r 1 = 6 then 1 else 0
def c1 (r : R) : ℕ := if (r 0 : ℕ) + r 1 = 3 then 1 else 0
def c2 (r : R) : ℕ := if (r 0 : ℕ) + r 1 ∈ ({1, 2, 4, 5} : Finset ℕ) then 1 else 0

def f : ℕ → R → ℕ
  | 0, _ => 1
  | n + 1, r => ∑ s : R, if adj r s then f n s else 0

lemma c_steps :
    (∀ r : R, c0 r + c1 r + c2 r = 1) ∧
    (∀ r : R, (∑ s ∈ univ.filter (adj r), c0 s) = c0 r + 2 * c1 r) ∧
    (∀ r : R, (∑ s ∈ univ.filter (adj r), c1 s) = 4 * c0 r + 4 * c1 r) ∧
    (∀ r : R, (∑ s ∈ univ.filter (adj r), c2 s) = 5 * c2 r) ∧
    (∑ r : R, c0 r = 2) ∧ (∑ r : R, c1 r = 4) ∧ (∑ r : R, c2 r = 10) := by
  decide +kernel

def uv : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => let p := uv n; (p.1 + 4 * p.2, 2 * p.1 + 4 * p.2)

lemma f_eq (n : ℕ) (r : R) : f n r = (uv n).1 * c0 r + (uv n).2 * c1 r + 5 ^ n * c2 r := by
  induction n generalizing r with
  | zero => simpa [f, uv] using (c_steps.1 r).symm
  | succ n ih =>
    simp only [f, ← sum_filter, ih, sum_add_distrib, ← mul_sum,
      c_steps.2.1, c_steps.2.2.1, c_steps.2.2.2.1, uv, pow_succ]
    ring

open Classical in
lemma card_cons (n : ℕ) (r : R) :
    (∑ v : Fin n → R, if IsSolution (r :: List.ofFn v) then 1 else 0) = f n r := by
  induction n generalizing r with
  | zero => simp [f, IsSolution]
  | succ n ih =>
    rw [f, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    have hs (v : Fin n → R) :
        IsSolution (r :: s :: List.ofFn v) ↔ adj r s ∧ IsSolution (s :: List.ofFn v) := by
      simp [IsSolution, List.isChain_cons, adj]
    by_cases h : adj r s
    · simpa only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        hs, h, true_and, ↓reduceIte] using ih s
    · simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        hs, h, false_and, ↓reduceIte, sum_const_zero]

open Classical in
lemma a_eq (n : ℕ) : a n = (uv (n + 1)).2 + 10 * 5 ^ n := by
  have hof (l : List R) (hl : l.length = n + 1) :
      (List.ofFn fun i : Fin (n + 1) => l[i.val]'(hl.symm ▸ i.2)) = l :=
    List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_ofFn]
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃
      {v : Fin (n + 1) → R // IsSolution (List.ofFn v)} :=
    ⟨fun ⟨l, hl, hs⟩ => ⟨fun i => l[i.val]'(hl.symm ▸ i.2), by rwa [hof l hl]⟩,
     fun ⟨v, hs⟩ => ⟨List.ofFn v, by simp, hs⟩,
     fun ⟨l, hl, _⟩ => Subtype.ext (hof l hl),
     fun ⟨v, _⟩ => Subtype.ext <| funext fun i => by simp only [List.getElem_ofFn]⟩
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter, ← (Fin.consEquiv fun _ => R).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    card_cons, f_eq, sum_add_distrib, ← mul_sum,
    c_steps.2.2.2.2.1, c_steps.2.2.2.2.2.1, c_steps.2.2.2.2.2.2, uv]
  ring

lemma a_rec (n : ℕ) :
    (a (n + 3) : ℤ) = 10 * a (n + 2) - 21 * a (n + 1) - 20 * a n := by
  simp only [a_eq, uv, pow_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma uv_binet (n : ℕ) :
    ((uv n).1 : ℝ) = ((41 + 5 * √41) * ((5 + √41) / 2) ^ n + (41 - 5 * √41) * ((5 - √41) / 2) ^ n) / 82 ∧
    ((uv n).2 : ℝ) = ((41 + 7 * √41) * ((5 + √41) / 2) ^ n + (41 - 7 * √41) * ((5 - √41) / 2) ^ n) / 82 := by
  have hs : (√41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => norm_num [uv]
  | succ n ih =>
    simp only [uv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih.1, ih.2, pow_succ]
    constructor
    · linear_combination -(5 / 164) * (((5 + √41) / 2) ^ n + ((5 - √41) / 2) ^ n) * hs
    · linear_combination -(7 / 164) * (((5 + √41) / 2) ^ n + ((5 - √41) / 2) ^ n) * hs

end OMA.P_oeis_a251293

open OMA.S_oeis_a251293 OMA.P_oeis_a251293 Real PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a251293.main := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n from hn)
    simpa [Nat.add_assoc] using a_rec (m + 1)
  · let F : PowerSeries ℚ := PowerSeries.mk (fun n => (a (n + 1) : ℚ))
    have hL : F * ((1 - 5 * X) * (1 - 5 * X - 4 * X ^ 2)) =
        F - C (10 : ℚ) * (X ^ 1 * F) + C (21 : ℚ) * (X ^ 2 * F) + C (20 : ℚ) * (X ^ 3 * F) := by
      simp only [map_ofNat]; ring
    have hR : (4 * (21 - 99 * X - 80 * X ^ 2) : PowerSeries ℚ) =
        C (84 : ℚ) * X ^ 0 - C (396 : ℚ) * X ^ 1 - C (320 : ℚ) * X ^ 2 := by
      simp only [map_ofNat]; ring
    change F * _ = _
    rw [hL, hR]
    ext d
    simp only [F, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases lt_or_ge d 3 with hd | hd
    · interval_cases d <;> norm_num [a_eq, uv]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
      have h : (a (m + 4) : ℚ) = 10 * a (m + 3) - 21 * a (m + 2) - 20 * a (m + 1) := by
        exact_mod_cast a_rec (m + 1)
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
      linarith
  · have hs : (√41) ^ 2 = 41 := Real.sq_sqrt (by norm_num)
    have h10 : ((2 : ℝ) ^ n)⁻¹ * 10 ^ (1 + n) = 10 * 5 ^ n := by
      rw [pow_add, pow_one, mul_left_comm, ← inv_pow, ← mul_pow]; norm_num
    rw [a_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, (uv_binet (n + 1)).2,
      zpow_neg, zpow_natCast, pow_succ, div_pow, div_pow]
    simp only [div_eq_mul_inv, Nat.cast_ofNat]
    linear_combination (7 / 164) * ((5 + √41) ^ n + (5 - √41) ^ n) * ((2 : ℝ) ^ n)⁻¹ * hs - h10
