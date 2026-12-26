import Target
import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Tactic.NormNum

lemma hyper4_zero (x : ℕ) : hyperoperation 4 x 0 = 1 := hyperoperation_ge_three_eq_one 1 x

lemma hyper4_succ (x k : ℕ) : hyperoperation 4 x (k + 1) = x ^ hyperoperation 4 x k := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, hyperoperation_recursion, hyperoperation_three]

lemma hyper4_one (x : ℕ) : hyperoperation 4 x 1 = x := by
  rw [hyper4_succ, hyper4_zero, pow_one]

lemma hyper4_two (x : ℕ) : hyperoperation 4 x 2 = x ^ x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, hyper4_succ, hyper4_one]

lemma hyper4_pos (x : ℕ) (hx : 2 ≤ x) (k : ℕ) : 1 ≤ hyperoperation 4 x k := by
  cases k with
  | zero => rw [hyper4_zero]
  | succ k =>
    rw [hyper4_succ]
    exact Nat.one_le_pow _ _ (by omega)

lemma hyper4_ge_base (x : ℕ) (hx : 2 ≤ x) (k : ℕ) (hk : 1 ≤ k) : x ≤ hyperoperation 4 x k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [hyper4_succ]
  have hpos : 1 ≤ hyperoperation 4 x j := hyper4_pos x hx j
  calc x = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ hyperoperation 4 x j := Nat.pow_le_pow_right (by omega) hpos

lemma hyper4_mono_height (x : ℕ) (hx : 2 ≤ x) {a b : ℕ} (h : a ≤ b) :
    hyperoperation 4 x a ≤ hyperoperation 4 x b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with hEq | hLt
    · subst hEq; exact le_rfl
    · have hab : a ≤ b := by omega
      have h1 : hyperoperation 4 x a ≤ hyperoperation 4 x b := ih hab
      have h2 : hyperoperation 4 x b ≤ hyperoperation 4 x (b + 1) := by
        rw [hyper4_succ]
        by_cases hb : b = 0
        · subst hb
          rw [hyper4_zero, pow_one]
          omega
        · have hb1 : 1 ≤ b := by omega
          have hxle : x ≤ hyperoperation 4 x b := hyper4_ge_base x hx b hb1
          have hpow : hyperoperation 4 x b < 2 ^ hyperoperation 4 x b := Nat.lt_two_pow_self
          have hbase : 2 ^ hyperoperation 4 x b ≤ x ^ hyperoperation 4 x b :=
            Nat.pow_le_pow_left hx _
          omega
      exact le_trans h1 h2

lemma hyper4_three (x : ℕ) : hyperoperation 4 x 3 = x ^ (x ^ x) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, hyper4_succ, hyper4_two]

lemma val_22 : interchangedTowerSum 2 2 = 8 := by
  unfold interchangedTowerSum
  rw [hyper4_two]
  norm_num

lemma val_23 : interchangedTowerSum 2 3 = 43 := by
  unfold interchangedTowerSum
  rw [hyper4_three, hyper4_two]
  norm_num

lemma val_24 : interchangedTowerSum 2 4 = 65792 := by
  unfold interchangedTowerSum
  have h24 : hyperoperation 4 2 4 = 65536 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ, hyper4_three]
    norm_num
  have h42 : hyperoperation 4 4 2 = 256 := by
    rw [hyper4_two]
    norm_num
  rw [h24, h42]

lemma val_33 : interchangedTowerSum 3 3 = 15251194969974 := by
  unfold interchangedTowerSum
  rw [hyper4_three]
  norm_num

lemma h24_eq : hyperoperation 4 2 4 = 65536 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ, hyper4_three]
  norm_num

lemma h25_eq : hyperoperation 4 2 5 = 2 ^ 65536 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, hyper4_succ, h24_eq]

lemma h52_eq : hyperoperation 4 5 2 = 3125 := by
  rw [hyper4_two]
  norm_num

lemma t_eq : interchangedTowerSum 2 5 = 2 ^ 65536 + 3125 := by
  unfold interchangedTowerSum
  rw [h25_eq, h52_eq]

def sqpow (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => sqpow a k * sqpow a k

lemma sqpow_eq (a : ℕ) : ∀ k, sqpow a k = a ^ (2 ^ k)
  | 0 => by simp [sqpow]
  | k + 1 => by
    rw [sqpow, sqpow_eq a k, ← pow_add]
    congr 1
    rw [pow_succ]
    omega

lemma p2_16 : sqpow 2 16 = 2 ^ 65536 := by
  rw [sqpow_eq]
  norm_num

def ten19728 : ℕ := sqpow 10 14 * sqpow 10 11 * sqpow 10 10 * sqpow 10 8 * sqpow 10 4

lemma ten19728_eq : ten19728 = 10 ^ 19728 := by
  unfold ten19728
  rw [sqpow_eq, sqpow_eq, sqpow_eq, sqpow_eq, sqpow_eq]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  norm_num

def ten19729 : ℕ := ten19728 * 10

lemma ten19729_eq : ten19729 = 10 ^ 19729 := by
  unfold ten19729
  rw [ten19728_eq, ← pow_succ]

lemma digit_lower_sq : ten19728 ≤ sqpow 2 16 := by decide

lemma digit_upper_sq : sqpow 2 16 + 3125 < ten19729 := by decide

lemma digit_lower : 10 ^ 19728 ≤ interchangedTowerSum 2 5 := by
  rw [t_eq, ← ten19728_eq, ← p2_16]
  have h := digit_lower_sq
  exact le_trans h (Nat.le_add_right _ _)

lemma digit_upper : interchangedTowerSum 2 5 < 10 ^ 19729 := by
  rw [t_eq, ← ten19729_eq, ← p2_16]
  exact digit_upper_sq

lemma two_pow_double (m : ℕ) (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have ih' := ih hm1
      rw [pow_succ]
      omega

lemma above_t_of_exp {a e : ℕ} (ha : 2 ≤ a) (he : 65537 ≤ e) :
    interchangedTowerSum 2 5 < a ^ e := by
  have hpow : 2 ^ 65537 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hbase : 2 ^ e ≤ a ^ e := Nat.pow_le_pow_left ha _
  have hdouble : 2 ^ 65537 = 2 * 2 ^ 65536 := by
    rw [show (65537 : ℕ) = 65536 + 1 from rfl, pow_succ]
    exact Nat.mul_comm _ _
  rw [t_eq]
  omega

lemma h26_gt : interchangedTowerSum 2 5 < hyperoperation 4 2 6 := by
  have h : hyperoperation 4 2 6 = 2 ^ hyperoperation 4 2 5 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, hyper4_succ]
  rw [h, h25_eq]
  exact above_t_of_exp (by norm_num) (by
    have : 65537 ≤ 2 ^ 65536 := by
      have hd := two_pow_double 65536 (by norm_num)
      omega
    exact this)

lemma left_two_large (y : ℕ) (hy : 6 ≤ y) :
    interchangedTowerSum 2 5 ≤ interchangedTowerSum 2 y := by
  have hmono : hyperoperation 4 2 6 ≤ hyperoperation 4 2 y :=
    hyper4_mono_height 2 (by norm_num) hy
  have hbig := h26_gt
  unfold interchangedTowerSum at hbig ⊢
  omega

lemma right_two_large (x : ℕ) (hx : 6 ≤ x) :
    interchangedTowerSum 2 5 ≤ interchangedTowerSum x 2 := by
  have hswap : interchangedTowerSum x 2 = interchangedTowerSum 2 x := by
    unfold interchangedTowerSum at *
    omega
  rw [hswap]
  exact left_two_large x hx

lemma both_ge_three_large (x y : ℕ) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hnot : ¬ (x = 3 ∧ y = 3)) :
    interchangedTowerSum 2 5 < interchangedTowerSum x y := by
  by_cases hy4 : 4 ≤ y
  · have hxx : 27 ≤ x ^ x := by
      have : 3 ^ 3 ≤ x ^ x := by
        calc 3 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx _
          _ ≤ x ^ x := Nat.pow_le_pow_right (by omega) hx
      norm_num at this
      exact this
    have hcube : 3 ^ 27 ≤ x ^ (x ^ x) := by
      calc 3 ^ 27 ≤ x ^ 27 := Nat.pow_le_pow_left hx _
        _ ≤ x ^ (x ^ x) := Nat.pow_le_pow_right (by omega) hxx
    have h27 : 65537 ≤ 3 ^ 27 := by norm_num
    have hexp : 65537 ≤ hyperoperation 4 x 3 := by
      rw [hyper4_three]
      omega
    have h4 : hyperoperation 4 x 4 = x ^ hyperoperation 4 x 3 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ]
    have hbig4 : interchangedTowerSum 2 5 < hyperoperation 4 x 4 := by
      rw [h4]
      exact above_t_of_exp (by omega) hexp
    have hmono : hyperoperation 4 x 4 ≤ hyperoperation 4 x y :=
      hyper4_mono_height x (by omega) hy4
    rw [h4] at hmono hbig4
    unfold interchangedTowerSum at *
    omega
  · have hy3 : y = 3 := by omega
    have hx4 : 4 ≤ x := by omega
    subst hy3
    have h34 : hyperoperation 4 3 4 = 3 ^ hyperoperation 4 3 3 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, hyper4_succ]
    have h33 : hyperoperation 4 3 3 = 3 ^ 27 := by
      rw [hyper4_three]
      norm_num
    have h27 : 65537 ≤ 3 ^ 27 := by norm_num
    have hbig : interchangedTowerSum 2 5 < hyperoperation 4 3 4 := by
      rw [h34, h33]
      exact above_t_of_exp (by norm_num) h27
    have hmono : hyperoperation 4 3 4 ≤ hyperoperation 4 3 x :=
      hyper4_mono_height 3 (by norm_num) hx4
    rw [h34] at hmono hbig
    unfold interchangedTowerSum at *
    omega

lemma classify_lt (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hlt : interchangedTowerSum x y < interchangedTowerSum 2 5) :
    interchangedTowerSum x y = 8 ∨ interchangedTowerSum x y = 43 ∨
      interchangedTowerSum x y = 65792 ∨ interchangedTowerSum x y = 15251194969974 := by
  by_cases hx2 : x = 2
  · subst hx2
    by_cases h5 : 5 ≤ y
    · by_cases hy5 : y = 5
      · subst hy5
        omega
      · have hy6 : 6 ≤ y := by omega
        have := left_two_large y hy6
        omega
    · have : y = 2 ∨ y = 3 ∨ y = 4 := by omega
      rcases this with rfl | rfl | rfl
      · left; exact val_22
      · right; left; exact val_23
      · right; right; left; exact val_24
  · by_cases hy2 : y = 2
    · subst hy2
      by_cases hx5 : x = 5
      · subst hx5
        have hswap : interchangedTowerSum 5 2 = interchangedTowerSum 2 5 := by
          unfold interchangedTowerSum
          omega
        omega
      · by_cases hx6 : 6 ≤ x
        · have := right_two_large x hx6
          omega
        · have : x = 3 ∨ x = 4 := by omega
          rcases this with rfl | rfl
          · right; left
            unfold interchangedTowerSum
            rw [hyper4_two, hyper4_three]
            norm_num
          · right; right; left
            have h24 : hyperoperation 4 2 4 = 65536 := h24_eq
            have h42 : hyperoperation 4 4 2 = 256 := by
              rw [hyper4_two]
              norm_num
            unfold interchangedTowerSum
            rw [h42, h24]
    · have hx3 : 3 ≤ x := by omega
      have hy3 : 3 ≤ y := by omega
      by_cases hboth : x = 3 ∧ y = 3
      · rcases hboth with ⟨rfl, rfl⟩
        right; right; right; exact val_33
      · have := both_ge_three_large x y hx3 hy3 hboth
        omega

lemma four_lt_t : 8 < interchangedTowerSum 2 5 ∧ 43 < interchangedTowerSum 2 5 ∧
    65792 < interchangedTowerSum 2 5 ∧ 15251194969974 < interchangedTowerSum 2 5 := by
  rw [t_eq]
  have h : 15251194969974 < 2 ^ 50 := by norm_num
  have h2 : 2 ^ 50 ≤ 2 ^ 65536 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨t_eq, digit_lower, digit_upper, ?_⟩
  refine ⟨({8, 43, 65792, 15251194969974} : Finset ℕ), ?_, ?_⟩
  · decide
  · intro n
    constructor
    · intro hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      have ht := four_lt_t
      rcases hn with rfl | rfl | rfl | rfl
      · exact ⟨ht.1, ⟨2, 2, by norm_num, by norm_num, val_22⟩⟩
      · exact ⟨ht.2.1, ⟨2, 3, by norm_num, by norm_num, val_23⟩⟩
      · exact ⟨ht.2.2.1, ⟨2, 4, by norm_num, by norm_num, val_24⟩⟩
      · exact ⟨ht.2.2.2, ⟨3, 3, by norm_num, by norm_num, val_33⟩⟩
    · intro hn
      rcases hn with ⟨hlt, x, y, hx, hy, hxy⟩
      have hclass := classify_lt x y hx hy (by rw [hxy]; exact hlt)
      rw [hxy] at hclass
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hclass
