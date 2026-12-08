/-
  RootedChildFactorial.lean — Standalone Zero-Mathlib Lean 4.36.0 Formalization
  Companion to AIRR.SCIENCE record ARR-2026-70YEZS0RW882CVNM (v2)
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Zero external dependencies (no Mathlib, no Std/Batteries beyond Lean 4 core).
  Compiles with `lean -DwarningAsError=true`. Zero `sorry`, zero `native_decide`.
-/

namespace RootedChildFactorial

/-! ## Section 1: Factorials, Binomial Coefficients, and Combinatorial Families -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem fact_ne_zero (n : Nat) : fact n ≠ 0 :=
  Nat.ne_of_gt (fact_pos n)

theorem normalized_catalan_factor (n C : Nat) :
    (n + 1) * (fact n * C) = fact (n + 1) * C := by
  simp only [fact, Nat.mul_assoc]

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self m)]

theorem choose_mul_fact_eq (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [choose_zero_right, fact, Nat.sub_zero, Nat.one_mul]
    | succ j =>
      by_cases hjm : j + 1 = m + 1
      · have hj : j = m := by omega
        subst hj
        simp only [choose_self, Nat.sub_self, fact, Nat.one_mul, Nat.mul_one]
      · have hle1 : j ≤ m := by omega
        have hle2 : j + 1 ≤ m := by omega
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        have ih1 := ih j hle1
        have ih2 := ih (j + 1) hle2
        simp only [choose, hsub1]
        rw [Nat.add_mul]
        have t1 : choose m j * (fact (j + 1) * fact (m - j)) = (j + 1) * fact m := by
          have eq1 : fact (j + 1) * fact (m - j) = (j + 1) * (fact j * fact (m - j)) := by
            simp only [fact, Nat.mul_assoc]
          rw [eq1, Nat.mul_left_comm, ih1]
        have t2 : choose m (j + 1) * (fact (j + 1) * fact (m - j)) = (m - j) * fact m := by
          have eq2 : fact (m - j) = (m - j) * fact (m - (j + 1)) := by
            conv => lhs; rw [hsub2]
            simp only [fact]
            rw [← hsub2]
          rw [eq2, Nat.mul_left_comm (fact (j + 1)), ← Nat.mul_assoc,
              Nat.mul_comm (choose m (j + 1)) (m - j), Nat.mul_assoc, ih2]
        rw [t1, t2, ← Nat.add_mul]
        have hsum : (j + 1) + (m - j) = m + 1 := by omega
        rw [hsum]
        rfl

theorem choose_absorption (n k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) :
    k * choose n k = (n - k + 1) * choose n (k - 1) := by
  have h1 := choose_mul_fact_eq n k hkn
  have h2 := choose_mul_fact_eq n (k - 1) (by omega)
  have hfk : fact k = k * fact (k - 1) := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have hfs : fact (n - (k - 1)) = (n - k + 1) * fact (n - k) := by
    have heq : n - (k - 1) = (n - k) + 1 := by omega
    rw [heq]; rfl
  have hprod_pos : 0 < fact (k - 1) * fact (n - k) :=
    Nat.mul_pos (fact_pos _) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right hprod_pos
  have lhs_eq : k * choose n k * (fact (k - 1) * fact (n - k)) = fact n := by
    calc k * choose n k * (fact (k - 1) * fact (n - k))
        = choose n k * (k * fact (k - 1) * fact (n - k)) := by
          rw [Nat.mul_comm k (choose n k), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm k]
      _ = choose n k * (fact k * fact (n - k)) := by rw [← hfk]
      _ = fact n := h1
  have rhs_eq : (n - k + 1) * choose n (k - 1) * (fact (k - 1) * fact (n - k)) = fact n := by
    calc (n - k + 1) * choose n (k - 1) * (fact (k - 1) * fact (n - k))
        = choose n (k - 1) * ((n - k + 1) * (fact (k - 1) * fact (n - k))) := by
          rw [Nat.mul_comm (n - k + 1) (choose n (k - 1)), Nat.mul_assoc]
      _ = choose n (k - 1) * (fact (k - 1) * ((n - k + 1) * fact (n - k))) := by
          rw [Nat.mul_left_comm (n - k + 1) (fact (k - 1))]
      _ = choose n (k - 1) * (fact (k - 1) * fact (n - (k - 1))) := by rw [← hfs]
      _ = fact n := h2
  rw [lhs_eq, rhs_eq]

/-! ### Exact Closed-Form Catalan, Ballot, Forest-Ballot, Narayana, and Fuss-Catalan Numbers -/

def catalanClosed (n : Nat) : Nat :=
  choose (2 * n) n - choose (2 * n) (n + 1)

theorem catalanClosed_mul_succ (n : Nat) :
    (n + 1) * catalanClosed n = choose (2 * n) n := by
  cases n with
  | zero => rfl
  | succ m =>
    have habs := choose_absorption (2 * (m + 1)) (m + 2) (by omega) (by omega)
    have hsub : 2 * (m + 1) - (m + 2) + 1 = m + 1 := by omega
    have hk1 : m + 2 - 1 = m + 1 := by omega
    rw [hsub, hk1] at habs
    -- habs : (m + 2) * choose (2*(m+1)) (m+2) = (m + 1) * choose (2*(m+1)) (m+1)
    simp only [catalanClosed]
    rw [Nat.mul_sub_left_distrib, habs, ← Nat.mul_sub_right_distrib]
    have hd : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hd, Nat.one_mul]

theorem catalanClosed_eq_div (n : Nat) :
    catalanClosed n = choose (2 * n) n / (n + 1) := by
  rw [← catalanClosed_mul_succ n, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

theorem catalanClosed_ratio_recurrence (n : Nat) :
    (n + 2) * catalanClosed (n + 1) = (4 * n + 2) * catalanClosed n := by
  rw [catalanClosed_mul_succ (n + 1)]
  have h1 := catalanClosed_mul_succ n
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [Nat.mul_left_comm (n + 1) (4 * n + 2), h1]
  have hab2 : (2 * n + 1) * choose (2 * n) n = (n + 1) * choose (2 * n + 1) (n + 1) := by
    have hmul := choose_mul_fact_eq (2 * n + 1) (n + 1) (by omega)
    have hmul0 := choose_mul_fact_eq (2 * n) n (by omega)
    have hs1 : 2 * n + 1 - (n + 1) = n := by omega
    have hs0 : 2 * n - n = n := by omega
    rw [hs1] at hmul; rw [hs0] at hmul0
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos n) (fact_pos n))
    have lhs : (2 * n + 1) * choose (2 * n) n * (fact n * fact n) = fact (2 * n + 1) := by
      rw [Nat.mul_assoc, hmul0]; rfl
    have rhs : (n + 1) * choose (2 * n + 1) (n + 1) * (fact n * fact n) = fact (2 * n + 1) := by
      calc (n + 1) * choose (2 * n + 1) (n + 1) * (fact n * fact n)
          = choose (2 * n + 1) (n + 1) * ((n + 1) * fact n * fact n) := by
            rw [Nat.mul_comm (n + 1), Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm (n + 1)]
        _ = choose (2 * n + 1) (n + 1) * (fact (n + 1) * fact n) := rfl
        _ = fact (2 * n + 1) := hmul
    rw [lhs, rhs]
  have h2 : choose (2 * (n + 1)) (n + 1) = 2 * choose (2 * n + 1) (n + 1) := by
    have hsym : choose (2 * n + 1) n = choose (2 * n + 1) (n + 1) := by
      have ha := choose_mul_fact_eq (2 * n + 1) n (by omega)
      have hb := choose_mul_fact_eq (2 * n + 1) (n + 1) (by omega)
      have h1s : 2 * n + 1 - n = n + 1 := by omega
      have h2s : 2 * n + 1 - (n + 1) = n := by omega
      rw [h1s] at ha; rw [h2s] at hb
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos n) (fact_pos (n + 1)))
      rw [ha, Nat.mul_comm (fact n) (fact (n + 1)), hb]
    have hstep : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hstep, choose, hsym]
    omega
  rw [h2]
  calc (n + 1) * (2 * choose (2 * n + 1) (n + 1))
      = 2 * ((n + 1) * choose (2 * n + 1) (n + 1)) := by rw [Nat.mul_left_comm]
    _ = 2 * ((2 * n + 1) * choose (2 * n) n) := by rw [← hab2]
    _ = (4 * n + 2) * choose (2 * n) n := by
      rw [← Nat.mul_assoc]; congr 1; omega

theorem catalanClosed_pos (n : Nat) : 0 < catalanClosed n := by
  have hc := catalanClosed_mul_succ n
  have hmul := choose_mul_fact_eq (2 * n) n (by omega)
  have hfpos := fact_pos (2 * n)
  match hcz : catalanClosed n with
  | 0 =>
    rw [hcz, Nat.mul_zero] at hc
    rw [← hc, Nat.zero_mul] at hmul
    omega
  | k + 1 => exact Nat.succ_pos k

theorem catalanClosed_lt_four_mul (n : Nat) :
    catalanClosed (n + 1) < 4 * catalanClosed n := by
  have hrec := catalanClosed_ratio_recurrence n
  have hpos := catalanClosed_pos n
  have hmul_lt : (n + 2) * catalanClosed (n + 1) < (n + 2) * (4 * catalanClosed n) := by
    rw [hrec]
    have hcoef : 4 * n + 2 < (n + 2) * 4 := by omega
    calc (4 * n + 2) * catalanClosed n
        < ((n + 2) * 4) * catalanClosed n := Nat.mul_lt_mul_of_pos_right hcoef hpos
      _ = (n + 2) * (4 * catalanClosed n) := by rw [Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

def ballot (n r : Nat) : Nat :=
  if n = 0 then (if r = 0 then 1 else 0)
  else if r = 0 ∨ n < r then 0
  else choose (2 * n - r - 1) (n - 1) - choose (2 * n - r - 1) n

theorem ballot_mul_n (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    n * ballot n r = r * choose (2 * n - r - 1) (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hr0 : ¬(r = 0 ∨ n < r) := by omega
  simp only [ballot, hn0, hr0, ↓reduceIte]
  by_cases hlt : 2 * n - r - 1 < n
  · have hzero : choose (2 * n - r - 1) n = 0 := choose_eq_zero_of_lt hlt
    have hr_eq : r = n := by omega
    rw [hzero, Nat.sub_zero, hr_eq]
  · have hle : n ≤ 2 * n - r - 1 := by omega
    have habs := choose_absorption (2 * n - r - 1) n (by omega) hle
    have hsub : 2 * n - r - 1 - n + 1 = n - r := by omega
    rw [hsub] at habs
    rw [Nat.mul_sub_left_distrib, habs, ← Nat.mul_sub_right_distrib]
    have hnr : n - (n - r) = r := by omega
    rw [hnr]

def forestCatalan (n k : Nat) : Nat :=
  if k = 0 then 0
  else if n = 0 then 1
  else choose (2 * n + k - 1) n - choose (2 * n + k - 1) (n - 1)

theorem forestCatalan_mul_add (n k : Nat) (hk : 1 ≤ k) :
    (n + k) * forestCatalan n k = k * choose (2 * n + k - 1) n := by
  have hk0 : k ≠ 0 := by omega
  cases n with
  | zero =>
    simp only [forestCatalan, hk0, ↓reduceIte, Nat.zero_add, choose_zero_right, Nat.mul_one]
  | succ m =>
    have hn0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [forestCatalan, hk0, hn0, ↓reduceIte]
    have habs := choose_absorption (2 * (m + 1) + k - 1) (m + 1) (by omega) (by omega)
    have hsub : 2 * (m + 1) + k - 1 - (m + 1) + 1 = m + 1 + k := by omega
    have hm1 : m + 1 - 1 = m := by omega
    rw [hsub, hm1] at habs
    rw [hm1, Nat.mul_sub_left_distrib, ← habs, ← Nat.mul_sub_right_distrib]
    have hdiff : m + 1 + k - (m + 1) = k := by omega
    rw [hdiff]

theorem forestCatalan_one (n : Nat) : forestCatalan n 1 = catalanClosed n := by
  have h1 := forestCatalan_mul_add n 1 (by omega)
  have h2 := catalanClosed_mul_succ n
  have harg : 2 * n + 1 - 1 = 2 * n := by omega
  rw [harg, Nat.one_mul] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [h1, h2]

def narayana (n k : Nat) : Nat :=
  if n = 0 then (if k = 0 then 1 else 0)
  else if k = 0 ∨ n < k then 0
  else choose n k * choose (n - 1) (k - 1) - choose n (k - 1) * choose (n - 1) k

theorem choose_mul_pred_right (n k : Nat) (hn : 1 ≤ n) (hkn : k ≤ n) :
    n * choose (n - 1) k = (n - k) * choose n k := by
  by_cases heq : k = n
  · subst heq
    have hlt : k - 1 < k := by omega
    rw [choose_eq_zero_of_lt hlt, Nat.sub_self, Nat.mul_zero, Nat.zero_mul]
  · have hlt : k ≤ n - 1 := by omega
    have h1 := choose_mul_fact_eq n k hkn
    have h2 := choose_mul_fact_eq (n - 1) k hlt
    have hfn : fact n = n * fact (n - 1) := by
      cases n with
      | zero => omega
      | succ _ => rfl
    have hfs : fact (n - k) = (n - k) * fact (n - 1 - k) := by
      have hsub : n - k = (n - 1 - k) + 1 := by omega
      rw [hsub]; rfl
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - 1 - k)))
    calc n * choose (n - 1) k * (fact k * fact (n - 1 - k))
        = n * (choose (n - 1) k * (fact k * fact (n - 1 - k))) := by rw [Nat.mul_assoc]
      _ = n * fact (n - 1) := by rw [h2]
      _ = fact n := by rw [← hfn]
      _ = choose n k * (fact k * fact (n - k)) := h1.symm
      _ = choose n k * (fact k * ((n - k) * fact (n - 1 - k))) := by rw [hfs]
      _ = choose n k * ((n - k) * (fact k * fact (n - 1 - k))) := by
          rw [Nat.mul_left_comm (fact k) (n - k)]
      _ = (n - k) * choose n k * (fact k * fact (n - 1 - k)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (choose n k) (n - k)]

theorem narayana_mul_n (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n * narayana n k = choose n k * choose n (k - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : ¬(k = 0 ∨ n < k) := by omega
  simp only [narayana, hn0, hk0, ↓reduceIte]
  have hp1 := choose_mul_pred_right n (k - 1) (by omega) (by omega)
  have hp2 := choose_mul_pred_right n k (by omega) hkn
  have h1 : n * (choose n k * choose (n - 1) (k - 1)) =
      (n - k + 1) * (choose n k * choose n (k - 1)) := by
    have hs : n - (k - 1) = n - k + 1 := by omega
    rw [hs] at hp1
    calc n * (choose n k * choose (n - 1) (k - 1))
        = choose n k * (n * choose (n - 1) (k - 1)) := by rw [Nat.mul_left_comm]
      _ = choose n k * ((n - k + 1) * choose n (k - 1)) := by rw [hp1]
      _ = (n - k + 1) * (choose n k * choose n (k - 1)) := by rw [Nat.mul_left_comm]
  have h2 : n * (choose n (k - 1) * choose (n - 1) k) =
      (n - k) * (choose n k * choose n (k - 1)) := by
    calc n * (choose n (k - 1) * choose (n - 1) k)
        = choose n (k - 1) * (n * choose (n - 1) k) := by rw [Nat.mul_left_comm]
      _ = choose n (k - 1) * ((n - k) * choose n k) := by rw [hp2]
      _ = (n - k) * (choose n k * choose n (k - 1)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (choose n (k - 1)) (choose n k)]
  rw [Nat.mul_sub_left_distrib, h1, h2, ← Nat.mul_sub_right_distrib]
  have hd : n - k + 1 - (n - k) = 1 := by omega
  rw [hd, Nat.one_mul]

def fussCatalan (m k : Nat) : Nat :=
  if m ≤ 1 then 1
  else if k = 0 then 1
  else choose (m * k) k - (m - 1) * choose (m * k) (k - 1)

theorem fussCatalan_mul_denom (m k : Nat) (hm : 2 ≤ m) :
    ((m - 1) * k + 1) * fussCatalan m k = choose (m * k) k := by
  have hm1 : ¬(m ≤ 1) := by omega
  cases k with
  | zero =>
    simp only [fussCatalan, hm1, ↓reduceIte, Nat.mul_zero, Nat.zero_add, choose_zero_right, Nat.mul_one]
  | succ j =>
    have hk0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [fussCatalan, hm1, hk0, ↓reduceIte]
    have hle : j + 1 ≤ m * (j + 1) := by
      have : 1 * (j + 1) ≤ m * (j + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have habs := choose_absorption (m * (j + 1)) (j + 1) (by omega) hle
    have hsub : m * (j + 1) - (j + 1) + 1 = (m - 1) * (j + 1) + 1 := by
      have hdecomp : m = (m - 1) + 1 := by omega
      have hmul_eq : m * (j + 1) = (m - 1) * (j + 1) + (j + 1) := by
        conv => lhs; rw [hdecomp]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have hj : j + 1 - 1 = j := by omega
    rw [hsub, hj] at habs
    rw [hj, Nat.mul_sub_left_distrib]
    have hprod : ((m - 1) * (j + 1) + 1) * ((m - 1) * choose (m * (j + 1)) j) =
        ((m - 1) * (j + 1)) * choose (m * (j + 1)) (j + 1) := by
      calc ((m - 1) * (j + 1) + 1) * ((m - 1) * choose (m * (j + 1)) j)
          = (m - 1) * (((m - 1) * (j + 1) + 1) * choose (m * (j + 1)) j) := by rw [Nat.mul_left_comm]
        _ = (m - 1) * ((j + 1) * choose (m * (j + 1)) (j + 1)) := by rw [← habs]
        _ = ((m - 1) * (j + 1)) * choose (m * (j + 1)) (j + 1) := by rw [Nat.mul_assoc]
    rw [hprod, ← Nat.mul_sub_right_distrib]
    have hd : (m - 1) * (j + 1) + 1 - (m - 1) * (j + 1) = 1 := by omega
    rw [hd, Nat.one_mul]

/-- Exact Child-Vector Rigidity Algebraic Cancellation Law. -/
theorem childVector_rigidity_cancellation
    (n c0 mult prodRest N : Nat)
    (hn : 1 ≤ n)
    (hmult : mult * (fact c0 * prodRest) = fact n)
    (hN : n * N = c0 * mult) :
    N * (fact c0 * prodRest) = fact (n - 1) * c0 := by
  have hfn : fact n = n * fact (n - 1) := by
    cases n with
    | zero => omega
    | succ _ => rfl
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
  calc n * (N * (fact c0 * prodRest))
      = (n * N) * (fact c0 * prodRest) := by rw [Nat.mul_assoc]
    _ = (c0 * mult) * (fact c0 * prodRest) := by rw [hN]
    _ = c0 * (mult * (fact c0 * prodRest)) := by rw [Nat.mul_assoc]
    _ = c0 * fact n := by rw [hmult]
    _ = c0 * (n * fact (n - 1)) := by rw [hfn]
    _ = n * (fact (n - 1) * c0) := by rw [Nat.mul_left_comm, Nat.mul_comm c0]

/-! ### Structurally Recursive Segner Catalan, Motzkin, and Large Schröder Recurrences -/

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_congr {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem sumRange_le_sumRange {f g : Nat → Nat} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self m))

def catalanAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 => sumRange (fun i => catalanAux fuel i * catalanAux fuel (m - i)) (m + 1)

def catalan (n : Nat) : Nat := catalanAux n n

theorem catalanAux_eq_of_le (fuel₁ fuel₂ n : Nat) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    catalanAux fuel₁ n = catalanAux fuel₂ n := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ with
  | ind n ih =>
    cases n with
    | zero => cases fuel₁ <;> cases fuel₂ <;> rfl
    | succ m =>
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          simp only [catalanAux]
          apply sumRange_congr
          intro i hi
          rw [ih i (by omega) f₁ f₂ (by omega) (by omega),
              ih (m - i) (by omega) f₁ f₂ (by omega) (by omega)]

theorem catalan_succ (m : Nat) :
    catalan (m + 1) = sumRange (fun i => catalan i * catalan (m - i)) (m + 1) := by
  simp only [catalan, catalanAux]
  apply sumRange_congr
  intro i hi
  rw [catalanAux_eq_of_le m i i (by omega) (Nat.le_refl i),
      catalanAux_eq_of_le m (m - i) (m - i) (by omega) (Nat.le_refl _)]

def motzkinAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | _ + 1, 1 => 1
  | fuel + 1, m + 2 =>
    motzkinAux fuel (m + 1) + sumRange (fun i => motzkinAux fuel i * motzkinAux fuel (m - i)) (m + 1)

def motzkin (n : Nat) : Nat := motzkinAux n n

theorem motzkinAux_eq_of_le (fuel₁ fuel₂ n : Nat) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    motzkinAux fuel₁ n = motzkinAux fuel₂ n := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ with
  | ind n ih =>
    match n with
    | 0 => cases fuel₁ <;> cases fuel₂ <;> rfl
    | 1 =>
      cases fuel₁ with
      | zero => omega
      | succ _ => cases fuel₂ with | zero => omega | succ _ => rfl
    | m + 2 =>
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          simp only [motzkinAux]
          rw [ih (m + 1) (by omega) f₁ f₂ (by omega) (by omega)]
          congr 1
          apply sumRange_congr
          intro i hi
          rw [ih i (by omega) f₁ f₂ (by omega) (by omega),
              ih (m - i) (by omega) f₁ f₂ (by omega) (by omega)]

theorem motzkin_succ2 (m : Nat) :
    motzkin (m + 2) = motzkin (m + 1) + sumRange (fun i => motzkin i * motzkin (m - i)) (m + 1) := by
  simp only [motzkin, motzkinAux]
  rw [motzkinAux_eq_of_le (m + 1) (m + 1) (m + 1) (Nat.le_refl _) (Nat.le_refl _)]
  congr 1
  apply sumRange_congr
  intro i hi
  rw [motzkinAux_eq_of_le (m + 1) i i (by omega) (Nat.le_refl _),
      motzkinAux_eq_of_le (m + 1) (m - i) (m - i) (by omega) (Nat.le_refl _)]

def largeSchroderAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 =>
    largeSchroderAux fuel m + sumRange (fun i => largeSchroderAux fuel i * largeSchroderAux fuel (m - i)) (m + 1)

def largeSchroder (n : Nat) : Nat := largeSchroderAux n n

theorem largeSchroderAux_eq_of_le (fuel₁ fuel₂ n : Nat) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    largeSchroderAux fuel₁ n = largeSchroderAux fuel₂ n := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ with
  | ind n ih =>
    cases n with
    | zero => cases fuel₁ <;> cases fuel₂ <;> rfl
    | succ m =>
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          simp only [largeSchroderAux]
          rw [ih m (by omega) f₁ f₂ (by omega) (by omega)]
          congr 1
          apply sumRange_congr
          intro i hi
          rw [ih i (by omega) f₁ f₂ (by omega) (by omega),
              ih (m - i) (by omega) f₁ f₂ (by omega) (by omega)]

theorem largeSchroder_succ (m : Nat) :
    largeSchroder (m + 1) = largeSchroder m + sumRange (fun i => largeSchroder i * largeSchroder (m - i)) (m + 1) := by
  simp only [largeSchroder, largeSchroderAux]
  congr 1
  apply sumRange_congr
  intro i hi
  rw [largeSchroderAux_eq_of_le m i i (by omega) (Nat.le_refl _),
      largeSchroderAux_eq_of_le m (m - i) (m - i) (by omega) (Nat.le_refl _)]

theorem catalan_pos (n : Nat) : 0 < catalan n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [catalan_succ]
    simp only [sumRange, Nat.sub_self]
    have h0 : catalan 0 = 1 := rfl
    rw [h0, Nat.mul_one]
    omega

theorem motzkin_le_catalan (n : Nat) : motzkin n ≤ catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Nat.le_refl 1
    | 1 => exact Nat.le_refl 1
    | m + 2 =>
      rw [motzkin_succ2, catalan_succ]
      have h1 : motzkin (m + 1) ≤ catalan (m + 1) := ih (m + 1) (by omega)
      have h2 : sumRange (fun i => motzkin i * motzkin (m - i)) (m + 1) ≤
          sumRange (fun i => catalan i * catalan (m - i)) (m + 1) := by
        apply sumRange_le_sumRange
        intro i hi
        exact Nat.mul_le_mul (ih i (by omega)) (ih (m - i) (by omega))
      have hmono : ∀ k, catalan k ≤ catalan (k + 1) := by
        intro k
        rw [catalan_succ]
        simp only [sumRange, Nat.sub_self]
        have h0 : catalan 0 = 1 := rfl
        rw [h0, Nat.mul_one]
        omega
      have h3 : sumRange (fun i => catalan i * catalan (m - i)) (m + 1) ≤
          sumRange (fun i => catalan i * catalan (m + 1 - i)) (m + 1) := by
        apply sumRange_le_sumRange
        intro i hi
        have heq : m + 1 - i = (m - i) + 1 := by omega
        rw [heq]
        exact Nat.mul_le_mul_left _ (hmono (m - i))
      have hsplit : sumRange (fun i => catalan i * catalan (m + 1 - i)) (m + 2) =
          sumRange (fun i => catalan i * catalan (m + 1 - i)) (m + 1) + catalan (m + 1) * catalan 0 := by
        simp only [sumRange, Nat.sub_self]
      have h0 : catalan 0 = 1 := rfl
      rw [hsplit, h0, Nat.mul_one]
      omega

theorem catalan_le_largeSchroder (n : Nat) : catalan n ≤ largeSchroder n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Nat.le_refl 1
    | m + 1 =>
      rw [catalan_succ, largeSchroder_succ]
      have hsum : sumRange (fun i => catalan i * catalan (m - i)) (m + 1) ≤
          sumRange (fun i => largeSchroder i * largeSchroder (m - i)) (m + 1) := by
        apply sumRange_le_sumRange
        intro i hi
        exact Nat.mul_le_mul (ih i (by omega)) (ih (m - i) (by omega))
      omega

theorem catalan_lt_largeSchroder (n : Nat) (hn : 1 ≤ n) : catalan n < largeSchroder n := by
  match n with
  | 0 => omega
  | m + 1 =>
    rw [catalan_succ, largeSchroder_succ]
    have hsum : sumRange (fun i => catalan i * catalan (m - i)) (m + 1) ≤
        sumRange (fun i => largeSchroder i * largeSchroder (m - i)) (m + 1) := by
      apply sumRange_le_sumRange
      intro i hi
      exact Nat.mul_le_mul (catalan_le_largeSchroder i) (catalan_le_largeSchroder (m - i))
    have hpos : 0 < largeSchroder m := Nat.lt_of_lt_of_le (catalan_pos m) (catalan_le_largeSchroder m)
    omega

/-! ## Section 2: Concrete Rooted Spanning Trees, Level Bounds, and Level-Clash Lemma -/

structure RootedTree (n : Nat) where
  parent : Fin (n + 1) → Fin (n + 1)
  level : Fin (n + 1) → Nat
  parent_root : parent ⟨0, Nat.succ_pos n⟩ = ⟨0, Nat.succ_pos n⟩
  level_root : level ⟨0, Nat.succ_pos n⟩ = 0
  level_step : ∀ v : Fin (n + 1), v.val ≠ 0 → level v = level (parent v) + 1

def RootedTree.iterParent {n : Nat} (T : RootedTree n) : Nat → Fin (n + 1) → Fin (n + 1)
  | 0, v => v
  | k + 1, v => T.iterParent k (T.parent v)

theorem RootedTree.iterParent_succ_right {n : Nat} (T : RootedTree n) (j : Nat) (x : Fin (n + 1)) :
    T.iterParent (j + 1) x = T.parent (T.iterParent j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j' ih =>
    simp only [RootedTree.iterParent]
    exact ih (T.parent x)

theorem RootedTree.level_iterParent {n : Nat} (T : RootedTree n) (k : Nat) (v : Fin (n + 1))
    (hk : k ≤ T.level v) : T.level (T.iterParent k v) + k = T.level v := by
  induction k generalizing v with
  | zero => simp [RootedTree.iterParent]
  | succ j ih =>
    have hv0 : v.val ≠ 0 := by
      intro h0
      have hv : v = ⟨0, Nat.succ_pos n⟩ := Fin.ext h0
      rw [hv, T.level_root] at hk
      omega
    have hstep := T.level_step v hv0
    have hj : j ≤ T.level (T.parent v) := by omega
    have hrec := ih (T.parent v) hj
    simp only [RootedTree.iterParent]
    omega

/-- Zero-Mathlib Pigeonhole Principle: any injection Fin m -> Fin k forces m <= k. -/
theorem fin_injective_le {m k : Nat} (f : Fin m → Fin k) (hinj : ∀ a b, f a = f b → a = b) :
    m ≤ k := by
  induction m generalizing k with
  | zero => exact Nat.zero_le k
  | succ m' ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.succ_pos m'⟩).isLt)
    | succ k' =>
      let lastImg := f ⟨m', Nat.lt_succ_self m'⟩
      have hne_last : ∀ i : Fin m', (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ lastImg.val := by
        intro i hval
        have heq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m', Nat.lt_succ_self m'⟩ (Fin.ext hval)
        have : i.val = m' := congrArg Fin.val heq
        omega
      let g : Fin m' → Fin k' := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < lastImg.val then ⟨y.val, by have := lastImg.isLt; omega⟩
        else ⟨y.val - 1, by have := y.isLt; have := hne_last i; omega⟩
      have hginj : ∀ a b, g a = g b → a = b := by
        intro a b hab
        have hga : (g a).val = (g b).val := congrArg Fin.val hab
        have ha_ne := hne_last a
        have hb_ne := hne_last b
        have hval_eq : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
            (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val := by
          dsimp only [g] at hga
          split at hga
          · rename_i ha_lt
            split at hga
            · exact hga
            · rename_i hb_ge
              dsimp only at hga
              omega
          · rename_i ha_ge
            split at hga
            · rename_i hb_lt
              dsimp only at hga
              omega
            · rename_i hb_ge
              dsimp only at hga
              omega
        have hfeq : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ = f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
          Fin.ext hval_eq
        have hpair : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m' + 1)) =
            ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ :=
          hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hfeq
        have hval_ab : a.val = b.val := congrArg (Fin.val : Fin (m' + 1) → Nat) hpair
        exact Fin.ext hval_ab
      exact Nat.succ_le_succ (ih g hginj)

/-- Theorem (Well-Foundedness Depth Bound, closing v1 Potential Error #1). -/
theorem RootedTree.level_le_n {n : Nat} (T : RootedTree n) (v : Fin (n + 1)) :
    T.level v ≤ n := by
  let f : Fin (T.level v + 1) → Fin (n + 1) := fun k => T.iterParent k.val v
  have hinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have ha := T.level_iterParent a.val v (by omega)
    have hb := T.level_iterParent b.val v (by omega)
    have hlv : T.level (f a) = T.level (f b) := congrArg T.level hab
    dsimp only [f] at hlv
    exact Fin.ext (by omega)
  have hle := fin_injective_le f hinj
  omega

/-- Theorem (Uniqueness of BFS level function given the parent map). -/
theorem RootedTree.level_unique {n : Nat} (T₁ T₂ : RootedTree n)
    (hp : T₁.parent = T₂.parent) : T₁.level = T₂.level := by
  funext v
  have haux : ∀ d (w : Fin (n + 1)), T₁.level w = d → T₁.level w = T₂.level w := by
    intro d
    induction d with
    | zero =>
      intro w hw
      by_cases h0 : w.val = 0
      · have hw0 : w = ⟨0, Nat.succ_pos n⟩ := Fin.ext h0
        rw [hw0, T₁.level_root, T₂.level_root]
      · have := T₁.level_step w h0
        omega
    | succ d' ih =>
      intro w hw
      have h0 : w.val ≠ 0 := by
        intro hz
        have hw0 : w = ⟨0, Nat.succ_pos n⟩ := Fin.ext hz
        rw [hw0, T₁.level_root] at hw
        omega
      have hs1 := T₁.level_step w h0
      have hs2 := T₂.level_step w h0
      have hpeq : T₁.parent w = T₂.parent w := congrFun hp w
      have ihw := ih (T₁.parent w) (by omega)
      rw [hs1, hs2, ← hpeq, ← ihw]
  exact haux (T₁.level v) v rfl

/-- Theorem (Depth-Free BFS Level-Clash Lemma, v1 Prop. 3.4(b)). -/
theorem level_clash {a b : Nat} (h1 : a + 1 = b) (h2 : b + 1 = a) : False := by
  omega

def RootedTree.isChild {n : Nat} (T : RootedTree n) (v w : Fin (n + 1)) : Prop :=
  w.val ≠ 0 ∧ T.parent w = v

theorem RootedTree.level_child {n : Nat} (T : RootedTree n) {v w : Fin (n + 1)}
    (hc : T.isChild v w) : T.level w = T.level v + 1 := by
  rw [T.level_step w hc.1, hc.2]

theorem nodup_singleton {α : Type} (x : α) : [x].Nodup := by
  simp

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hl.1 (hinj y x hfy ▸ hy)

def allFins : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => (allFins m).map (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ++ [⟨m, Nat.lt_succ_self m⟩]

theorem mem_allFins {m : Nat} (x : Fin m) : x ∈ allFins m := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ x.isLt)
  | succ k ih =>
    simp only [allFins, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : x.val = k
    · right; exact Fin.ext h
    · left
      refine ⟨⟨x.val, by omega⟩, ih ⟨x.val, by omega⟩, Fin.ext rfl⟩

theorem nodup_allFins (m : Nat) : (allFins m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ k ih =>
    simp only [allFins]
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (f := fun x : Fin k => (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (k + 1)))
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (k + 1) → Nat) h)) ih, nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [List.mem_singleton] at hb
    rcases ha with ⟨x, _, rfl⟩
    subst hb
    intro heq
    have hval : x.val = k := congrArg Fin.val heq
    omega

def RootedTree.childrenList {n : Nat} (T : RootedTree n) (v : Fin (n + 1)) : List (Fin (n + 1)) :=
  (allFins (n + 1)).filter (fun w => decide (w.val ≠ 0 ∧ T.parent w = v))

def RootedTree.childCount {n : Nat} (T : RootedTree n) (v : Fin (n + 1)) : Nat :=
  (T.childrenList v).length

theorem RootedTree.mem_childrenList {n : Nat} (T : RootedTree n) (v w : Fin (n + 1)) :
    w ∈ T.childrenList v ↔ T.isChild v w := by
  simp only [RootedTree.childrenList, List.mem_filter, RootedTree.isChild, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allFins w, h⟩⟩

structure OrderedRootedTree (n : Nat) where
  tree : RootedTree n
  childOrder : Fin (n + 1) → List (Fin (n + 1))
  nodup_order : ∀ v, (childOrder v).Nodup
  mem_order : ∀ v w, w ∈ childOrder v ↔ tree.isChild v w

theorem length_eq_of_nodup_equiv {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have hle : ∀ (a b : List α), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd hsub
      rw [List.nodup_cons] at hnd
      have hx : x ∈ b := hsub x List.mem_cons_self
      have hsub' : ∀ y, y ∈ xs → y ∈ b.erase x := by
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).2 (hsub y (List.mem_cons_of_mem x hy))
      have hrec := ih (b.erase x) hnd.2 hsub'
      have herase : (b.erase x).length + 1 = b.length := by
        rw [List.length_erase_of_mem hx]
        have hpos : 0 < b.length := List.length_pos_of_mem hx
        omega
      simp only [List.length_cons]
      omega
  exact Nat.le_antisymm (hle l₁ l₂ h1 (fun x hx => (heq x).1 hx))
    (hle l₂ l₁ h2 (fun x hx => (heq x).2 hx))

theorem OrderedRootedTree.childOrder_length {n : Nat} (OT : OrderedRootedTree n) (v : Fin (n + 1)) :
    (OT.childOrder v).length = OT.tree.childCount v := by
  have hnd2 : (OT.tree.childrenList v).Nodup := (nodup_allFins (n + 1)).filter _
  apply length_eq_of_nodup_equiv (OT.nodup_order v) hnd2
  intro w
  rw [OT.mem_order v w, OT.tree.mem_childrenList v w]

/-! ## Section 3: Labeled Plane Trees (Single-Constructor Rose Trees) and Exact Bijection -/

inductive LPlaneTree (α : Type) where
  | node (label : α) (children : List (LPlaneTree α))

inductive PlaneTree where
  | node (children : List PlaneTree)

def LPlaneTree.root {α : Type} : LPlaneTree α → α
  | .node a _ => a

def LPlaneTree.labels {α : Type} : LPlaneTree α → List α
  | .node a cs => a :: cs.flatMap LPlaneTree.labels

def LPlaneTree.shape {α : Type} : LPlaneTree α → PlaneTree
  | .node _ cs => .node (cs.map LPlaneTree.shape)

theorem LPlaneTree.root_mem_labels {α : Type} (t : LPlaneTree α) : t.root ∈ t.labels := by
  cases t
  simp [LPlaneTree.root, LPlaneTree.labels]

/-- Exact Rigidity Theorem for Labeled Plane Trees. -/
theorem lplaneTree_rigidity_aux {α : Type} :
    ∀ (u v : LPlaneTree α) (r₁ r₂ : List α),
      u.shape = v.shape → u.labels ++ r₁ = v.labels ++ r₂ → u = v ∧ r₁ = r₂ := by
  intro u
  match u with
  | .node a cs =>
    intro v r₁ r₂ hsh hlab
    cases v with
    | node b ds =>
      simp only [LPlaneTree.shape, PlaneTree.node.injEq] at hsh
      simp only [LPlaneTree.labels, List.cons_append, List.cons.injEq] at hlab
      rcases hlab with ⟨hab, hflat⟩
      subst hab
      have hlist : ∀ (l₁ l₂ : List (LPlaneTree α)) (s₁ s₂ : List α),
          (∀ t ∈ l₁, ∀ w x y, t.shape = w.shape → t.labels ++ x = w.labels ++ y → t = w ∧ x = y) →
          l₁.map LPlaneTree.shape = l₂.map LPlaneTree.shape →
          l₁.flatMap LPlaneTree.labels ++ s₁ = l₂.flatMap LPlaneTree.labels ++ s₂ →
          l₁ = l₂ ∧ s₁ = s₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ s₁ s₂ _ hm hf
          cases l₂ with
          | nil => exact ⟨rfl, hf⟩
          | cons _ _ => simp at hm
        | cons t ts ih =>
          intro l₂ s₁ s₂ hrec hm hf
          cases l₂ with
          | nil => simp at hm
          | cons w ws =>
            simp only [List.map_cons, List.cons.injEq] at hm
            simp only [List.flatMap_cons, List.append_assoc] at hf
            have htw := hrec t List.mem_cons_self w (ts.flatMap LPlaneTree.labels ++ s₁)
              (ws.flatMap LPlaneTree.labels ++ s₂) hm.1 hf
            have hrest := ih ws s₁ s₂ (fun t' ht' => hrec t' (List.mem_cons_of_mem t ht')) hm.2 htw.2
            exact ⟨by rw [htw.1, hrest.1], hrest.2⟩
      have hres := hlist cs ds r₁ r₂
        (fun t _ w x y h1 h2 => lplaneTree_rigidity_aux t w x y h1 h2) hsh hflat
      exact ⟨by rw [hres.1], hres.2⟩
termination_by u => sizeOf u

theorem lplaneTree_rigidity {α : Type} {u v : LPlaneTree α}
    (hsh : u.shape = v.shape) (hlab : u.labels = v.labels) : u = v :=
  (lplaneTree_rigidity_aux u v [] [] hsh (by simp [hlab])).1

def LPlaneTree.childrenOf {α : Type} [DecidableEq α] : LPlaneTree α → α → List α
  | .node a cs, x =>
    if a = x then cs.map LPlaneTree.root
    else cs.flatMap (fun t => t.childrenOf x)

def LPlaneTree.outDegree {α : Type} [DecidableEq α] (u : LPlaneTree α) (x : α) : Nat :=
  (u.childrenOf x).length

structure LPlaneTree.Valid (n : Nat) (u : LPlaneTree (Fin (n + 1))) : Prop where
  root_zero : u.root = ⟨0, Nat.succ_pos n⟩
  nodup_labels : u.labels.Nodup
  covers_all : ∀ v : Fin (n + 1), v ∈ u.labels

def LPlaneTree.parentOfList {α : Type} [DecidableEq α] (x : α) : List (LPlaneTree α) → Option α
  | [] => none
  | t :: ts =>
    match t with
    | .node a cs =>
      if x ∈ cs.map LPlaneTree.root then some a
      else
        match LPlaneTree.parentOfList x cs with
        | some p => some p
        | none => LPlaneTree.parentOfList x ts

def LPlaneTree.parentOf {α : Type} [DecidableEq α] (u : LPlaneTree α) (x : α) : Option α :=
  LPlaneTree.parentOfList x [u]

def LPlaneTree.depthOfList {α : Type} [DecidableEq α] (x : α) : List (LPlaneTree α) → Option Nat
  | [] => none
  | t :: ts =>
    match t with
    | .node a cs =>
      if a = x then some 0
      else
        match LPlaneTree.depthOfList x cs with
        | some d => some (d + 1)
        | none => LPlaneTree.depthOfList x ts

def LPlaneTree.depthOf {α : Type} [DecidableEq α] (u : LPlaneTree α) (x : α) : Option Nat :=
  LPlaneTree.depthOfList x [u]

theorem parentOf_node {α : Type} [DecidableEq α] (a x : α) (cs : List (LPlaneTree α)) :
    (LPlaneTree.node a cs).parentOf x =
      if x ∈ cs.map LPlaneTree.root then some a else LPlaneTree.parentOfList x cs := by
  conv => lhs; unfold LPlaneTree.parentOf; unfold LPlaneTree.parentOfList
  by_cases h : x ∈ cs.map LPlaneTree.root
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases LPlaneTree.parentOfList x cs with
    | some p => rfl
    | none => unfold LPlaneTree.parentOfList; rfl

theorem depthOf_node {α : Type} [DecidableEq α] (a x : α) (cs : List (LPlaneTree α)) :
    (LPlaneTree.node a cs).depthOf x =
      if a = x then some 0 else (LPlaneTree.depthOfList x cs).map (· + 1) := by
  conv => lhs; unfold LPlaneTree.depthOf; unfold LPlaneTree.depthOfList
  by_cases h : a = x
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases LPlaneTree.depthOfList x cs with
    | some d => rfl
    | none => unfold LPlaneTree.depthOfList; rfl

def encodeAux {n : Nat} (OT : OrderedRootedTree n) :
    Nat → Fin (n + 1) → LPlaneTree (Fin (n + 1))
  | 0, v => .node v []
  | fuel + 1, v => .node v ((OT.childOrder v).map (encodeAux OT fuel))

def encode {n : Nat} (OT : OrderedRootedTree n) : LPlaneTree (Fin (n + 1)) :=
  encodeAux OT (n + 1) ⟨0, Nat.succ_pos n⟩

theorem encodeAux_root {n : Nat} (OT : OrderedRootedTree n) (fuel : Nat) (v : Fin (n + 1)) :
    (encodeAux OT fuel v).root = v := by
  cases fuel <;> rfl

/-- Characterization of labels in encodeAux when fuel >= n - level(v) (v1 Prop. 3.2, fully proved!). -/
theorem mem_encodeAux_labels {n : Nat} (OT : OrderedRootedTree n) (fuel : Nat)
    (v w : Fin (n + 1)) (hfuel : n - OT.tree.level v ≤ fuel) :
    w ∈ (encodeAux OT fuel v).labels ↔
      ∃ k, k ≤ n - OT.tree.level v ∧
        OT.tree.iterParent k w = v ∧ OT.tree.level w = OT.tree.level v + k := by
  induction fuel generalizing v with
  | zero =>
    have hlv : OT.tree.level v = n := by
      have hle := OT.tree.level_le_n v
      omega
    simp only [encodeAux, LPlaneTree.labels, List.flatMap_nil, List.mem_singleton]
    constructor
    · intro hw; subst hw
      exact ⟨0, by omega, rfl, by omega⟩
    · rintro ⟨k, hk, hiter, _⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact hiter
  | succ f ih =>
    simp only [encodeAux, LPlaneTree.labels, List.mem_cons, List.mem_flatMap, List.mem_map]
    constructor
    · intro h
      rcases h with rfl | ⟨t, ⟨c, hc, rfl⟩, hwt⟩
      · exact ⟨0, Nat.zero_le _, rfl, by omega⟩
      · have his : OT.tree.isChild v c := (OT.mem_order v c).1 hc
        have hlc : OT.tree.level c = OT.tree.level v + 1 := OT.tree.level_child his
        have hle_c : OT.tree.level c ≤ n := OT.tree.level_le_n c
        have hfc : n - OT.tree.level c ≤ f := by omega
        rcases (ih c hfc).1 hwt with ⟨k, hk, hiter, hlw⟩
        refine ⟨k + 1, by omega, ?_, by omega⟩
        rw [OT.tree.iterParent_succ_right k w, hiter, his.2]
    · rintro ⟨k, hk, hiter, hlw⟩
      cases k with
      | zero =>
        left; exact hiter
      | succ k' =>
        right
        let c := OT.tree.iterParent k' w
        have hpc : OT.tree.parent c = v := by
          have := OT.tree.iterParent_succ_right k' w
          rw [this] at hiter
          exact hiter
        have hlc_eq : OT.tree.level c + k' = OT.tree.level w :=
          OT.tree.level_iterParent k' w (by omega)
        have hlc_val : OT.tree.level c = OT.tree.level v + 1 := by omega
        have hc0 : c.val ≠ 0 := by
          intro h0
          have hc_root : c = ⟨0, Nat.succ_pos n⟩ := Fin.ext h0
          rw [hc_root, OT.tree.level_root] at hlc_val
          omega
        have his : OT.tree.isChild v c := ⟨hc0, hpc⟩
        have hc_mem : c ∈ OT.childOrder v := (OT.mem_order v c).2 his
        have hlc : OT.tree.level c = OT.tree.level v + 1 := OT.tree.level_child his
        have hle_c : OT.tree.level c ≤ n := OT.tree.level_le_n c
        have hfc : n - OT.tree.level c ≤ f := by omega
        refine ⟨encodeAux OT f c, ⟨c, hc_mem, rfl⟩, ?_⟩
        exact (ih c hfc).2 ⟨k', by omega, rfl, by omega⟩

theorem nodup_encodeAux_labels {n : Nat} (OT : OrderedRootedTree n) (fuel : Nat)
    (v : Fin (n + 1)) (hfuel : n - OT.tree.level v ≤ fuel) :
    (encodeAux OT fuel v).labels.Nodup := by
  induction fuel generalizing v with
  | zero =>
    simp only [encodeAux, LPlaneTree.labels, List.flatMap_nil]
    exact nodup_singleton v
  | succ f ih =>
    simp only [encodeAux, LPlaneTree.labels]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, not_exists, not_and]
      rintro t ⟨c, hc, rfl⟩ hv
      have his : OT.tree.isChild v c := (OT.mem_order v c).1 hc
      have hlc : OT.tree.level c = OT.tree.level v + 1 := OT.tree.level_child his
      rcases (mem_encodeAux_labels OT f c v (by omega)).1 hv with ⟨k, _, _, hlv⟩
      omega
    · rw [List.flatMap_map]
      have hnd_ord := OT.nodup_order v
      have hflat : ∀ (cs : List (Fin (n + 1))), cs.Nodup →
          (∀ c ∈ cs, c ∈ OT.childOrder v) →
          (cs.flatMap (fun c => (encodeAux OT f c).labels)).Nodup := by
        intro cs hnd hsub
        induction cs with
        | nil => exact List.nodup_nil
        | cons c rest ihr =>
          rw [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          have hc_ord : c ∈ OT.childOrder v := hsub c List.mem_cons_self
          have his_c : OT.tree.isChild v c := (OT.mem_order v c).1 hc_ord
          have hlc : OT.tree.level c = OT.tree.level v + 1 := OT.tree.level_child his_c
          refine ⟨ih c (by omega), ihr hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem c hx)), ?_⟩
          intro w hw1 w2 hw2 heq
          subst heq
          simp only [List.mem_flatMap] at hw2
          rcases hw2 with ⟨c', hc'r, hw2'⟩
          have hc'_ord : c' ∈ OT.childOrder v := hsub c' (List.mem_cons_of_mem c hc'r)
          have his_c' : OT.tree.isChild v c' := (OT.mem_order v c').1 hc'_ord
          have hlc' : OT.tree.level c' = OT.tree.level v + 1 := OT.tree.level_child his_c'
          rcases (mem_encodeAux_labels OT f c w (by omega)).1 hw1 with ⟨k1, _, hit1, hlw1⟩
          rcases (mem_encodeAux_labels OT f c' w (by omega)).1 hw2' with ⟨k2, _, hit2, hlw2⟩
          have hk : k1 = k2 := by omega
          subst hk
          have hcc' : c = c' := hit1.symm.trans hit2
          exact hnd.1 (hcc' ▸ hc'r)
      exact hflat (OT.childOrder v) hnd_ord (fun _ h => h)

theorem encode_valid {n : Nat} (OT : OrderedRootedTree n) : (encode OT).Valid n where
  root_zero := encodeAux_root OT (n + 1) ⟨0, Nat.succ_pos n⟩
  nodup_labels := nodup_encodeAux_labels OT (n + 1) ⟨0, Nat.succ_pos n⟩ (by omega)
  covers_all := by
    intro w
    have hmem := (mem_encodeAux_labels OT (n + 1) ⟨0, Nat.succ_pos n⟩ w (by omega)).2
    refine hmem ⟨OT.tree.level w, ?_, ?_, ?_⟩
    · have hle := OT.tree.level_le_n w
      rw [OT.tree.level_root]; omega
    · have hlv := OT.tree.level_iterParent (OT.tree.level w) w (Nat.le_refl _)
      have hz : OT.tree.level (OT.tree.iterParent (OT.tree.level w) w) = 0 := by omega
      by_cases h0 : (OT.tree.iterParent (OT.tree.level w) w).val = 0
      · exact Fin.ext h0
      · have hs := OT.tree.level_step _ h0
        omega
    · rw [OT.tree.level_root, Nat.zero_add]

theorem childrenOf_eq_nil_of_not_mem {α : Type} [DecidableEq α] (u : LPlaneTree α) (x : α)
    (hnot : x ∉ u.labels) : u.childrenOf x = [] := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.labels, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hnot
    simp only [LPlaneTree.childrenOf]
    have hne : a ≠ x := fun h => hnot.1 h.symm
    simp only [hne, ↓reduceIte]
    have hall : ∀ t ∈ cs, t.childrenOf x = [] :=
      fun t ht => childrenOf_eq_nil_of_not_mem t x (hnot.2 t ht)
    clear hnot hne
    induction cs with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons, hall t List.mem_cons_self, List.nil_append]
      exact ih (fun t' ht' => hall t' (List.mem_cons_of_mem t ht'))
termination_by sizeOf u

theorem flatMap_childrenOf_of_mem {α : Type} [DecidableEq α]
    (cs : List (LPlaneTree α)) (t : LPlaneTree α) (x : α)
    (ht : t ∈ cs) (hx : x ∈ t.labels)
    (hnd : (cs.flatMap LPlaneTree.labels).Nodup) :
    cs.flatMap (fun s => s.childrenOf x) = t.childrenOf x := by
  induction cs with
  | nil => cases ht
  | cons s ss ih =>
    simp only [List.flatMap_cons] at hnd ⊢
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.1 ht with rfl | hss
    · have hnot_ss : ∀ z ∈ ss, x ∉ z.labels := by
        intro z hz hxz
        exact hnd.2.2 x hx x (List.mem_flatMap.2 ⟨z, hz, hxz⟩) rfl
      have hnil : ∀ (l : List (LPlaneTree α)), (∀ z ∈ l, x ∉ z.labels) →
          l.flatMap (fun z => z.childrenOf x) = [] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons u us ihu =>
          simp only [List.flatMap_cons,
            childrenOf_eq_nil_of_not_mem u x (hl u List.mem_cons_self), List.nil_append]
          exact ihu (fun z hz => hl z (List.mem_cons_of_mem u hz))
      rw [hnil ss hnot_ss, List.append_nil]
    · have hnot_s : x ∉ s.labels := by
        intro hxs
        exact hnd.2.2 x hxs x (List.mem_flatMap.2 ⟨t, hss, hx⟩) rfl
      rw [childrenOf_eq_nil_of_not_mem s x hnot_s, List.nil_append]
      exact ih hss hnd.2.1

theorem encodeAux_childrenOf {n : Nat} (OT : OrderedRootedTree n) (fuel : Nat)
    (v w : Fin (n + 1)) (hfuel : n - OT.tree.level v ≤ fuel)
    (hw : w ∈ (encodeAux OT fuel v).labels) :
    (encodeAux OT fuel v).childrenOf w = OT.childOrder w := by
  induction fuel generalizing v with
  | zero =>
    have hlv : OT.tree.level v = n := by
      have := OT.tree.level_le_n v; omega
    simp only [encodeAux, LPlaneTree.labels, List.flatMap_nil, List.mem_singleton] at hw
    subst hw
    simp only [encodeAux, LPlaneTree.childrenOf, ↓reduceIte, List.map_nil]
    cases hco : OT.childOrder w with
    | nil => rfl
    | cons c _ =>
      have hc : OT.tree.isChild w c := (OT.mem_order w c).1 (hco ▸ List.mem_cons_self)
      have hlc := OT.tree.level_child hc
      have hle := OT.tree.level_le_n c
      omega
  | succ f ih =>
    have hnd := nodup_encodeAux_labels OT (f + 1) v hfuel
    simp only [encodeAux, LPlaneTree.labels] at hw hnd
    rw [List.nodup_cons] at hnd
    simp only [encodeAux, LPlaneTree.childrenOf]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, List.map_map]
      have hmap : LPlaneTree.root ∘ encodeAux OT f = id := by
        funext x; exact encodeAux_root OT f x
      rw [hmap, List.map_id]
    · simp only [hvw, ↓reduceIte]
      rcases List.mem_cons.1 hw with heq | hsub
      · exact False.elim (hvw heq.symm)
      · rw [List.mem_flatMap] at hsub
        rcases hsub with ⟨t, ht_map, hwt⟩
        rw [flatMap_childrenOf_of_mem _ t w ht_map hwt hnd.2]
        rw [List.mem_map] at ht_map
        rcases ht_map with ⟨c, hc_ord, rfl⟩
        have his := (OT.mem_order v c).1 hc_ord
        have hlc := OT.tree.level_child his
        exact ih c (by omega) hwt

theorem encode_childrenOf {n : Nat} (OT : OrderedRootedTree n) (v : Fin (n + 1)) :
    (encode OT).childrenOf v = OT.childOrder v :=
  encodeAux_childrenOf OT (n + 1) ⟨0, Nat.succ_pos n⟩ v (by omega) ((encode_valid OT).covers_all v)

theorem encode_outDegree_eq_childCount {n : Nat} (OT : OrderedRootedTree n) (v : Fin (n + 1)) :
    (encode OT).outDegree v = OT.tree.childCount v := by
  simp only [LPlaneTree.outDegree, encode_childrenOf, OrderedRootedTree.childOrder_length]

theorem encode_injective {n : Nat} {OT₁ OT₂ : OrderedRootedTree n}
    (h : encode OT₁ = encode OT₂) : OT₁ = OT₂ := by
  have hord : OT₁.childOrder = OT₂.childOrder := by
    funext v
    rw [← encode_childrenOf OT₁ v, ← encode_childrenOf OT₂ v, h]
  have hpar : OT₁.tree.parent = OT₂.tree.parent := by
    funext w
    by_cases hw0 : w.val = 0
    · have hw : w = ⟨0, Nat.succ_pos n⟩ := Fin.ext hw0
      rw [hw, OT₁.tree.parent_root, OT₂.tree.parent_root]
    · have his1 : OT₁.tree.isChild (OT₁.tree.parent w) w := ⟨hw0, rfl⟩
      have hmem1 : w ∈ OT₁.childOrder (OT₁.tree.parent w) := (OT₁.mem_order _ _).2 his1
      rw [hord] at hmem1
      have his2 : OT₂.tree.isChild (OT₁.tree.parent w) w := (OT₂.mem_order _ _).1 hmem1
      exact his2.2.symm
  have hlev : OT₁.tree.level = OT₂.tree.level := RootedTree.level_unique OT₁.tree OT₂.tree hpar
  cases OT₁ with
  | mk t₁ ord₁ nd₁ mem₁ =>
    cases OT₂ with
    | mk t₂ ord₂ nd₂ mem₂ =>
      cases t₁; cases t₂
      dsimp only at hord hpar hlev
      subst hpar; subst hlev; subst hord
      rfl

/-! ### Inverse Map Psi : L_n -> OrderedRootedTree n and Complete Reconstruction -/

theorem nodup_sub_of_flatMap {α : Type} (cs : List (LPlaneTree α)) (t : LPlaneTree α)
    (ht : t ∈ cs) (hnd : (cs.flatMap LPlaneTree.labels).Nodup) : t.labels.Nodup := by
  induction cs with
  | nil => cases ht
  | cons s ss ih =>
    simp only [List.flatMap_cons] at hnd
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.1 ht with rfl | hss
    · exact hnd.1
    · exact ih hss hnd.2.1

theorem eq_of_mem_flatMap_nodup {α : Type} (cs : List (LPlaneTree α))
    (t₁ t₂ : LPlaneTree α) (y : α)
    (h1 : t₁ ∈ cs) (h2 : t₂ ∈ cs) (hy1 : y ∈ t₁.labels) (hy2 : y ∈ t₂.labels)
    (hnd : (cs.flatMap LPlaneTree.labels).Nodup) : t₁ = t₂ := by
  induction cs with
  | nil => cases h1
  | cons s ss ih =>
    simp only [List.flatMap_cons] at hnd
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.1 h1 with rfl | h1s
    · rcases List.mem_cons.1 h2 with rfl | h2s
      · rfl
      · exact False.elim (hnd.2.2 y hy1 y (List.mem_flatMap.2 ⟨t₂, h2s, hy2⟩) rfl)
    · rcases List.mem_cons.1 h2 with rfl | h2s
      · exact False.elim (hnd.2.2 y hy2 y (List.mem_flatMap.2 ⟨t₁, h1s, hy1⟩) rfl)
      · exact ih h1s h2s hnd.2.1

theorem nodup_childrenOf {α : Type} [DecidableEq α] (u : LPlaneTree α) (hnd : u.labels.Nodup) (x : α) :
    (u.childrenOf x).Nodup := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.labels] at hnd
    rw [List.nodup_cons] at hnd
    simp only [LPlaneTree.childrenOf]
    split
    · have hroots : ∀ (l : List (LPlaneTree α)), (l.flatMap LPlaneTree.labels).Nodup →
          (l.map LPlaneTree.root).Nodup := by
        intro l hl
        induction l with
        | nil => exact List.nodup_nil
        | cons t ts ih =>
          simp only [List.flatMap_cons] at hl
          rw [List.nodup_append] at hl
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hl.2.1⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨s, hs, hreq⟩
          exact hl.2.2 t.root t.root_mem_labels s.root (List.mem_flatMap.2 ⟨s, hs, s.root_mem_labels⟩) hreq.symm
      exact hroots cs hnd.2
    · by_cases hex : ∃ t ∈ cs, x ∈ t.labels
      · rcases hex with ⟨t, ht, hxt⟩
        rw [flatMap_childrenOf_of_mem cs t x ht hxt hnd.2]
        exact nodup_childrenOf t (nodup_sub_of_flatMap cs t ht hnd.2) x
      · have hnil : cs.flatMap (fun s => s.childrenOf x) = [] := by
          have hall : ∀ s ∈ cs, x ∉ s.labels := fun s hs hxs => hex ⟨s, hs, hxs⟩
          clear hex hnd
          induction cs with
          | nil => rfl
          | cons s ss ihs =>
            simp only [List.flatMap_cons,
              childrenOf_eq_nil_of_not_mem s x (hall s List.mem_cons_self), List.nil_append]
            exact ihs (fun s' hs' => hall s' (List.mem_cons_of_mem s hs'))
        rw [hnil]
        exact List.nodup_nil
termination_by sizeOf u

theorem mem_labels_of_mem_childrenOf {α : Type} [DecidableEq α] (u : LPlaneTree α) (x y : α)
    (hy : y ∈ u.childrenOf x) : y ∈ u.labels := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.childrenOf] at hy
    simp only [LPlaneTree.labels, List.mem_cons, List.mem_flatMap]
    split at hy
    · right
      rw [List.mem_map] at hy
      rcases hy with ⟨t, ht, rfl⟩
      exact ⟨t, ht, t.root_mem_labels⟩
    · right
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨t, ht, hyt⟩
      exact ⟨t, ht, mem_labels_of_mem_childrenOf t x y hyt⟩
termination_by sizeOf u

theorem root_not_mem_childrenOf {α : Type} [DecidableEq α] (u : LPlaneTree α)
    (hnd : u.labels.Nodup) (x : α) : u.root ∉ u.childrenOf x := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.labels] at hnd
    rw [List.nodup_cons] at hnd
    simp only [LPlaneTree.root, LPlaneTree.childrenOf]
    split
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨t, ht, hrt⟩
      have ha : a ∈ t.labels := hrt ▸ t.root_mem_labels
      exact hnd.1 (List.mem_flatMap.2 ⟨t, ht, ha⟩)
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨t, ht, hat⟩
      exact hnd.1 (List.mem_flatMap.2 ⟨t, ht, mem_labels_of_mem_childrenOf t x a hat⟩)

theorem depthOfList_none {α : Type} [DecidableEq α] (x : α) (cs : List (LPlaneTree α))
    (hnot : x ∉ cs.flatMap LPlaneTree.labels) : LPlaneTree.depthOfList x cs = none := by
  match cs with
  | [] => unfold LPlaneTree.depthOfList; rfl
  | (.node a sub) :: ts =>
    simp only [List.flatMap_cons, LPlaneTree.labels, List.mem_append, List.mem_cons, not_or] at hnot
    have hne : a ≠ x := fun h => hnot.1.1 h.symm
    unfold LPlaneTree.depthOfList
    simp only [hne, ↓reduceIte]
    rw [depthOfList_none x sub hnot.1.2, depthOfList_none x ts hnot.2]
termination_by sizeOf cs

theorem parentOfList_none {α : Type} [DecidableEq α] (x : α) (cs : List (LPlaneTree α))
    (hnot : x ∉ cs.flatMap LPlaneTree.labels) : LPlaneTree.parentOfList x cs = none := by
  match cs with
  | [] => unfold LPlaneTree.parentOfList; rfl
  | (.node a sub) :: ts =>
    simp only [List.flatMap_cons, LPlaneTree.labels, List.mem_append, List.mem_cons, not_or] at hnot
    have hnr : x ∉ sub.map LPlaneTree.root := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨t, ht, rfl⟩
      exact hnot.1.2 (List.mem_flatMap.2 ⟨t, ht, t.root_mem_labels⟩)
    unfold LPlaneTree.parentOfList
    simp only [hnr, ↓reduceIte]
    rw [parentOfList_none x sub hnot.1.2, parentOfList_none x ts hnot.2]
termination_by sizeOf cs

theorem depthOfList_of_mem {α : Type} [DecidableEq α] (x : α) (cs : List (LPlaneTree α))
    (t : LPlaneTree α) (d : Nat) (ht : t ∈ cs) (hx : x ∈ t.labels)
    (hd : t.depthOf x = some d) (hnd : (cs.flatMap LPlaneTree.labels).Nodup) :
    LPlaneTree.depthOfList x cs = some d := by
  induction cs with
  | nil => cases ht
  | cons s ss ih =>
    simp only [List.flatMap_cons] at hnd
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.1 ht with rfl | hss
    · cases t with
      | node a sub =>
        rw [depthOf_node] at hd
        unfold LPlaneTree.depthOfList
        split at hd
        · rename_i hax; simp [hax, hd]
        · rename_i hax
          simp only [hax, ↓reduceIte]
          cases hsub : LPlaneTree.depthOfList x sub with
          | none => simp [hsub] at hd
          | some d0 =>
            simp only [hsub, Option.map_some, Option.some.injEq] at hd
            simp [hd]
    · have hnot_s : x ∉ s.labels := fun hxs =>
        hnd.2.2 x hxs x (List.mem_flatMap.2 ⟨t, hss, hx⟩) rfl
      cases s with
      | node a sub =>
        simp only [LPlaneTree.labels, List.mem_cons, not_or] at hnot_s
        have hne : a ≠ x := fun h => hnot_s.1 h.symm
        unfold LPlaneTree.depthOfList
        simp only [hne, ↓reduceIte, depthOfList_none x sub hnot_s.2]
        exact ih hss hnd.2.1

theorem parentOfList_of_mem {α : Type} [DecidableEq α] (x : α) (cs : List (LPlaneTree α))
    (t : LPlaneTree α) (p : α) (ht : t ∈ cs) (hx : x ∈ t.labels)
    (hp : t.parentOf x = some p) (hnd : (cs.flatMap LPlaneTree.labels).Nodup) :
    LPlaneTree.parentOfList x cs = some p := by
  induction cs with
  | nil => cases ht
  | cons s ss ih =>
    simp only [List.flatMap_cons] at hnd
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.1 ht with rfl | hss
    · cases t with
      | node a sub =>
        rw [parentOf_node] at hp
        unfold LPlaneTree.parentOfList
        split at hp
        · rename_i hmem; simp [hmem, hp]
        · rename_i hmem
          simp only [hmem, ↓reduceIte]
          cases hsub : LPlaneTree.parentOfList x sub with
          | none => simp [hsub] at hp
          | some p0 =>
            simp only [hsub, Option.some.injEq] at hp
            simp [hp]
    · have hnot_s : x ∉ s.labels := fun hxs =>
        hnd.2.2 x hxs x (List.mem_flatMap.2 ⟨t, hss, hx⟩) rfl
      cases s with
      | node a sub =>
        simp only [LPlaneTree.labels, List.mem_cons, not_or] at hnot_s
        have hnr : x ∉ sub.map LPlaneTree.root := by
          intro hm; rw [List.mem_map] at hm; rcases hm with ⟨z, hz, rfl⟩
          exact hnot_s.2 (List.mem_flatMap.2 ⟨z, hz, z.root_mem_labels⟩)
        unfold LPlaneTree.parentOfList
        simp only [hnr, ↓reduceIte, parentOfList_none x sub hnot_s.2]
        exact ih hss hnd.2.1

theorem exists_parent_and_depth {α : Type} [DecidableEq α] (u : LPlaneTree α)
    (hnd : u.labels.Nodup) (y : α) (hy : y ∈ u.labels) :
    ∃ d, u.depthOf y = some d ∧
      (y = u.root → d = 0) ∧
      (y ≠ u.root → ∃ p, u.parentOf y = some p ∧ y ∈ u.childrenOf p ∧
        u.depthOf p = some (d - 1) ∧ 1 ≤ d ∧ p ∈ u.labels) := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.labels] at hnd hy
    rw [List.nodup_cons] at hnd
    by_cases hya : y = a
    · subst hya
      refine ⟨0, ?_, fun _ => rfl, fun h => False.elim (h rfl)⟩
      rw [depthOf_node]; simp
    · have hycs : y ∈ cs.flatMap LPlaneTree.labels := by
        rcases List.mem_cons.1 hy with h1 | h2
        · exact False.elim (hya h1)
        · exact h2
      rw [List.mem_flatMap] at hycs
      rcases hycs with ⟨t, ht, hyt⟩
      have htnd := nodup_sub_of_flatMap cs t ht hnd.2
      rcases exists_parent_and_depth t htnd y hyt with ⟨d0, hd0, hroot0, hnonroot0⟩
      have hdep_u : (LPlaneTree.node a cs).depthOf y = some (d0 + 1) := by
        rw [depthOf_node]
        have hne : a ≠ y := fun h => hya h.symm
        simp only [hne, ↓reduceIte, depthOfList_of_mem y cs t d0 ht hyt hd0 hnd.2, Option.map_some]
      refine ⟨d0 + 1, hdep_u, fun h => False.elim (hya h), fun _ => ?_⟩
      by_cases hyr : y = t.root
      · refine ⟨a, ?_, ?_, ?_, by omega, (LPlaneTree.node a cs).root_mem_labels⟩
        · rw [parentOf_node]
          have hmr : y ∈ cs.map LPlaneTree.root := List.mem_map.2 ⟨t, ht, hyr.symm⟩
          simp [hmr]
        · simp only [LPlaneTree.childrenOf, ↓reduceIte]
          exact List.mem_map.2 ⟨t, ht, hyr.symm⟩
        · have hd0z : d0 = 0 := hroot0 hyr
          subst hd0z
          rw [depthOf_node]; simp
      · rcases hnonroot0 hyr with ⟨p, hpar_t, hch_t, hdp_t, hd0_pos, hp_mem_t⟩
        have hnot_root_cs : y ∉ cs.map LPlaneTree.root := by
          intro hmr
          rw [List.mem_map] at hmr
          rcases hmr with ⟨s, hs, hrs⟩
          have hys : y ∈ s.labels := hrs ▸ s.root_mem_labels
          have hst : s = t := eq_of_mem_flatMap_nodup cs s t y hs ht hys hyt hnd.2
          subst hst
          exact hyr hrs.symm
        have hp_ne_a : a ≠ p := fun h => hnd.1 (List.mem_flatMap.2 ⟨t, ht, h ▸ hp_mem_t⟩)
        have hp_mem_u : p ∈ (LPlaneTree.node a cs).labels := by
          simp only [LPlaneTree.labels]
          exact List.mem_cons_of_mem a (List.mem_flatMap.2 ⟨t, ht, hp_mem_t⟩)
        refine ⟨p, ?_, ?_, ?_, by omega, hp_mem_u⟩
        · rw [parentOf_node]
          simp only [hnot_root_cs, ↓reduceIte]
          exact parentOfList_of_mem y cs t p ht hyt hpar_t hnd.2
        · simp only [LPlaneTree.childrenOf, hp_ne_a, ↓reduceIte]
          exact List.mem_flatMap.2 ⟨t, ht, hch_t⟩
        · rw [depthOf_node]
          simp only [hp_ne_a, ↓reduceIte,
            depthOfList_of_mem p cs t (d0 - 1) ht hp_mem_t hdp_t hnd.2, Option.map_some]
          congr 1; omega
termination_by sizeOf u

theorem childrenOf_parent_unique {α : Type} [DecidableEq α] (u : LPlaneTree α)
    (hnd : u.labels.Nodup) {p₁ p₂ y : α}
    (h1 : y ∈ u.childrenOf p₁) (h2 : y ∈ u.childrenOf p₂) : p₁ = p₂ := by
  match u with
  | .node a cs =>
    simp only [LPlaneTree.labels] at hnd
    rw [List.nodup_cons] at hnd
    simp only [LPlaneTree.childrenOf] at h1 h2
    split at h1
    · rename_i ha1
      split at h2
      · rename_i ha2; exact ha1.symm.trans ha2
      · rw [List.mem_map] at h1
        rw [List.mem_flatMap] at h2
        rcases h1 with ⟨t₁, ht₁, hrt₁⟩
        rcases h2 with ⟨t₂, ht₂, hyt₂⟩
        have hy1 : y ∈ t₁.labels := hrt₁ ▸ t₁.root_mem_labels
        have hy2 : y ∈ t₂.labels := mem_labels_of_mem_childrenOf t₂ p₂ y hyt₂
        have ht12 := eq_of_mem_flatMap_nodup cs t₁ t₂ y ht₁ ht₂ hy1 hy2 hnd.2
        subst ht12
        exact False.elim (root_not_mem_childrenOf t₁ (nodup_sub_of_flatMap cs t₁ ht₁ hnd.2) p₂ (hrt₁ ▸ hyt₂))
    · rename_i ha1
      split at h2
      · rename_i ha2
        rw [List.mem_flatMap] at h1
        rw [List.mem_map] at h2
        rcases h1 with ⟨t₁, ht₁, hyt₁⟩
        rcases h2 with ⟨t₂, ht₂, hrt₂⟩
        have hy1 : y ∈ t₁.labels := mem_labels_of_mem_childrenOf t₁ p₁ y hyt₁
        have hy2 : y ∈ t₂.labels := hrt₂ ▸ t₂.root_mem_labels
        have ht12 := eq_of_mem_flatMap_nodup cs t₁ t₂ y ht₁ ht₂ hy1 hy2 hnd.2
        subst ht12
        exact False.elim (root_not_mem_childrenOf t₁ (nodup_sub_of_flatMap cs t₁ ht₁ hnd.2) p₁ (hrt₂ ▸ hyt₁))
      · rw [List.mem_flatMap] at h1 h2
        rcases h1 with ⟨t₁, ht₁, hyt₁⟩
        rcases h2 with ⟨t₂, ht₂, hyt₂⟩
        have hy1 : y ∈ t₁.labels := mem_labels_of_mem_childrenOf t₁ p₁ y hyt₁
        have hy2 : y ∈ t₂.labels := mem_labels_of_mem_childrenOf t₂ p₂ y hyt₂
        have ht12 := eq_of_mem_flatMap_nodup cs t₁ t₂ y ht₁ ht₂ hy1 hy2 hnd.2
        subst ht12
        exact childrenOf_parent_unique t₁ (nodup_sub_of_flatMap cs t₁ ht₁ hnd.2) hyt₁ hyt₂
termination_by sizeOf u

def decode {n : Nat} (u : LPlaneTree (Fin (n + 1))) (hu : u.Valid n) : OrderedRootedTree n where
  tree := {
    parent := fun v =>
      if v.val = 0 then ⟨0, Nat.succ_pos n⟩
      else (u.parentOf v).getD ⟨0, Nat.succ_pos n⟩
    level := fun v => (u.depthOf v).getD 0
    parent_root := by simp
    level_root := by
      have h := exists_parent_and_depth u hu.nodup_labels ⟨0, Nat.succ_pos n⟩ (hu.covers_all _)
      rcases h with ⟨d, hd, hroot, _⟩
      have hd0 : d = 0 := hroot hu.root_zero.symm
      rw [hd, hd0]; rfl
    level_step := by
      intro v hv0
      have hv_ne : v ≠ u.root := by rw [hu.root_zero]; intro heq; exact hv0 (congrArg Fin.val heq)
      rcases exists_parent_and_depth u hu.nodup_labels v (hu.covers_all v) with ⟨d, hd, _, hnr⟩
      rcases hnr hv_ne with ⟨p, hpar, _, hdp, hdpos, _⟩
      simp only [hv0, ↓reduceIte, hpar, Option.getD_some, hd, hdp]
      omega
  }
  childOrder := u.childrenOf
  nodup_order := nodup_childrenOf u hu.nodup_labels
  mem_order := by
    intro v w
    constructor
    · intro hmem
      have hw_ne_root : w ≠ u.root := fun h => root_not_mem_childrenOf u hu.nodup_labels v (h ▸ hmem)
      have hw0 : w.val ≠ 0 := by
        intro h0; exact hw_ne_root (by rw [hu.root_zero]; exact Fin.ext h0)
      rcases exists_parent_and_depth u hu.nodup_labels w (hu.covers_all w) with ⟨_, _, _, hnr⟩
      rcases hnr hw_ne_root with ⟨p, hpar, hchp, _, _, _⟩
      have hpv : p = v := childrenOf_parent_unique u hu.nodup_labels hchp hmem
      refine ⟨hw0, ?_⟩
      simp only [hw0, ↓reduceIte, hpar, Option.getD_some, hpv]
    · rintro ⟨hw0, hpar_eq⟩
      have hw_ne_root : w ≠ u.root := by rw [hu.root_zero]; intro heq; exact hw0 (congrArg Fin.val heq)
      rcases exists_parent_and_depth u hu.nodup_labels w (hu.covers_all w) with ⟨_, _, _, hnr⟩
      rcases hnr hw_ne_root with ⟨p, hpar, hchp, _, _, _⟩
      simp only [hw0, ↓reduceIte, hpar, Option.getD_some] at hpar_eq
      rw [← hpar_eq]
      exact hchp

theorem map_eq_self_of_forall {α : Type} (l : List α) (f : α → α) (h : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem encodeAux_reconstruct {n : Nat} (OT : OrderedRootedTree n) (fuel : Nat)
    (u : LPlaneTree (Fin (n + 1)))
    (hnd : u.labels.Nodup)
    (hagree : ∀ x ∈ u.labels, OT.childOrder x = u.childrenOf x)
    (hfuel : n - OT.tree.level u.root + 1 ≤ fuel) :
    encodeAux OT fuel u.root = u := by
  match u with
  | .node a cs =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [LPlaneTree.root, encodeAux]
      have ha_ord : OT.childOrder a = cs.map LPlaneTree.root := by
        have h := hagree a (LPlaneTree.node a cs).root_mem_labels
        simp only [LPlaneTree.childrenOf, ↓reduceIte] at h
        exact h
      rw [ha_ord, List.map_map]
      congr 1
      simp only [LPlaneTree.labels] at hnd
      rw [List.nodup_cons] at hnd
      apply map_eq_self_of_forall
      intro t ht
      simp only [Function.comp_apply]
      have htnd := nodup_sub_of_flatMap cs t ht hnd.2
      have htagree : ∀ x ∈ t.labels, OT.childOrder x = t.childrenOf x := by
        intro x hx
        have hxa : x ∈ (LPlaneTree.node a cs).labels := by
          simp only [LPlaneTree.labels]
          exact List.mem_cons_of_mem a (List.mem_flatMap.2 ⟨t, ht, hx⟩)
        have hax := hagree x hxa
        have hne : a ≠ x := fun h => hnd.1 (List.mem_flatMap.2 ⟨t, ht, h ▸ hx⟩)
        simp only [LPlaneTree.childrenOf, hne, ↓reduceIte] at hax
        rw [hax, flatMap_childrenOf_of_mem cs t x ht hx hnd.2]
      have htr_mem : t.root ∈ OT.childOrder a := by
        rw [ha_ord]; exact List.mem_map.2 ⟨t, ht, rfl⟩
      have htr_ch : OT.tree.isChild a t.root := (OT.mem_order a t.root).1 htr_mem
      have hlt : OT.tree.level t.root = OT.tree.level a + 1 := OT.tree.level_child htr_ch
      have hle_t : OT.tree.level t.root ≤ n := OT.tree.level_le_n t.root
      have hfuel_t : n - OT.tree.level t.root + 1 ≤ f := by
        simp only [LPlaneTree.root] at hfuel
        omega
      exact encodeAux_reconstruct OT f t htnd htagree hfuel_t
termination_by sizeOf u

theorem encode_decode {n : Nat} (u : LPlaneTree (Fin (n + 1))) (hu : u.Valid n) :
    encode (decode u hu) = u := by
  unfold encode
  have hroot : ⟨0, Nat.succ_pos n⟩ = u.root := hu.root_zero.symm
  rw [hroot]
  apply encodeAux_reconstruct (decode u hu) (n + 1) u hu.nodup_labels (fun _ _ => rfl)
  have h0 : (decode u hu).tree.level u.root = 0 := by
    rw [hu.root_zero]; exact (decode u hu).tree.level_root
  omega

theorem decode_encode {n : Nat} (OT : OrderedRootedTree n) :
    decode (encode OT) (encode_valid OT) = OT :=
  encode_injective (encode_decode (encode OT) (encode_valid OT))

/-! ## Section 4: Unlabeled Plane-Tree Enumeration (Structurally Recursive & Kernel-Computable!) -/

def PlaneTree.size : PlaneTree → Nat
  | .node cs => 1 + (cs.map PlaneTree.size).sum

def planeTreeCountAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 => sumRange (fun i => planeTreeCountAux fuel i * planeTreeCountAux fuel (m - i)) (m + 1)

def planeTreeCount (m : Nat) : Nat := planeTreeCountAux m m

theorem planeTreeCount_eq_catalan (m : Nat) : planeTreeCount m = catalan m := by
  have haux : ∀ fuel n, planeTreeCountAux fuel n = catalanAux fuel n := by
    intro fuel
    induction fuel with
    | zero => intro n; rfl
    | succ f ih =>
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        simp only [planeTreeCountAux, catalanAux]
        apply sumRange_congr
        intro i _
        rw [ih i, ih (k - i)]
  exact haux m m

def allPlaneTreesAux : Nat → Nat → List PlaneTree
  | 0, _ => [.node []]
  | _ + 1, 0 => [.node []]
  | fuel + 1, m + 1 =>
    (List.range (m + 1)).flatMap fun i =>
      (allPlaneTreesAux fuel i).flatMap fun firstSub =>
        (allPlaneTreesAux fuel (m - i)).map fun restTree =>
          match restTree with
          | .node restChildren => .node (firstSub :: restChildren)

def allPlaneTrees (m : Nat) : List PlaneTree := allPlaneTreesAux m m

theorem allPlaneTreesAux_eq_of_le (fuel₁ fuel₂ n : Nat) (h1 : n ≤ fuel₁) (h2 : n ≤ fuel₂) :
    allPlaneTreesAux fuel₁ n = allPlaneTreesAux fuel₂ n := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ with
  | ind n ih =>
    cases n with
    | zero => cases fuel₁ <;> cases fuel₂ <;> rfl
    | succ m =>
      cases fuel₁ with
      | zero => omega
      | succ f₁ =>
        cases fuel₂ with
        | zero => omega
        | succ f₂ =>
          simp only [allPlaneTreesAux]
          have hcongr : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → List β),
              (∀ x ∈ l, g₁ x = g₂ x) → l.flatMap g₁ = l.flatMap g₂ := by
            intro α β l g₁ g₂ hg
            induction l with
            | nil => rfl
            | cons x xs ihx =>
              simp only [List.flatMap_cons, hg x List.mem_cons_self,
                ihx (fun y hy => hg y (List.mem_cons_of_mem x hy))]
          apply hcongr
          intro i hi
          have hilt : i < m + 1 := List.mem_range.1 hi
          rw [ih i (by omega) f₁ f₂ (by omega) (by omega),
              ih (m - i) (by omega) f₁ f₂ (by omega) (by omega)]

theorem allPlaneTrees_succ (m : Nat) :
    allPlaneTrees (m + 1) =
      (List.range (m + 1)).flatMap fun i =>
        (allPlaneTrees i).flatMap fun firstSub =>
          (allPlaneTrees (m - i)).map fun restTree =>
            match restTree with
            | .node restChildren => .node (firstSub :: restChildren) := by
  simp only [allPlaneTrees, allPlaneTreesAux]
  have hcongr : ∀ {α β : Type} (l : List α) (g₁ g₂ : α → List β),
      (∀ x ∈ l, g₁ x = g₂ x) → l.flatMap g₁ = l.flatMap g₂ := by
    intro α β l g₁ g₂ hg
    induction l with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.flatMap_cons, hg x List.mem_cons_self,
        ihx (fun y hy => hg y (List.mem_cons_of_mem x hy))]
  apply hcongr
  intro i hi
  have hilt : i < m + 1 := List.mem_range.1 hi
  rw [allPlaneTreesAux_eq_of_le m i i (by omega) (Nat.le_refl i),
      allPlaneTreesAux_eq_of_le m (m - i) (m - i) (by omega) (Nat.le_refl _)]

theorem length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

theorem sum_map_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = sumRange f n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [sumRange]

theorem length_allPlaneTrees_eq_catalan (m : Nat) : (allPlaneTrees m).length = catalan m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rfl
    | k + 1 =>
      rw [allPlaneTrees_succ, catalan_succ, length_flatMap_eq_sum]
      have hterm : ∀ i, i < k + 1 →
          ((allPlaneTrees i).flatMap fun firstSub =>
            (allPlaneTrees (k - i)).map fun restTree =>
              match restTree with
              | .node restChildren => PlaneTree.node (firstSub :: restChildren)).length =
          catalan i * catalan (k - i) := by
        intro i hi
        rw [length_flatMap_eq_sum]
        have hsum_const : ∀ (l : List PlaneTree) (g : PlaneTree → Nat) (c : Nat),
            (∀ x ∈ l, g x = c) → (l.map g).sum = l.length * c := by
          intro l g c hc
          induction l with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              hc y List.mem_cons_self, ihy (fun z hz => hc z (List.mem_cons_of_mem y hz)),
              Nat.succ_mul, Nat.add_comm]
        rw [hsum_const (allPlaneTrees i) _ (catalan (k - i)) (fun _ _ => by
          rw [List.length_map, ih (k - i) (by omega)])]
        rw [ih i (by omega)]
      have hmap_eq : (List.range (k + 1)).map (fun i =>
          ((allPlaneTrees i).flatMap fun firstSub =>
            (allPlaneTrees (k - i)).map fun restTree =>
              match restTree with
              | .node restChildren => PlaneTree.node (firstSub :: restChildren)).length) =
          (List.range (k + 1)).map (fun i => catalan i * catalan (k - i)) := by
        apply List.map_congr_left
        intro i hi
        exact hterm i (List.mem_range.1 hi)
      rw [hmap_eq, sum_map_range]

theorem size_mem_allPlaneTrees (m : Nat) (t : PlaneTree) (ht : t ∈ allPlaneTrees m) :
    t.size = m + 1 := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    match m with
    | 0 =>
      simp only [allPlaneTrees, allPlaneTreesAux, List.mem_singleton] at ht
      subst ht; simp [PlaneTree.size]
    | k + 1 =>
      rw [allPlaneTrees_succ] at ht
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at ht
      rcases ht with ⟨i, hi, firstSub, hfs, restTree, hrt, rfl⟩
      cases restTree with
      | node restChildren =>
        have h1 := ih i (by omega) firstSub hfs
        have h2 := ih (k - i) (by omega) (.node restChildren) hrt
        simp only [PlaneTree.size, List.map_cons, List.sum_cons] at h2 ⊢
        omega

theorem nodup_allPlaneTrees (m : Nat) : (allPlaneTrees m).Nodup := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact nodup_singleton (PlaneTree.node [])
    | k + 1 =>
      rw [allPlaneTrees_succ]
      have hblock_nd : ∀ i, i < k + 1 →
          ((allPlaneTrees i).flatMap fun firstSub =>
            (allPlaneTrees (k - i)).map fun restTree =>
              match restTree with
              | .node restChildren => PlaneTree.node (firstSub :: restChildren)).Nodup := by
        intro i hi
        have hnd_i := ih i (by omega)
        have hnd_r := ih (k - i) (by omega)
        have haux : ∀ (l : List PlaneTree), l.Nodup →
            (l.flatMap fun firstSub =>
              (allPlaneTrees (k - i)).map fun restTree =>
                match restTree with
                | .node restChildren => PlaneTree.node (firstSub :: restChildren)).Nodup := by
          intro l hl
          induction l with
          | nil => exact List.nodup_nil
          | cons fs rest ihr =>
            rw [List.nodup_cons] at hl
            simp only [List.flatMap_cons]
            rw [List.nodup_append]
            refine ⟨?_, ihr hl.2, ?_⟩
            · exact nodup_map_of_inj (fun a b hab => by
                cases a; cases b
                simp only [PlaneTree.node.injEq, List.cons.injEq] at hab
                rw [hab.2]) hnd_r
            · intro x hx y hy heq
              subst heq
              rw [List.mem_map] at hx
              rw [List.mem_flatMap] at hy
              rcases hx with ⟨r1, _, rfl⟩
              rcases hy with ⟨fs2, hfs2, hr2⟩
              rw [List.mem_map] at hr2
              rcases hr2 with ⟨r2, _, hnode⟩
              cases r1; cases r2
              simp only [PlaneTree.node.injEq, List.cons.injEq] at hnode
              exact hl.1 (hnode.1 ▸ hfs2)
        exact haux (allPlaneTrees i) hnd_i
      have hrange : ∀ (is : List Nat), is.Nodup → (∀ i ∈ is, i < k + 1) →
          (is.flatMap fun i =>
            (allPlaneTrees i).flatMap fun firstSub =>
              (allPlaneTrees (k - i)).map fun restTree =>
                match restTree with
                | .node restChildren => PlaneTree.node (firstSub :: restChildren)).Nodup := by
        intro is his hlt
        induction is with
        | nil => exact List.nodup_nil
        | cons i js ihj =>
          rw [List.nodup_cons] at his
          simp only [List.flatMap_cons]
          rw [List.nodup_append]
          refine ⟨hblock_nd i (hlt i List.mem_cons_self),
                  ihj his.2 (fun j hj => hlt j (List.mem_cons_of_mem i hj)), ?_⟩
          intro x hx y hy heq
          subst heq
          rw [List.mem_flatMap] at hx hy
          rcases hx with ⟨fs1, hfs1, hr1⟩
          rw [List.mem_map] at hr1
          rcases hr1 with ⟨r1, _, rfl⟩
          rcases hy with ⟨j, hj, hyj⟩
          rw [List.mem_flatMap] at hyj
          rcases hyj with ⟨fs2, hfs2, hr2⟩
          rw [List.mem_map] at hr2
          rcases hr2 with ⟨r2, _, hnode⟩
          cases r1; cases r2
          simp only [PlaneTree.node.injEq, List.cons.injEq] at hnode
          have hs1 := size_mem_allPlaneTrees i fs1 hfs1
          have hs2 := size_mem_allPlaneTrees j fs2 hfs2
          rw [← hnode.1] at hs1
          have hij : i = j := by omega
          exact his.1 (hij ▸ hj)
      exact hrange (List.range (k + 1)) List.nodup_range (fun _ hi => List.mem_range.1 hi)

/-! ## Section 5: Master Multivariate Weighting & In-Lean Computational Kernel Checks -/

mutual
def PlaneTree.weight (w : Nat → Nat) : PlaneTree → Nat
  | .node cs => w cs.length * PlaneTree.weightList w cs

def PlaneTree.weightList (w : Nat → Nat) : List PlaneTree → Nat
  | [] => 1
  | t :: ts => PlaneTree.weight w t * PlaneTree.weightList w ts
end

def planeTreeWeightedSum (w : Nat → Nat) (n : Nat) : Nat :=
  ((allPlaneTrees n).map (PlaneTree.weight w)).sum

mutual
theorem planeTree_weight_ones : ∀ t : PlaneTree, t.weight (fun _ => 1) = 1
  | .node cs => by
    simp only [PlaneTree.weight, Nat.one_mul, planeTree_weightList_ones cs]

theorem planeTree_weightList_ones : ∀ cs : List PlaneTree, PlaneTree.weightList (fun _ => 1) cs = 1
  | [] => rfl
  | t :: ts => by
    simp only [PlaneTree.weightList, planeTree_weight_ones t, planeTree_weightList_ones ts]
end

theorem planeTreeWeightedSum_ones (n : Nat) :
    planeTreeWeightedSum (fun _ => 1) n = catalan n := by
  simp only [planeTreeWeightedSum]
  have hmap : (allPlaneTrees n).map (PlaneTree.weight (fun _ => 1)) =
      (allPlaneTrees n).map (fun _ => 1) := by
    apply List.map_congr_left
    intro t _; exact planeTree_weight_ones t
  rw [hmap]
  have hsum1 : ∀ (l : List PlaneTree), (l.map (fun _ => 1)).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ ts ih => simp [ih, Nat.add_comm]
  rw [hsum1, length_allPlaneTrees_eq_catalan]

/-! ### Direct Concrete Spanning-Tree & k-Forest Enumerator Inside Lean (Closing v1 Sanity-Check Gap!) -/

def allTuples (base : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 =>
    (List.range base).flatMap fun x =>
      (allTuples base len).map (x :: ·)

def reachesRoot (k : Nat) (p : List Nat) : Nat → Nat → Bool
  | 0, v => v < k
  | fuel + 1, v =>
    if v < k then true
    else reachesRoot k p fuel (p.getD (v - k) (k + p.length))

def isAcyclicForest (n k : Nat) (p : List Nat) : Bool :=
  (List.range n).all fun i => reachesRoot k p n (k + i)

def forestChildCounts (n k : Nat) (p : List Nat) : List Nat :=
  (List.range (n + k)).map fun v => p.count v

def childFactorialWeight (counts : List Nat) : Nat :=
  (counts.map fact).foldl (· * ·) 1

def concreteForestWeightedSum (n k : Nat) : Nat :=
  let valid := (allTuples (n + k) n).filter (isAcyclicForest n k)
  (valid.map (fun p => childFactorialWeight (forestChildCounts n k p))).sum

def concreteTreeWeightedSum (n : Nat) : Nat :=
  concreteForestWeightedSum n 1

def concreteTreeMultivariateSum (w : Nat → Nat) (n : Nat) : Nat :=
  let valid := (allTuples (n + 1) n).filter (isAcyclicForest n 1)
  (valid.map (fun p =>
    let cs := forestChildCounts n 1 p
    (cs.map (fun c => fact c * w c)).foldl (· * ·) 1)).sum

def concreteTreeRootDegSum (n r : Nat) : Nat :=
  let valid := (allTuples (n + 1) n).filter (isAcyclicForest n 1)
  (valid.map (fun p =>
    let cs := forestChildCounts n 1 p
    if cs.getD 0 0 == r then childFactorialWeight cs else 0)).sum

def concreteTreeLeafCountSum (n leaves : Nat) : Nat :=
  let valid := (allTuples (n + 1) n).filter (isAcyclicForest n 1)
  (valid.map (fun p =>
    let cs := forestChildCounts n 1 p
    if cs.count 0 == leaves then childFactorialWeight cs else 0)).sum

/-! ### Kernel-Verified In-Lean Computational Cross-Checks (Zero `native_decide`, pure `decide` / `rfl`!) -/

theorem kernel_catalan_n0 : concreteTreeWeightedSum 0 = fact 0 * catalan 0 := by decide
theorem kernel_catalan_n1 : concreteTreeWeightedSum 1 = fact 1 * catalan 1 := by decide
theorem kernel_catalan_n2 : concreteTreeWeightedSum 2 = fact 2 * catalan 2 := by decide
theorem kernel_catalan_n3 : concreteTreeWeightedSum 3 = fact 3 * catalan 3 := by decide

theorem kernel_catalan_closed_matches_segner :
    (List.range 7).all (fun n => catalan n == catalanClosed n) = true := by decide

theorem kernel_ballot_n3 :
    concreteTreeRootDegSum 3 1 = fact 3 * ballot 3 1 ∧
    concreteTreeRootDegSum 3 2 = fact 3 * ballot 3 2 ∧
    concreteTreeRootDegSum 3 3 = fact 3 * ballot 3 3 := by decide

theorem kernel_narayana_n3 :
    concreteTreeLeafCountSum 3 1 = fact 3 * narayana 3 1 ∧
    concreteTreeLeafCountSum 3 2 = fact 3 * narayana 3 2 ∧
    concreteTreeLeafCountSum 3 3 = fact 3 * narayana 3 3 := by decide

theorem kernel_motzkin_n3 :
    concreteTreeMultivariateSum (fun d => if d ≤ 2 then 1 else 0) 3 = fact 3 * motzkin 3 ∧
    planeTreeWeightedSum (fun d => if d ≤ 2 then 1 else 0) 3 = motzkin 3 := by decide

theorem kernel_largeSchroder_n3 :
    concreteTreeMultivariateSum (fun d => if d = 0 then 1 else 2) 3 = fact 3 * largeSchroder 3 ∧
    planeTreeWeightedSum (fun d => if d = 0 then 1 else 2) 3 = largeSchroder 3 := by decide

theorem kernel_fussCatalan_ternary_n3 :
    concreteTreeMultivariateSum (fun d => if d = 0 ∨ d = 3 then 1 else 0) 3 = fact 3 * fussCatalan 3 1 ∧
    planeTreeWeightedSum (fun d => if d = 0 ∨ d = 3 then 1 else 0) 3 = fussCatalan 3 1 := by decide

theorem kernel_forest_ballot_checks :
    concreteForestWeightedSum 2 2 = fact 2 * forestCatalan 2 2 ∧
    concreteForestWeightedSum 2 3 = fact 2 * forestCatalan 2 3 ∧
    concreteForestWeightedSum 3 2 = fact 3 * forestCatalan 3 2 := by decide

end RootedChildFactorial
