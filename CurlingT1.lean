/-
  Formal check of the main results of the paper
  "Curling sequences over {2,3} forget their start".

    * `atMostThree`               Theorem 6 (at most three cubes per position)
    * `finitely_many_reach_backs` Theorem 10, in the form of Definition 1
    * `T1`                        Theorem 10, in the form "no late step has depth >= 1"
    * `reachBack_iff`             Lemma 8(a): the two forms agree
    * `fewDeep`                   Remark 11: past the threshold, at most three
                                    steps have depth >= d (all of them cube steps)
    * `curling_forgets_start`     Theorem 10 for words of natural numbers: the
                                    hypothesis is only that the seed is over {2,3}
                                    and no 1 is ever appended (Lemma 2 is proved)

  Letters: `true` = 3, `false` = 2. Positions are 0-indexed, so position m of
  the paper is index m - 1 here.
  Theorem 6 uses only the two consequences (C1), (C2) of Lemma 2, collected in
  `CD`:
    * past position N, a cube ending at m forces the next letter to be 3;
    * past position N, no 4th power ends at m.
  `CurlTail` states the hypothesis of Theorem 10 directly in terms of curling
  numbers, and `CurlTail.toCD` derives `CD` from it.
  Plain Lean 4 core (v4.36.0), no Mathlib. Self-contained: no imports.
-/

namespace Curling

/-- `per w a b p`: the factor `w[a..b]` (inclusive) has period `p`. -/
def per (w : Nat → Bool) (a b p : Nat) : Prop :=
  ∀ i, a ≤ i → i + p ≤ b → w i = w (i + p)

theorem per_mono {w : Nat → Bool} {a b a' b' p : Nat}
    (h : per w a b p) (ha : a ≤ a') (hb : b' ≤ b) : per w a' b' p := by
  intro i hi hip
  exact h i (Nat.le_trans ha hi) (Nat.le_trans hip hb)

/-- The consequences (C1), (C2) of Lemma 2, valid past position `N`. -/
structure CD (w : Nat → Bool) (N : Nat) : Prop where
  cube3 : ∀ m q, N ≤ m → 1 ≤ q → 3 * q ≤ m + 1 →
    per w (m + 1 - 3 * q) m q → w (m + 1) = true
  no4 : ∀ m q, N ≤ m → 1 ≤ q → 4 * q ≤ m + 1 →
    ¬ per w (m + 1 - 4 * q) m q

variable {w : Nat → Bool} {N : Nat}

/-- Lemma 3: `333` never ends at an active position. -/
theorem no333 (H : CD w N) (m : Nat) (hm : N ≤ m) (h2 : 2 ≤ m)
    (a : w (m - 2) = true) (b : w (m - 1) = true) (c : w m = true) : False := by
  have e1 : m - 2 + 1 = m - 1 := by omega
  have e2 : m - 1 + 1 = m := by omega
  have hcube : per w (m + 1 - 3 * 1) m 1 := by
    intro i hi hip
    have : i = m - 2 ∨ i = m - 1 := by omega
    rcases this with h | h
    · subst h; rw [e1, a, b]
    · subst h; rw [e2, b, c]
  have d := H.cube3 m 1 hm (by decide) (by omega) hcube
  apply H.no4 (m + 1) 1 (by omega) (by decide) (by omega)
  intro i hi hip
  have : i = m - 2 ∨ i = m - 1 ∨ i = m := by omega
  rcases this with h | h | h
  · subst h; rw [e1, a, b]
  · subst h; rw [e2, b, c]
  · subst h; rw [c, d]

/-- A period-q factor of length 3q+2 whose first cube ends at an active
    position is impossible: it forces 333 (Lemma 4(a)). -/
theorem lenA (H : CD w N) (a q : Nat) (hq : 1 ≤ q) (hN : N ≤ a + 3 * q - 1)
    (hp : per w a (a + 3 * q + 1) q) : False := by
  have c0 : w (a + 3 * q) = true := by
    have h := H.cube3 (a + 3 * q - 1) q hN hq (by omega)
      (per_mono hp (by omega) (by omega))
    have e : a + 3 * q - 1 + 1 = a + 3 * q := by omega
    rwa [e] at h
  have c1 : w (a + 3 * q + 1) = true :=
    H.cube3 (a + 3 * q) q (by omega) hq (by omega) (per_mono hp (by omega) (by omega))
  have c2 : w (a + 3 * q + 2) = true := by
    have h := H.cube3 (a + 3 * q + 1) q (by omega) hq (by omega)
      (per_mono hp (by omega) (by omega))
    have e : a + 3 * q + 1 + 1 = a + 3 * q + 2 := by omega
    rwa [e] at h
  apply no333 H (a + 3 * q + 2) (by omega) (by omega)
  · have e : a + 3 * q + 2 - 2 = a + 3 * q := by omega
    rw [e]; exact c0
  · have e : a + 3 * q + 2 - 1 = a + 3 * q + 1 := by omega
    rw [e]; exact c1
  · exact c2

/-- A period-q factor `w[a..a+3q]` (length 3q+1) whose first cube ends at an
    active position has `w (a+q-1) = 2` (Lemma 4(b)). -/
theorem lenB (H : CD w N) (a q : Nat) (hq : 1 ≤ q) (hN : N ≤ a + 3 * q - 1)
    (hp : per w a (a + 3 * q) q) : w (a + q - 1) = false := by
  have c0 : w (a + 3 * q) = true := by
    have h := H.cube3 (a + 3 * q - 1) q hN hq (by omega)
      (per_mono hp (by omega) (by omega))
    have e : a + 3 * q - 1 + 1 = a + 3 * q := by omega
    rwa [e] at h
  have c1 : w (a + 3 * q + 1) = true :=
    H.cube3 (a + 3 * q) q (by omega) hq (by omega) (per_mono hp (by omega) (by omega))
  have l1 : w (a + q - 1) = w (a + q - 1 + q) := hp _ (by omega) (by omega)
  have l2 : w (a + q - 1 + q) = w (a + q - 1 + q + q) := hp _ (by omega) (by omega)
  have e3 : a + q - 1 + q + q = a + 3 * q - 1 := by omega
  rw [e3] at l2
  cases hw : w (a + q - 1) with
  | false => rfl
  | true =>
    exfalso
    apply no333 H (a + 3 * q + 1) (by omega) (by omega)
    · have e : a + 3 * q + 1 - 2 = a + 3 * q - 1 := by omega
      rw [e, ← l2, ← l1, hw]
    · have e : a + 3 * q + 1 - 1 = a + 3 * q := by omega
      rw [e]; exact c0
    · exact c1

/-- Lemma 5 (gap): two cubes with periods
    q < q' starting at s, with active ends, satisfy 3q+1 ≤ 2q'. -/
theorem gap (H : CD w N) (s q q' : Nat) (hq : 1 ≤ q) (hqq : q < q')
    (hN : N ≤ s + 3 * q - 1)
    (hc : per w s (s + 3 * q - 1) q) (hc' : per w s (s + 3 * q' - 1) q') :
    3 * q + 1 ≤ 2 * q' := by
  apply Classical.byContradiction
  intro hne
  have hd : per w (s + q) (s + 3 * q - 1) (q' - q) := by
    intro i hi hip
    have a1 : w (i - q) = w (i - q + q) := hc (i - q) (by omega) (by omega)
    have a2 : w (i - q) = w (i - q + q') := hc' (i - q) (by omega) (by omega)
    have e1 : i - q + q = i := by omega
    have e2 : i - q + q' = i + (q' - q) := by omega
    rw [e1] at a1
    rw [e2] at a2
    rw [← a1, a2]
  apply H.no4 (s + 3 * q - 1) (q' - q) hN (by omega) (by omega)
  exact per_mono hd (by omega) (by omega)

/-- Copying inside the period of the larger cube. -/
theorem copy {s q' x : Nat} (hc' : per w s (s + 3 * q' - 1) q')
    (hx : x + 1 ≤ 2 * q') : w (s + q' + x) = w (s + x) := by
  have h := hc' (s + x) (by omega) (by omega)
  have e : s + x + q' = s + q' + x := by omega
  rw [e] at h
  exact h.symm

/-- The shifted copy `w[s+q'-1 .. s+q'+3q-2]` has period q when the roots end
    with the same letter. -/
theorem perF (s q q' : Nat) (hq : 1 ≤ q) (hg : 3 * q + 1 ≤ 2 * q')
    (hc : per w s (s + 3 * q - 1) q) (hc' : per w s (s + 3 * q' - 1) q')
    (heq : w (s + q - 1) = w (s + q' - 1)) :
    per w (s + q' - 1) (s + q' + 3 * q - 2) q := by
  intro i hi hip
  by_cases h0 : i = s + q' - 1
  · subst h0
    have e : s + q' - 1 + q = s + q' + (q - 1) := by omega
    rw [e, copy (x := q - 1) hc' (by omega)]
    have e2 : s + (q - 1) = s + q - 1 := by omega
    rw [e2]
    exact heq.symm
  · obtain ⟨x, rfl⟩ : ∃ x, i = s + q' + x := ⟨i - s - q', by omega⟩
    have e : s + q' + x + q = s + q' + (x + q) := by omega
    rw [e, copy (x := x) hc' (by omega), copy (x := x + q) hc' (by omega)]
    have h := hc (s + x) (by omega) (by omega)
    have e3 : s + x + q = s + (x + q) := by omega
    rw [e3] at h
    exact h

/-- The last letter of the cube equals the last letter of its root. -/
theorem lastLetter (s q : Nat) (hq : 1 ≤ q) (hc : per w s (s + 3 * q - 1) q) :
    w (s + q - 1) = w (s + (3 * q - 1)) := by
  have l1 : w (s + q - 1) = w (s + q - 1 + q) := hc _ (by omega) (by omega)
  have l2 : w (s + q - 1 + q) = w (s + q - 1 + q + q) := hc _ (by omega) (by omega)
  have e5 : s + q - 1 + q + q = s + (3 * q - 1) := by omega
  rw [e5] at l2
  rw [l1, l2]

/-- Step 1 of the proof of Theorem 6. -/
theorem step1 (H : CD w N) (s q q' : Nat) (hq : 1 ≤ q) (hqq : q < q')
    (hN : N ≤ s + 3 * q - 1)
    (hc : per w s (s + 3 * q - 1) q) (hc' : per w s (s + 3 * q' - 1) q')
    (heq : w (s + q - 1) = w (s + q' - 1)) : w (s + q - 1) = true := by
  have hg := gap H s q q' hq hqq hN hc hc'
  have hF := perF s q q' hq hg hc hc' heq
  have hm := H.cube3 (s + q' + 3 * q - 2) q (by omega) hq (by omega)
    (per_mono hF (by omega) (by omega))
  have e4 : s + q' + 3 * q - 2 + 1 = s + q' + (3 * q - 1) := by omega
  rw [e4, copy (x := 3 * q - 1) hc' (by omega)] at hm
  rw [lastLetter s q hq hc]
  exact hm

/-- Step 2 of the proof of Theorem 6. -/
theorem step2 (H : CD w N) (s q q' : Nat) (hq : 1 ≤ q) (hqq : q < q')
    (hN : N ≤ s + 3 * q - 1)
    (hc : per w s (s + 3 * q - 1) q) (hc' : per w s (s + 3 * q' - 1) q')
    (h1 : w (s + q - 1) = true) (h2 : w (s + q' - 1) = true) :
    w (s + q - 2) = false ∧ w (s + q' - 2) = true := by
  have hg := gap H s q q' hq hqq hN hc hc'
  -- q ≥ 2: otherwise the cube is 333
  have hq2 : 2 ≤ q := by
    apply Classical.byContradiction
    intro hn
    have q1 : q = 1 := by omega
    subst q1
    have a0 : w s = true := by
      have e : s + 1 - 1 = s := by omega
      rw [e] at h1; exact h1
    have a1 : w (s + 1) = true := by rw [← hc s (by omega) (by omega)]; exact a0
    have a2 : w (s + 2) = true := by
      have h := hc (s + 1) (by omega) (by omega)
      rw [← h]; exact a1
    apply no333 H (s + 2) (by omega) (by omega)
    · have e : s + 2 - 2 = s := by omega
      rw [e]; exact a0
    · have e : s + 2 - 1 = s + 1 := by omega
      rw [e]; exact a1
    · exact a2
  have heq : w (s + q - 1) = w (s + q' - 1) := by rw [h1, h2]
  have hF := perF s q q' hq hg hc hc' heq
  -- extend the period to w[s+q'-1 .. s+q'+3q-1] (length 3q+1)
  have hF' : per w (s + q' - 1) (s + q' + 3 * q - 1) q := by
    intro i hi hip
    by_cases hlt : i + q ≤ s + q' + 3 * q - 2
    · exact hF i hi hlt
    · have hi' : i = s + q' + (2 * q - 1) := by omega
      subst hi'
      have e : s + q' + (2 * q - 1) + q = s + q' + (3 * q - 1) := by omega
      rw [e, copy (x := 2 * q - 1) hc' (by omega), copy (x := 3 * q - 1) hc' (by omega)]
      have h := hc (s + (2 * q - 1)) (by omega) (by omega)
      have e2 : s + (2 * q - 1) + q = s + (3 * q - 1) := by omega
      rw [e2] at h
      exact h
  -- Lemma 4(b): the q-th letter of this run is 2
  have hb := lenB H (s + q' - 1) q hq (by omega) (per_mono hF' (by omega) (by omega))
  have e5 : s + q' - 1 + q - 1 = s + q' + (q - 2) := by omega
  rw [e5, copy (x := q - 2) hc' (by omega)] at hb
  have e6 : s + (q - 2) = s + q - 2 := by omega
  rw [e6] at hb
  refine ⟨hb, ?_⟩
  -- left-maximality: the run cannot extend one more letter to the left
  cases hl : w (s + q' - 2) with
  | true => rfl
  | false =>
    exfalso
    have hext : per w (s + q' - 2) (s + q' + 3 * q - 1) q := by
      intro i hi hip
      by_cases h0 : i = s + q' - 2
      · subst h0
        have e : s + q' - 2 + q = s + q' + (q - 2) := by omega
        rw [e, copy (x := q - 2) hc' (by omega), hl]
        have e7 : s + (q - 2) = s + q - 2 := by omega
        rw [e7, hb]
      · exact hF' i (by omega) hip
    exact lenA H (s + q' - 2) q hq (by omega) (per_mono hext (by omega) (by omega))

/-- Theorem 6: no four cubes with active ends start at the same position. -/
theorem atMostThree (H : CD w N) (s q1 q2 q3 q4 : Nat)
    (h1 : 1 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hN : N ≤ s + 3 * q1 - 1)
    (c1 : per w s (s + 3 * q1 - 1) q1) (c2 : per w s (s + 3 * q2 - 1) q2)
    (c3 : per w s (s + 3 * q3 - 1) q3) (c4 : per w s (s + 3 * q4 - 1) q4) :
    False := by
  have hN2 : N ≤ s + 3 * q2 - 1 := by omega
  have hN3 : N ≤ s + 3 * q3 - 1 := by omega
  -- Step 1 for all pairs
  have p12 := step1 H s q1 q2 h1 h12 hN c1 c2
  have p13 := step1 H s q1 q3 h1 (by omega) hN c1 c3
  have p14 := step1 H s q1 q4 h1 (by omega) hN c1 c4
  have p23 := step1 H s q2 q3 (by omega) h23 hN2 c2 c3
  have p24 := step1 H s q2 q4 (by omega) (by omega) hN2 c2 c4
  have p34 := step1 H s q3 q4 (by omega) h34 hN3 c3 c4
  -- Step 2 for all pairs
  have t12 := step2 H s q1 q2 h1 h12 hN c1 c2
  have t13 := step2 H s q1 q3 h1 (by omega) hN c1 c3
  have t14 := step2 H s q1 q4 h1 (by omega) hN c1 c4
  have t23 := step2 H s q2 q3 (by omega) h23 hN2 c2 c3
  have t24 := step2 H s q2 q4 (by omega) (by omega) hN2 c2 c4
  have t34 := step2 H s q3 q4 (by omega) h34 hN3 c3 c4
  -- finite case analysis on the four last letters
  cases b1 : w (s + q1 - 1) <;> cases b2 : w (s + q2 - 1) <;>
    cases b3 : w (s + q3 - 1) <;> cases b4 : w (s + q4 - 1) <;>
    simp_all


/-! ## Theorem 10: only finitely many reach-backs -/

/-- Letter value: `true` = 3, `false` = 2. -/
def val (b : Bool) : Nat := if b then 3 else 2

theorem val_false : val false = 2 := rfl
theorem val_true : val true = 3 := rfl
theorem two_le_val (b : Bool) : 2 ≤ val b := by cases b <;> decide
theorem val_le_three (b : Bool) : val b ≤ 3 := by cases b <;> decide

/-- `powSuf w e c p`: the prefix `w[0..e-1]` (length `e`) ends with a `c`-th power
    of period `p`, i.e. with a factor of length exactly `c * p` and period `p`. -/
def powSuf (w : Nat → Bool) (e c p : Nat) : Prop :=
  1 ≤ p ∧ c * p ≤ e ∧ per w (e - c * p) (e - 1) p

/-- `CurlTail w n`: the start is `S = w[0..n-1]` (length `n`), and for every step
    `j ≥ 0` the curling number of `W_j = w[0..n+j-1]` equals the next letter
    `w (n+j)`, which is 2 or 3: `W_j` ends with a `val (w (n+j))`-th power
    (`exists_pow`) and with no higher power (`max_pow`). This is exactly
    "S is a word over {2,3} with an infinite tail". -/
structure CurlTail (w : Nat → Bool) (n : Nat) : Prop where
  exists_pow : ∀ j, ∃ p, powSuf w (n + j) (val (w (n + j))) p
  max_pow : ∀ j k p, 1 ≤ p → k * p ≤ n + j → per w (n + j - k * p) (n + j - 1) p →
    k ≤ val (w (n + j))

/-- Lemma 2: an infinite tail over {2,3} satisfies (C1) and (C2). -/
theorem CurlTail.toCD {n : Nat} (H : CurlTail w n) (hn : 1 ≤ n) : CD w (n - 1) where
  cube3 := by
    intro m q hm hq h3 hp
    have hj : n + (m + 1 - n) = m + 1 := by omega
    have hp' : per w (n + (m + 1 - n) - 3 * q) (n + (m + 1 - n) - 1) q := by
      rw [hj]
      have e : m + 1 - 1 = m := by omega
      rw [e]
      exact hp
    have h := H.max_pow (m + 1 - n) 3 q hq (by omega) hp'
    rw [hj] at h
    cases hw : w (m + 1) with
    | true => rfl
    | false => rw [hw, val_false] at h; omega
  no4 := by
    intro m q hm hq h4 hp
    have hj : n + (m + 1 - n) = m + 1 := by omega
    have hp' : per w (n + (m + 1 - n) - 4 * q) (n + (m + 1 - n) - 1) q := by
      rw [hj]
      have e : m + 1 - 1 = m := by omega
      rw [e]
      exact hp
    have h := H.max_pow (m + 1 - n) 4 q hq (by omega) hp'
    have := val_le_three (w (n + (m + 1 - n)))
    omega

/-- `tailPow w n j c`: the generated part `T_j = w[n..n+j-1]` ends with a
    `c`-th power, i.e. `cn(T_j) ≥ c`. -/
def tailPow (w : Nat → Bool) (n j c : Nat) : Prop :=
  ∃ p, 1 ≤ p ∧ c * p ≤ j ∧ per w (n + j - c * p) (n + j - 1) p

/-- Definition 1: step `j` is a reach-back if `cn(T_j) < cn(W_j)`. Under
    `CurlTail`, `cn(W_j) = val (w (n+j))`, so this says that `T_j` does not
    end with a `cn(W_j)`-th power. -/
def ReachBack (w : Nat → Bool) (n j : Nat) : Prop :=
  ¬ tailPow w n j (val (w (n + j)))

/-- Definition 7: `RB w n j d` says that step `j` has depth ≥ `d`, i.e. every
    `cn(W_j)`-th power suffix of `W_j` has length ≥ `j + d`. -/
def RB (w : Nat → Bool) (n j d : Nat) : Prop :=
  ∀ p, powSuf w (n + j) (val (w (n + j))) p → j + d ≤ val (w (n + j)) * p

theorem RB_mono {n j d d' : Nat} (h : RB w n j d') (hd : d ≤ d') : RB w n j d := by
  intro p hp
  have := h p hp
  omega

/-- Lemma 8(a): a reach-back is exactly a step of depth ≥ 1. -/
theorem reachBack_iff {n j : Nat} : ReachBack w n j ↔ RB w n j 1 := by
  unfold ReachBack tailPow
  constructor
  · intro h p hp
    obtain ⟨hp1, _, hp3⟩ := hp
    apply Classical.byContradiction
    intro hlt
    exact h ⟨p, hp1, by omega, hp3⟩
  · intro h hex
    obtain ⟨p, hp1, hp2, hp3⟩ := hex
    have := h p ⟨hp1, by omega, hp3⟩
    omega

/-- Lemma 8(b): no step has depth ≥ n + 1. -/
theorem not_RB_top {n : Nat} (H : CurlTail w n) (j : Nat) : ¬ RB w n j (n + 1) := by
  intro h
  obtain ⟨p, hp⟩ := H.exists_pow j
  have h1 := h p hp
  have h2 := hp.2.1
  omega

/-- If the depth is ≥ d but not ≥ d+1, some cn-th power suffix has length
    exactly j + d. -/
theorem exact_len {n j d : Nat} (h : RB w n j d) (h' : ¬ RB w n j (d + 1)) :
    ∃ p, powSuf w (n + j) (val (w (n + j))) p ∧ val (w (n + j)) * p = j + d := by
  apply Classical.byContradiction
  intro hno
  apply h'
  intro p hp
  have h1 := h p hp
  apply Classical.byContradiction
  intro hlt
  apply hno
  exact ⟨p, hp, by omega⟩

/-- Lemma 9 (square reach-backs): if `j > d` is a reach-back with
    `cn(W_j) = 2` at which a square of length `2p = j + d` ends, then step
    `p - d` has depth ≥ d + 1. -/
theorem parent {n : Nat} (j d p : Nat) (hdj : d < j)
    (hv : w (n + j) = false) (hrb : RB w n j 1)
    (hsq : powSuf w (n + j) 2 p) (hlen : 2 * p = j + d) :
    RB w n (p - d) (d + 1) := by
  intro p' hp'
  obtain ⟨hp'1, hp'2, hp'3⟩ := hp'
  obtain ⟨hp1, hp2, hp3⟩ := hsq
  have hc2 := two_le_val (w (n + (p - d)))
  have h2p : 2 * p' ≤ val (w (n + (p - d))) * p' := Nat.mul_le_mul_right p' hc2
  apply Classical.byContradiction
  intro hlt
  -- a square of period p' ends at n + (p-d) - 1, of length 2p' ≤ p
  have hsm : per w (n + (p - d) - 2 * p') (n + (p - d) - 1) p' := by
    apply per_mono hp'3
    · omega
    · omega
  -- copy it p positions later: a square suffix of W_j of length 2p' ≤ j
  have hcopy : per w (n + j - 2 * p') (n + j - 1) p' := by
    intro i hi hip
    have a1 : w (i - p) = w (i - p + p) := hp3 (i - p) (by omega) (by omega)
    have a2 : w (i + p' - p) = w (i + p' - p + p) := hp3 (i + p' - p) (by omega) (by omega)
    have a3 : w (i - p) = w (i - p + p') := hsm (i - p) (by omega) (by omega)
    have e1 : i - p + p = i := by omega
    have e2 : i + p' - p + p = i + p' := by omega
    have e3 : i - p + p' = i + p' - p := by omega
    rw [e1] at a1
    rw [e2] at a2
    rw [e3] at a3
    rw [← a1, a3, a2]
  have hps : powSuf w (n + j) (val (w (n + j))) p' := by
    rw [hv, val_false]
    exact ⟨hp'1, by omega, hcopy⟩
  have := hrb p' hps
  rw [hv, val_false] at this
  omega

/-- Proof of Theorem 10, main step: once no step past `B` has depth ≥ d+1,
    every step past `2B + 3n + 3` of depth ≥ d is a cube step (letter 3), and its
    cube begins at the fixed index `n - d` (position `n - d + 1` of the paper). -/
theorem deep_cube {n : Nat} (d B j : Nat) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hB : ∀ i, B < i → ¬ RB w n i (d + 1)) (hj : 2 * B + 3 * n + 3 < j)
    (hr : RB w n j d) :
    w (n + j) = true ∧ ∃ p, 3 * p = j + d ∧ 1 ≤ p ∧ per w (n - d) (n + j - 1) p := by
  have hnot : ¬ RB w n j (d + 1) := hB j (by omega)
  obtain ⟨p, hp, hlen⟩ := exact_len hr hnot
  cases hv : w (n + j) with
  | false =>
    exfalso
    rw [hv, val_false] at hlen
    have hp2 : powSuf w (n + j) 2 p := by
      rw [hv, val_false] at hp
      exact hp
    have hpar := parent (n := n) j d p (by omega) hv (RB_mono hr hd1) hp2 hlen
    exact hB (p - d) (by omega) hpar
  | true =>
    refine ⟨rfl, ?_⟩
    rw [hv, val_true] at hlen
    rw [hv, val_true] at hp
    obtain ⟨hp1, _, hp3⟩ := hp
    refine ⟨p, hlen, hp1, ?_⟩
    have e : n + j - 3 * p = n - d := by omega
    rw [e] at hp3
    exact hp3

/-- Remark 11: once no step past `B` has depth ≥ d+1, at most three steps past
    `2B + 3n + 3` have depth ≥ d (and by `deep_cube` each is a cube step). -/
theorem fewDeep {n : Nat} (H : CurlTail w n) (hn : 1 ≤ n) (d B : Nat)
    (hd1 : 1 ≤ d) (hdn : d ≤ n) (hB : ∀ i, B < i → ¬ RB w n i (d + 1))
    (j1 j2 j3 j4 : Nat) (h1 : 2 * B + 3 * n + 3 < j1)
    (h12 : j1 < j2) (h23 : j2 < j3) (h34 : j3 < j4)
    (r1 : RB w n j1 d) (r2 : RB w n j2 d) (r3 : RB w n j3 d) (r4 : RB w n j4 d) :
    False := by
  have HC := H.toCD hn
  obtain ⟨_, p1, e1, q1, c1⟩ := deep_cube d B j1 hd1 hdn hB h1 r1
  obtain ⟨_, p2, e2, _, c2⟩ := deep_cube d B j2 hd1 hdn hB (by omega) r2
  obtain ⟨_, p3, e3, _, c3⟩ := deep_cube d B j3 hd1 hdn hB (by omega) r3
  obtain ⟨_, p4, e4, _, c4⟩ := deep_cube d B j4 hd1 hdn hB (by omega) r4
  have s1 : n - d + 3 * p1 - 1 = n + j1 - 1 := by omega
  have s2 : n - d + 3 * p2 - 1 = n + j2 - 1 := by omega
  have s3 : n - d + 3 * p3 - 1 = n + j3 - 1 := by omega
  have s4 : n - d + 3 * p4 - 1 = n + j4 - 1 := by omega
  apply atMostThree HC (n - d) p1 p2 p3 p4 q1
    (by omega) (by omega) (by omega) (by omega)
  · rw [s1]; exact c1
  · rw [s2]; exact c2
  · rw [s3]; exact c3
  · rw [s4]; exact c4

/-- Theorem 10 (depth form): past some step, no step has depth ≥ 1. -/
theorem T1 {n : Nat} (H : CurlTail w n) (hn : 1 ≤ n) :
    ∃ B, ∀ j, B < j → ¬ RB w n j 1 := by
  -- downward induction on the depth: P(n+1), P(n), ..., P(1)
  have down : ∀ k, k ≤ n → ∃ B, ∀ j, B < j → ¬ RB w n j (n + 1 - k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun j _ => ?_⟩
      have e : n + 1 - 0 = n + 1 := by omega
      rw [e]
      exact not_RB_top H j
    | succ k ih =>
      intro hk
      obtain ⟨B1, hB1⟩ := ih (by omega)
      have hd1 : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
      have hB : ∀ i, B1 < i → ¬ RB w n i (n + 1 - (k + 1) + 1) := by
        intro i hi
        rw [hd1]
        exact hB1 i hi
      apply Classical.byContradiction
      intro hfin
      have inf : ∀ B, ∃ j, B < j ∧ RB w n j (n + 1 - (k + 1)) := by
        intro B
        apply Classical.byContradiction
        intro hno
        apply hfin
        exact ⟨B, fun j hj hr => hno ⟨j, hj, hr⟩⟩
      obtain ⟨j1, hj1, r1⟩ := inf (2 * B1 + 3 * n + 3)
      obtain ⟨j2, hj2, r2⟩ := inf j1
      obtain ⟨j3, hj3, r3⟩ := inf j2
      obtain ⟨j4, hj4, r4⟩ := inf j3
      exact fewDeep H hn (n + 1 - (k + 1)) B1 (by omega) (by omega) hB
        j1 j2 j3 j4 hj1 hj2 hj3 hj4 r1 r2 r3 r4
  obtain ⟨B, hB⟩ := down n (Nat.le_refl n)
  refine ⟨B, fun j hj => ?_⟩
  have h := hB j hj
  have e : n + 1 - n = 1 := by omega
  rw [e] at h
  exact h

/-- Theorem 10: a word over {2,3} with an infinite tail has only finitely many
    reach-backs (Definition 1: `cn(T_j) < cn(W_j)`). -/
theorem finitely_many_reach_backs {n : Nat} (H : CurlTail w n) (hn : 1 ≤ n) :
    ∃ B, ∀ j, B < j → ¬ ReachBack w n j := by
  obtain ⟨B, hB⟩ := T1 H hn
  exact ⟨B, fun j hj h => hB j hj (reachBack_iff.mp h)⟩


/-! ## Theorem 10 for words of natural numbers

`CurlTail` encodes the letters 2, 3 as `false`, `true`, so it assumes that the
tail stays in {2,3}. Here the letters are natural numbers: the hypothesis
`InfTail` asks only that the seed be a word over {2,3} and that every appended
curling number be at least 2 (an infinite tail). The first claim of Lemma 2,
that the tail stays in {2,3}, is proved (`InfTail.letters`). -/

/-- `perN x a b p`: the factor `x[a..b]` (inclusive) has period `p`. -/
def perN (x : Nat → Nat) (a b p : Nat) : Prop :=
  ∀ i, a ≤ i → i + p ≤ b → x i = x (i + p)

/-- `powSufN x e c p`: the prefix `x[0..e-1]` ends with a `c`-th power of
    period `p` (a factor of length exactly `c * p` with period `p`). -/
def powSufN (x : Nat → Nat) (e c p : Nat) : Prop :=
  1 ≤ p ∧ c * p ≤ e ∧ perN x (e - c * p) (e - 1) p

/-- `InfTail x n`: the seed `S = x[0..n-1]` is a word over {2,3}; for every step
    `j ≥ 0` the next letter `x (n+j)` is the curling number of
    `W_j = x[0..n+j-1]` (it ends with an `x (n+j)`-th power and with no higher
    power); and this curling number is at least 2. This is exactly
    "S is a word over {2,3} with an infinite tail". -/
structure InfTail (x : Nat → Nat) (n : Nat) : Prop where
  seed : ∀ i, i < n → x i = 2 ∨ x i = 3
  exists_pow : ∀ j, ∃ p, powSufN x (n + j) (x (n + j)) p
  max_pow : ∀ j k p, 1 ≤ p → k * p ≤ n + j → perN x (n + j - k * p) (n + j - 1) p →
    k ≤ x (n + j)
  two_le : ∀ j, 2 ≤ x (n + j)

/-- `tailPowN x n j c`: `T_j = x[n..n+j-1]` ends with a `c`-th power, i.e.
    `cn(T_j) ≥ c`. -/
def tailPowN (x : Nat → Nat) (n j c : Nat) : Prop :=
  ∃ p, 1 ≤ p ∧ c * p ≤ j ∧ perN x (n + j - c * p) (n + j - 1) p

/-- Definition 1: step `j` is a reach-back if `cn(T_j) < cn(W_j) = x (n+j)`. -/
def ReachBackN (x : Nat → Nat) (n j : Nat) : Prop :=
  ¬ tailPowN x n j (x (n + j))

/-- Lemma 2, first claim: every letter of an infinite tail over {2,3} is 2 or 3.
    (Each appended letter equals an earlier one, since the next word ends in a
    square.) -/
theorem InfTail.letters {x : Nat → Nat} {n : Nat} (H : InfTail x n) :
    ∀ i, x i = 2 ∨ x i = 3 := by
  have key : ∀ N i, i < N → x i = 2 ∨ x i = 3 := by
    intro N
    induction N with
    | zero => intro i hi; omega
    | succ N ih =>
      intro i hi
      by_cases hiN : i < N
      · exact ih i hiN
      · by_cases hin : i < n
        · exact H.seed i hin
        · obtain ⟨p, hp1, hp2, hp3⟩ := H.exists_pow (i - n + 1)
          have hc := H.two_le (i - n + 1)
          have h2p : 2 * p ≤ x (n + (i - n + 1)) * p := Nat.mul_le_mul_right p hc
          have e := hp3 (i - p) (by omega) (by omega)
          have e2 : i - p + p = i := by omega
          rw [e2] at e
          rw [← e]
          exact ih (i - p) (by omega)
  exact fun i => key (i + 1) i (by omega)

/-- The word over {2,3} as a Boolean word: `true` = 3. -/
def boolWord (x : Nat → Nat) : Nat → Bool := fun i => decide (x i = 3)

theorem boolWord_val {x : Nat → Nat} (hx : ∀ i, x i = 2 ∨ x i = 3) (i : Nat) :
    val (boolWord x i) = x i := by
  unfold boolWord
  rcases hx i with h | h <;> rw [h] <;> decide

theorem eq_iff_decide {a b : Nat} (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) :
    a = b ↔ decide (a = 3) = decide (b = 3) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem per_iff {x : Nat → Nat} (hx : ∀ i, x i = 2 ∨ x i = 3) (a b p : Nat) :
    perN x a b p ↔ per (boolWord x) a b p := by
  constructor
  · intro h i h1 h2
    exact (eq_iff_decide (hx i) (hx (i + p))).mp (h i h1 h2)
  · intro h i h1 h2
    exact (eq_iff_decide (hx i) (hx (i + p))).mpr (h i h1 h2)

/-- An infinite tail over the natural numbers gives `CurlTail` for its
    Boolean coding. -/
theorem InfTail.toCurlTail {x : Nat → Nat} {n : Nat} (H : InfTail x n) :
    CurlTail (boolWord x) n := by
  have hx := H.letters
  constructor
  · intro j
    obtain ⟨p, hp1, hp2, hp3⟩ := H.exists_pow j
    refine ⟨p, hp1, ?_, ?_⟩
    · rw [boolWord_val hx]; exact hp2
    · rw [boolWord_val hx]; exact (per_iff hx _ _ _).mp hp3
  · intro j k p hp hk hper
    rw [boolWord_val hx]
    exact H.max_pow j k p hp hk ((per_iff hx _ _ _).mpr hper)

/-- Theorem 10: a word over {2,3} with an infinite tail has only finitely many
    reach-backs. Letters are natural numbers; Lemma 2 is proved, not assumed. -/
theorem curling_forgets_start {x : Nat → Nat} {n : Nat} (H : InfTail x n) (hn : 1 ≤ n) :
    ∃ B, ∀ j, B < j → ¬ ReachBackN x n j := by
  have hx := H.letters
  obtain ⟨B, hB⟩ := finitely_many_reach_backs H.toCurlTail hn
  refine ⟨B, fun j hj hr => hB j hj ?_⟩
  show ¬ tailPow (boolWord x) n j (val (boolWord x (n + j)))
  intro ht
  obtain ⟨p, hp1, hp2, hp3⟩ := ht
  rw [boolWord_val hx] at hp2 hp3
  exact hr ⟨p, hp1, hp2, (per_iff hx _ _ _).mpr hp3⟩

end Curling

#print axioms Curling.atMostThree
#print axioms Curling.fewDeep
#print axioms Curling.T1
#print axioms Curling.finitely_many_reach_backs
#print axioms Curling.curling_forgets_start
