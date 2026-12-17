/-
  Formal check of Theorem 6 of the paper
  "Curling sequences over {2,3} forget their start":
  in a curling sequence over {2,3} with an infinite tail, at most three cubes
  with active ends start at any single position (`atMostThree`).
  The same code, followed by the proof of Theorem 10, opens CurlingT1.lean.

  Letters: `true` = 3, `false` = 2. Positions are 0-indexed, so position m of
  the paper is index m - 1 here.
  The only hypotheses used (structure `CD`) are the two consequences (C1), (C2)
  of Lemma 2:
    * past position N, a cube ending at m forces the next letter to be 3;
    * past position N, no 4th power ends at m.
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

end Curling

#print axioms Curling.atMostThree
