# Curling sequences over {2,3} forget their start: Lean 4 files

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25342837.svg)](https://doi.org/10.5281/zenodo.25342837)

Lean 4 formalization accompanying the paper *Curling sequences over {2,3} forget their start* by Danish Mukhi (preprint: [doi:10.5281/zenodo.25343428](https://doi.org/10.5281/zenodo.25343428); PDF: [curling-forget-start.pdf](curling-forget-start.pdf)).

For a finite word *S*, the curling sequence of *S* repeatedly appends the curling number of the current word. The Curling Number Conjecture says that a 1 is always appended eventually. The paper shows the following. If a seed *S* over {2,3} never produces a 1, then only finitely many steps are *reach-backs*, that is, steps *j* with cn(*W_j*) > cn(*T_j*), where *W_j* = *S T_j* and *T_j* is the appended part. The key lemma: at most three cubes that end after the seed begin at any single position. **The conjecture itself remains open.**

## Files

| File | Contents |
|---|---|
| `CurlingT1.lean` | Self-contained. Theorem 6 (`atMostThree`), Theorem 10 (`curling_forgets_start`, and the Boolean form `finitely_many_reach_backs`), Lemma 8(a) (`reachBack_iff`), Remark 11 (`fewDeep`). |
| `Curling11.lean` | Theorem 6 only, proved from the properties (C1) and (C2) of Lemma 2. |

Both files use only the Lean 4 core library: there are no imports and no Mathlib.

## Main statement

```lean
def perN (x : Nat → Nat) (a b p : Nat) : Prop :=
  ∀ i, a ≤ i → i + p ≤ b → x i = x (i + p)

def powSufN (x : Nat → Nat) (e c p : Nat) : Prop :=
  1 ≤ p ∧ c * p ≤ e ∧ perN x (e - c * p) (e - 1) p

structure InfTail (x : Nat → Nat) (n : Nat) : Prop where
  seed : ∀ i, i < n → x i = 2 ∨ x i = 3
  exists_pow : ∀ j, ∃ p, powSufN x (n + j) (x (n + j)) p
  max_pow : ∀ j k p, 1 ≤ p → k * p ≤ n + j → perN x (n + j - k * p) (n + j - 1) p →
    k ≤ x (n + j)
  two_le : ∀ j, 2 ≤ x (n + j)

def tailPowN (x : Nat → Nat) (n j c : Nat) : Prop :=
  ∃ p, 1 ≤ p ∧ c * p ≤ j ∧ perN x (n + j - c * p) (n + j - 1) p

def ReachBackN (x : Nat → Nat) (n j : Nat) : Prop :=
  ¬ tailPowN x n j (x (n + j))

theorem curling_forgets_start {x : Nat → Nat} {n : Nat} (H : InfTail x n) (hn : 1 ≤ n) :
    ∃ B, ∀ j, B < j → ¬ ReachBackN x n j
```

How this matches the paper:

- **The word.** `x` is the infinite word, indexed from 0. The seed is `S = x[0..n-1]`.
- **The hypothesis.** `InfTail x n` says three things:
  - `S` is a word over {2,3};
  - each next letter `x (n+j)` is the curling number of `W_j = x[0..n+j-1]`: `W_j` ends with an `x (n+j)`-th power and with no higher power;
  - that letter is at least 2.

  Together, this is exactly "S has an infinite tail". That the tail stays in {2,3} is proved (`InfTail.letters`), not assumed.
- **Reach-backs.** `tailPowN x n j c` says that `T_j = x[n..n+j-1]` ends with a `c`-th power, that is, cn(`T_j`) ≥ c. So `ReachBackN x n j` is cn(`T_j`) < cn(`W_j`).

The statement concerns a hypothetical counterexample. If the conjecture holds for seeds over {2,3}, then `InfTail x n` is never satisfied and the theorem is vacuous.

## Checking

Install [elan](https://github.com/leanprover/elan). Then run, in this directory:

```
lean CurlingT1.lean
lean Curling11.lean
```

The `lean-toolchain` file selects Lean 4.36.0. Each file checks in a few seconds. The expected output of `lean CurlingT1.lean` is:

```
'Curling.atMostThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curling.fewDeep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curling.T1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curling.finitely_many_reach_backs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curling.curling_forgets_start' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No proof uses `sorry`, `native_decide` or any axiom beyond Lean's standard three.

## Provenance

The proofs were developed with the assistance of an AI system (Claude, Anthropic) and checked with Lean. The paper has not yet been refereed.

## License

MIT. See [LICENSE](LICENSE).
