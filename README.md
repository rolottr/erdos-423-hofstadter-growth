# Partial Results for Erdős Problem #423 (Hofstadter Consecutive-Sum Sequence)

[![verify](https://github.com/rolottr/erdos-423-hofstadter-growth/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/rolottr/erdos-423-hofstadter-growth/actions/workflows/verify.yml)

**Status: PARTIAL RESULT (Lean 4 kernel-verified). Erdős Problem #423 remains open.**
This repository does **not** solve Erdős Problem #423 (`a_n = n + o(n)` remains unresolved), and makes **no priority claim** over stronger manuscript growth exponents due to Chang, Davis & Codex, and Koch (see [Prior Work and Attribution](#prior-work-and-attribution)).

---

## Problem Statement

[Erdős Problem #423](https://www.erdosproblems.com/423) ([Er77c, p. 71], [ErGr80, p. 83]; OEIS [A005243](https://oeis.org/A005243)) asks for the asymptotic behaviour of Hofstadter's consecutive-sum sequence:

> Let $a_1 = 1$, $a_2 = 2$, and for $k \ge 3$ choose $a_k$ to be the least integer $> a_{k-1}$ which is the sum of at least two consecutive earlier terms $a_i + a_{i+1} + \cdots + a_j$ ($1 \le i < j \le k - 1$). It is conjectured that $a_n = n + o(n)$.

The definitions `Erdos423.IsConsecutiveBlockSum` and `Erdos423.IsHofstadterSeq` and the initial monotonicity lemmas in [`Hofstadter/Core.lean`](Hofstadter/Core.lean) match Google DeepMind's [`FormalConjectures/ErdosProblems/423.lean`](https://github.com/google-deepmind/formal-conjectures/blob/396d968fe715ffe591a5a9f56aee64d9e98fbf2f/FormalConjectures/ErdosProblems/423.lean) (commit `396d968fe715ffe591a5a9f56aee64d9e98fbf2f`, Apache-2.0) verbatim, using the one-based predicate convention (leaving `a 0` unconstrained). The open conjecture is included in [`Hofstadter.lean`](Hofstadter.lean) solely as the unproved proposition `Erdos423.DensityTarget` for statement comparison.

---

## What Is Formally Verified Here

All 12 Lean 4 modules (1,375 lines total, pinned to Lean `v4.34.1` and Mathlib `v4.34.1`) compile cleanly with **zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero `set_option` overrides**, pass full kernel replay via `leanchecker`, and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Non-Vacuity & Consecutive-Sum Closure
- `Erdos423.nonvacuous` ([`Hofstadter/Witnesses.lean`](Hofstadter/Witnesses.lean)): constructs an explicit witness via strong recursion and proves `∃ a : ℕ → ℕ, IsHofstadterSeq a`.
- `Erdos423.IsHofstadterSeq.occurs` ([`Hofstadter/Core.lean`](Hofstadter/Core.lean)): every positive prefix-sum difference `P a j - P a i` (`i < j`) occurs as `a n` for some `n ≥ 1`.

### 2. Unconditional Growth Bound $a_n = O(n^{7/5})$
- `Erdos423.IsHofstadterSeq.local_power` ([`Hofstadter/Growth.lean`](Hofstadter/Growth.lean)): for every Hofstadter sequence `a`, there exists `C > 0` such that `x ≥ C * n^7` implies at least `n^5` terms of `a` lie in `[x/4, x]`.
- `Erdos423.IsHofstadterSeq.growth_nat` ([`Hofstadter/Growth.lean`](Hofstadter/Growth.lean)): `∃ B : ℕ, ∀ n ≥ 1, a n ^ 5 ≤ B * n ^ 7`.
- `Erdos423.growth_seven_fifths` ([`Hofstadter/Power.lean`](Hofstadter/Power.lean)):
  ```lean
  theorem growth_seven_fifths :
      ∀ a : ℕ → ℕ, IsHofstadterSeq a →
        (fun n => (a n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((7 : ℝ) / 5))
  ```
- `Erdos423.exponent_lt_sqrt_two` ([`Hofstadter/Power.lean`](Hofstadter/Power.lean)): `(7 : ℝ) / 5 < Real.sqrt 2`.

This growth bound is proved **completely unconditionally in Lean**, with no external growth starter or convex-moment hypotheses.

### 3. Forward Distance and Gap Exponent $49/144$
- `Erdos423.IsHofstadterSeq.prefix_step` ([`Hofstadter/Gaps.lean`](Hofstadter/Gaps.lean)): `∃ B, ∀ i x, 1 ≤ x → P a i ≤ x → a (i + 1) ^ 12 ≤ B * x ^ 7`.
- `Erdos423.IsHofstadterSeq.forward` ([`Hofstadter/Gaps.lean`](Hofstadter/Gaps.lean)): for every `x ≥ 1`, there exists `n ≥ 1` with `x < a n` and `(a n - x) ^ 144 ≤ K * x ^ 49`.
- `Erdos423.IsHofstadterSeq.gaps` ([`Hofstadter/Gaps.lean`](Hofstadter/Gaps.lean)):
  ```lean
  theorem gaps : ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
      (a (n + 1) - a n) ^ 144 ≤ K * (a n) ^ 49
  ```

### 4. Periodic Closure Counterexamples & Tail Escape
- `Hofstadter.image_iff` and `Hofstadter.dyadicCounterexample` ([`Hofstadter/Periodic.lean`](Hofstadter/Periodic.lean)): for every $s \ge 2$ with $s + 1 = 2^k$, the strictly increasing sequence $b_s(n) = n + \lfloor (n + s)/(2s + 1) \rfloor$ omits precisely the residue class $2^k \pmod{2^{k+1}}$, starts $b_s(1) = 1$, $b_s(2) = 2$, is closed under all consecutive block sums, and has linear excess ($\neg ((b_s(n) - n) = o(n))$). This formally separates consecutive-sum closure alone from the conjectured asymptotic $a_n = n + o(n)$.
- `Erdos423.Escape.obstruction_in_interval`, `Erdos423.Escape.no_tail`, and `Erdos423.Escape.greedy_no_tail` ([`Hofstadter/Escape.lean`](Hofstadter/Escape.lean)): for $b_3$ (omitting $4 \pmod 8$), the recurrence $u_0 = 0, u_{k+1} = 64 u_k + 9$ satisfies $7 u_k + 1 = (8^k)^2$, forcing every positive $u_k$ to lie in $(X, 64X + 9]$ with no nontrivial consecutive block sum in $b_3$. Consequently, **no** sequence satisfying eventual consecutive-block-sum representability (`∀ k ≥ B, IsConsecutiveBlockSum a k (a k)`) — and in particular no Hofstadter sequence (`greedy_no_tail`) — can eventually agree with a shifted tail of $b_3$.

---

## Proof Architecture

| Module | Role |
| --- | --- |
| `Hofstadter/Core.lean` | Upstream `IsConsecutiveBlockSum` / `IsHofstadterSeq` definitions, prefix sums `P`, dyadic window `D`, closure (`occurs`), and mass bound (`mass`). |
| `Hofstadter/Witnesses.lean` | Strong-recursion construction of a Hofstadter sequence (`nonvacuous`). |
| `Hofstadter/Moves.lean` | Short-move collision bound (`move_count`) for curved prefix sequences (after Koch). |
| `Hofstadter/Count.lean` | Two-block difference counting (`many`): retains at least $JM/2$ distinct terms in $[x/4, x]$. |
| `Hofstadter/Window.lean` | Initial prefix-cut starter (`starter`) and discrete square-weighted telescoping suffix selection (`high_window`), avoiding harmonic/logarithmic losses. |
| `Hofstadter/Scales.lean` | Explicit integer-exponent inequalities for $N^{216} \le n < (N+1)^{216}$ ($N \ge 2^{1080}$), lag cap $K = N^{204}$, and bucket scale $t = N^{205}$. |
| `Hofstadter/Growth.lean` | Strong induction establishing `local_power` and `growth_nat` ($a_n^5 \le B n^7$). |
| `Hofstadter/Power.lean` | Conversion to real `Asymptotics.IsBigO` (`growth_seven_fifths`) and `7/5 < √2`. |
| `Hofstadter/Gaps.lean` | Double prefix-sum cut yielding `prefix_step` ($7/12$), `forward`, and `gaps` ($(7/12)^2 = 49/144$). |
| `Hofstadter/Periodic.lean` | Infinite dyadic family of periodic consecutive-sum-closed counterexamples (`dyadicCounterexample`). |
| `Hofstadter/Escape.lean` | Phase-square Diophantine obstruction excluding eventual agreement with the $4 \pmod 8$ deletion (`no_tail`, `greedy_no_tail`). |
| `Hofstadter.lean` | Root import and unproved `DensityTarget` proposition for statement comparison. |

---

## Prior Work and Attribution

The local-density / two-block counting approach formalized here builds on the following prior work:

- **Paul Erdős** ([Er77c, p. 71]) and **Paul Erdős & Ronald Graham** ([ErGr80, p. 83]): posed the problem (attributed to Douglas Hofstadter; OEIS [A005243](https://oeis.org/A005243)).
- **Matthew Bolan** ([*Hofstader–Ulam Sequence*](https://github.com/mjtb49/HofstaderUlam/blob/main/HofstaderUlamSequence.pdf)) and **Quanyu Tang** ([arXiv:2603.09939](https://arxiv.org/abs/2603.09939); *J. Integer Seq.* 29 (2026), 26.6.1): proved independently that $a_n - n$ is nondecreasing and unbounded (so infinitely many integers are omitted), and Tang proved $a_n = n + \Omega(\log \log n)$ and $a_n \ll_\varepsilon n^{4175/2506 + \varepsilon}$.
- **Nat Sothanaphan** ([Zenodo 19021757](https://zenodo.org/records/19021757)): combined Tang's Theorem 6 with Cushman's convex difference-set bound ([arXiv:2512.13849](https://arxiv.org/abs/2512.13849)) to obtain $a_n \ll_\varepsilon n^{688/413 + \varepsilon}$.
- **Gerard Chang** ([aiXiv:2612.06504](https://aixiv.online/abs/2612.06504); [`yulalabalzlol/hofstadter423-local-density`](https://github.com/yulalabalzlol/hofstadter423-local-density)): introduced the local-density bootstrap giving $a_n \ll_\varepsilon n^{\sqrt{2} + \varepsilon}$ in v1 (with a Lean check assuming Tang's Theorem 6 externally) and $a_n \ll_\varepsilon n^{18/13 + \varepsilon}$ in v2 (with a Lean check assuming two external convex-moment estimates).
- **Cinna Davis and OpenAI Codex** ([`solved-conjectures/results/erdos-423-hofstadter`](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-423-hofstadter)): prose manuscript deriving the stronger upper growth exponent $(5 + \sqrt{517})/20 + \varepsilon \approx 1.38688 + \varepsilon$ via low-block energy, plus omissions bounds.
- **Bennet Luis Koch** ([Zenodo 24694639](https://zenodo.org/records/24694639) and [Zenodo 25685007](https://zenodo.org/records/25685007), *Counting repeated sums in Hofstadter's sequence*, 27 December 2026): short-move counting argument yielding $O(M J^{2/3})$ per lag and the elementary exponent $(1 + \sqrt{10})/3 \approx 1.3874$ with polylogarithmic loss (and Davis's exponent via Bloom's convex energy bound). Our Lean 4 development adapts Koch's short-move bound and the two-block comparison, replacing harmonic suffix losses by a discrete telescoping bound to obtain a fully self-contained, unconditional Lean 4 proof of $a_n = O(n^{7/5})$.

In addition, **Linmiao Xu** ([PR #7622](https://github.com/google-deepmind/formal-conjectures/pull/7622)) linked Lean 4 proofs of the nondecreasing, unbounded, and infinite-complement variants in `FormalConjectures`, and finite hole censuses up to $2^{44}$ have been computed by Alexeev, `jartox11`, David Balsa, and Juan Beltran.

---

## Reproducing the Verification

With `elan` and Python 3 installed:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
./verify.sh
```

`verify.sh` checks:
1. Source scan for forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `decide_cbv`, `dbg_trace`, `partial`, `set_option`) across all 12 `.lean` files.
2. Exact 40-character commit-SHA pinning in `lake-manifest.json`.
3. Clean build of `Hofstadter` under Lean `v4.34.1` and Mathlib `v4.34.1`.
4. Full kernel replay via `lake env leanchecker` across all 12 modules.
5. Out-of-band `#print axioms` audit across all 14 exported theorems, confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Author, AI Disclosure & License

- **Author / Maintainer:** Nicolas Fernando Martini (`nmartini.dev@gmail.com`)
- **AI Disclosure:** The Lean 4 formalization was authored with AI assistance (OpenAI Codex) and independently blind-reviewed, kernel-checked, and packaged by a separate model family (Google Gemini). No peer review is claimed.
- **License:** Apache License, Version 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
