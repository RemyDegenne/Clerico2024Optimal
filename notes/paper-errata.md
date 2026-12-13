# Errata of *Optimal e-value testing for properly constrained hypotheses*

Errors found in the paper while formalizing it, with their corrections. Each entry gives where the
error is (the revision of the paper, the result, the page or equation), the error, the correction,
the declarations that state the corrected form, the kind of error and when it was found. Entries
are numbered `E1`, `E2`, … and never renumbered.

## E1. Proof of Proposition 2: the values at `0`, not at `x`

- **Where:** arXiv:2412.21125v3, Appendix A, proof of Proposition 2, the sentence after the display
  that decomposes `⟨P, E'⟩`.
- **Error:** the proof says "Since `x' > 0`, `E'(x) = E(x) = 0`". The functions `E` and `E'` do not
  vanish at a general `x`, since `E(1) = 2`.
- **Correction:** "Since `x' > 0`, `E'(0) = E(0) = 0`": the functions agree away from `x'`, and
  `E(0) = 0` was shown before. This is what the next inequality uses, and the proof is then complete.
- **Lean:** the statement is not affected. `Clerico2024Optimal.proposition_2` states it as in the
  paper, with another proof.
- **Kind:** typo.
- **Found:** round of 2026-12-13, on area A.
