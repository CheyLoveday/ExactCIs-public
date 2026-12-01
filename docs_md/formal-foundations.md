# Lean foundations

ExactCIs provides seven Lean foundation contracts covering table orientation,
effect states, finite probability, the Koopman–Nam discriminants, fixed-margin
support, the adjacent-weight recurrence and real-valued bracket certificates.
The contract inventory records the hypotheses and limits of each result. The
correspondence map identifies the Python code that must satisfy those hypotheses.

| Foundation | Proved result |
| --- | --- |
| Tables and effect states | Cell totals, event counts and the distinction between finite effects and tagged infinity |
| Finite probability | Nonnegativity, monotonicity and bounds for event mass on normalized finite support |
| Koopman–Nam score RR | Both exact discriminant identities and nonnegativity of the stable forms |
| Fixed-margin support and weights | Singleton and successor support facts, and the exact adjacent-weight ratio at positive odds |
| Brackets | Root existence under continuity and opposite signs, midpoint error and width under nested brackets |

The proofs concern exact mathematical objects. The Python implementation remains
responsible for binary64 evaluations, bracket state and reported endpoints.
Package-wide contract status includes specified, implementation-tested and
deferred work. Statistical coverage has method-specific evidence. The
[Boschloo verification record](formal-verification.md) describes the separate
checker result.

## Contract inventory and source pins

- [Contract inventory](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/contracts.json)
  covers the current method registry and the [merged unconditional specification](unconditional_exact_specification.md).
- [Theorem-to-Python map](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/correspondence.json)
  records executable obligations and changes that require renewed review.
- [Foundation source manifest](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/foundations-manifest.json)
  records nine Lean files byte-for-byte from the verified development snapshot.
  Five are shared with the existing checker. The two JSON maps are the public
  projection of the foundation inventory. Digests are grouped in blocks of
  eight hexadecimal characters.

## Reproduce the hosted checks

Run these commands from a fresh clone using Elan and Python 3.11 or newer.
Lake uses the repository's Lean 4.35.0 toolchain and nine-package dependency
lock.

```sh
python tools/check_boschloo_reference.py
python tools/check_formal_foundations.py
audit=$(mktemp)
cd formal
lake exe cache get --cache-from=master Mathlib
lake build +ExactCIs.AxiomAudit
lake env lean ExactCIs/AxiomAudit.lean > "$audit"
cd ..
python tools/check_formal_foundations.py --axioms "$audit"
rm "$audit"
```

The transcript lists 19 declarations and permits only `propext`,
`Classical.choice` and `Quot.sound`. The build checks the foundation import
closure. The source checks confirm that closure, the contract references and the
separate Boschloo source inventory. Package artifact checks exclude the
`formal/` tree.

The [hosted workflow](https://github.com/CheyLoveday/ExactCIs-public/blob/main/.github/workflows/formal-foundations.yml)
uses the pinned [Lean Action v1.7.1](https://github.com/leanprover/lean-action/tree/v1.7.1)
to install Elan, then runs the explicit Lake targets above on Ubuntu with a
30-minute job timeout. Mathlib's pinned cache client downloads build data for the
locked dependencies. A dependency, build or audit failure stops the job.
See the [Lake target reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
and [pinned Mathlib cache instructions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Cache/README.md).

## FNCH mode and moment contracts

The FNCH proof target extends the exact fixed-margin recurrence. The support
lies between `max(0, m − n0)` and `min(n1, m)`, where `m` is the event
margin and `n1, n0` are the group totals. The proofs handle singleton and
one-step support explicitly.

| Exact result | Python correspondence |
| --- | --- |
| For positive odds, the adjacent weight ratio strictly decreases on valid predecessor indices. The real logarithm expands to the four terms used to prepare the ratio array plus the current log odds. | `PreparedMargins.__init__` constructs contiguous support and the parameter-free log terms. |
| The first nonpositive exact log ratio locates a mode, with the last support point used if all ratios are positive. A tie has ratio one. The weights are strictly increasing before the selected mode and non-increasing after it. | `PreparedMargins.mode_index` bisects on the sign of the shifted log ratio, and the subsequent traversals move away from the selected mode. |
| On feasible nonempty support, the derivative of the exact mean with respect to the log odds equals the exact centered variance. The exponential weight at `eta` equals the recurrence weight at `exp(eta)`. | `PreparedMargins.moments` computes mean and centered variance, and `_solve_mean_newton` uses the variance for its step inside a retained bracket. |

The binary64 implementation still supplies the sign evaluations, underflow
handling and bracket checks. Changing support bounds, recurrence orientation,
tie selection or the moment formulas requires reviewing the correspondence.

The [mode](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/ExactCIs/FNCH/Mode.lean)
and [moments](https://github.com/CheyLoveday/ExactCIs-public/blob/main/formal/ExactCIs/FNCH/Moments.lean)
modules have a distinct 15-declaration audit in the same hosted workflow. From
`formal/` run `lake build +ExactCIs.FNCH.ModeMomentsAudit` and
`lake env lean ExactCIs/FNCH/ModeMomentsAudit.lean`. The latter transcript is
checked with `tools/check_formal_foundations.py --fnch-axioms` from the root.
These modules extend the repository source after the verified development
snapshot listed above.
