# Independent statistical references

These files are not Python-generated golden snapshots. Each records the source
implementation, version, function, options, table orientation, method
definition, tolerance, generation route, and ExactCIs source revision.

- `conditional_mpmath.json`: independently summed 80-digit FNCH tails for the
  central and Mid-P intervals.
- `exact2x2.json`: R `exact2x2` 1.6.8 ordered-exact intervals and p-values.
- `propcis_rr.json`: R `PropCIs` 0.3-0 Koopman-Nam score limits.
- `wald_r.json`: R `stats::qnorm` and analytic log-Wald OR/RR formulas,
  including zero-cell corrections and structural endpoints.
- `statsmodels_pooled.json`: statsmodels 0.14.5 Mantel-Haenszel/RBG results.

Reference files are reviewed evidence. Do not refresh them because a package
result changes; first reconcile the estimand, sampling model, ordering, options,
and orientation.

## Replay the 1.1.2 reference baseline

From the repository root, provision R 4.3.1 with `exact2x2` 1.6.8, `PropCIs`
0.3-0 and `jsonlite`. The Python replay uses the retained 80-digit FNCH
generator and statsmodels 0.14.5 in an isolated development environment.

```sh
Rscript --vanilla tools/replay_r_references.R tests/references > r-reference-replay.json
uv run --no-project --with mpmath==1.3.0 --with statsmodels==0.14.5 \
  python tests/references/replay_python_references.py tests/references > python-reference-replay.json
```

Both commands emit the observed values, versions and options, and exit nonzero
on a mismatch. The R receipt also records warnings per case and replays six Wald tables. The commands leave
the frozen fixture files unchanged. The 29 retained tables or strata sets
matched in the 1 December 2026 baseline replay. This baseline precedes
[independent 1.2.0 release qualification](https://github.com/CheyLoveday/ExactCIs-public/issues/71).

Comparator references: [exact2x2](https://cran.r-project.org/web/packages/exact2x2/refman/exact2x2.html),
[PropCIs](https://cran.r-project.org/web/packages/PropCIs/refman/PropCIs.html).
The outcome is bound to the installed versions printed in the replay.
