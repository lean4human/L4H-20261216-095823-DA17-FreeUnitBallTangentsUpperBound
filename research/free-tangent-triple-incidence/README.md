# Counting free tangents by supporting triples

Each free tangent in the frozen target touches exactly four balls. It contributes once to the fiber of each three-element subset of those four balls. Lean verifies that the sum of the fiber cardinalities is four times the number of free tangents. In particular, if every fiber has at most $M$ free tangents, then
```math
4,|mathcal F| le inom{n}{3} M .
```

For one line with support ${0,1,2,3}$, the four contributions are ${0,1,2}$, ${0,1,3}$, ${0,2,3}$ and ${1,2,3}$. The Lean proof applies this count to every free line, then changes the order of the two finite sums. Finiteness follows from the assumption on common tangent lines for each four-ball family. The remaining step is an estimate on the sum of the fiber sizes that yields the near-cubic bound. [Frozen target](../../lean/targets/proposition/Target.lean)

AlyciaBHZ independently verified a reduction to counting solutions of polynomial constraints in one line chart. That reduction and the incidence identity use the same definitions from the frozen target. [Earlier chart reduction](https://github.com/lean4human/L4H-20261216-095823-DA17-FreeUnitBallTangentsUpperBound/issues/2)

## Verification

In the pinned Lean 4.35.0 environment with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, copy the target to `UnitTangentTarget.lean` in a replay directory and place this directory on `LEAN_PATH`. Compile the target with `lean --trust=0 -DwarningAsError=true -o UnitTangentTarget.olean UnitTangentTarget.lean`, then check `UnitTangentIncidence.lean` with the same flags. Both checked theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The research files are licensed under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
