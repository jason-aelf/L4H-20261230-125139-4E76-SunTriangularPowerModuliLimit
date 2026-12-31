# A necessary condition for Sun's limit

The theorem `SunTriangular.limitRequiresSafePrimes` in Density.lean proves that the frozen target implies the existence of a safe prime in each interval (19·2^j, 21·2^j) for all sufficiently large j. It uses only base 2. This is a partial result.

The argument builds on [Mauricio Montiel's analysis of triangular exponents](https://mathoverflow.net/a/518287) and our [composite bound](https://github.com/jason-aelf/L4H-20261230-125139-4E77-SunTriangularPowerPrimeModuli/tree/d3ebc0d67a0d269b884b0bfa73a361f3ee61ee68/research/composite-modulus-bound). The copy in UndoubledCore.lean is byte-identical to the registered target. Use the built pinned environment to replay from this directory.

```sh
dir=$(pwd)
cd "$MATHLIB_WORKSPACE"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  for m in UndoubledCore UndoubledExistence UndoubledCertificates PowerTwo Period Mixed Shared Short Stronger Finite Tail Unified Density Spacing Exceptions AllBases
  do
    lean --trust=0 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  leanchecker AllBases
' sh "$dir"
```

The extension in Spacing.lean proves an equivalence for base 2. The limit is 4 if and only if for every real b > 4, each sufficiently large n admits a safe prime p with 4n − 1 ≤ p < bn. The proof excludes the two exceptional prime families in the earlier classification, derives D(2,n) ≥ 4n − 7 for n ≥ 100, and uses the shift n + 2 in the necessary direction.

Exceptions.lean characterizes convergence to 4 for all admissible bases outside the two residue classes ±3 modulo 8. It is equivalent to safe-prime spacing and the eventual absence, for each such fixed base c, of these exceptions:

- A prime p = 2^k + 1 with c^(floor(p/4)) unequal to 1 modulo p.
- A prime p = 3·2^k + 1 with c^(floor(p/2)) unequal to 1 modulo p.

An exception of the first type provides a separator at length 2^(k−1). One of the second type provides a separator at length 2^k. When the exceptions are eventually absent, the classification of small prime separators and the composite bound give the same eventual lower bound 4n−7 as for base 2. The safe-prime spacing condition supplies the upper bound. For a finite example, 2^8 is 1 modulo 17 but 2^4 is −1, so checking only half the predecessor would miss this exception. The original target also includes the bases in the two excluded residue classes.

AllBases.lean removes the residue restriction. The exact frozen proposition is equivalent to safe-prime spacing together with the eventual absence of the two exceptions for each fixed base, as stated in fullCharacterization. The additional case is a power of two as least modulus. For odd bases, the congruence c² ≡ 1 modulo 8 lifts to give the bound 4n. For even bases, the vanishing tail gives the stronger bound 8n for n ≥ 5. The bound 4n is sharp for separation at c = 3, n = 8, m = 32. The resulting equivalence leaves the prime conditions open.

Codex assisted jason-aelf with the proofs, verification and writing. Original contributions are offered under CC BY 4.0.
