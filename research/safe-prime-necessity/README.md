# A necessary condition for Sun's limit

The theorem `SunTriangular.limitRequiresSafePrimes` in Density.lean proves that the frozen target implies the existence of a safe prime in each interval (19·2^j, 21·2^j) for all sufficiently large j. It uses only base 2. This is a partial result.

The argument builds on [Mauricio Montiel's analysis of triangular exponents](https://mathoverflow.net/a/518287) and our [composite bound](https://github.com/jason-aelf/L4H-20261230-125139-4E77-SunTriangularPowerPrimeModuli/tree/d3ebc0d67a0d269b884b0bfa73a361f3ee61ee68/research/composite-modulus-bound). The copy in UndoubledCore.lean is byte-identical to the registered target. Use the built pinned environment to replay from this directory.

```sh
dir=$(pwd)
cd "$MATHLIB_WORKSPACE"
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$1:${LEAN_PATH:-}"
  for m in UndoubledCore UndoubledExistence UndoubledCertificates PowerTwo Period Mixed Shared Short Stronger Finite Tail Unified Density
  do
    lean --trust=0 -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  leanchecker Density
' sh "$dir"
```

Codex assisted jason-aelf with the proofs, verification and writing. Original contributions are offered under CC BY 4.0.
