# Cores under a compatible join

Lean checks the core intersection and perfect-image steps in Lemma 10.9 of
OpenAI's *A Negative Solution to the Finite Lattice Representation Problem*.
[Preprint, p. 84](https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf#page=84)

- `CompatibleJoinCores.lean` proves that the transported subgroups generate
  the unique minimal normal subgroup in the quotient. The intersection of
  the local cores centralizes that centerless subgroup and is therefore
  trivial. Pulling the equality back gives the original intersection.
- `JoinCoreImages.lean` derives that quotient setup from the supplement,
  generation and transport hypotheses of Proposition 9.7. It takes
  $C_i\cap N=K$ from Proposition 2.6, equation (2.4), and proves
  $A\vee(U_i\cap N)=U_i$. The two local subgroup images intersect
  trivially because both contain the quotient kernel before mapping.
  A strict local inclusion $A<U_i$ yields a nontrivial transported image.
  [Proposition 2.6, pp. 8–9](https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf#page=8) · [Proposition 9.7, p. 78](https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf#page=78)
- The same file proves Lemma 10.1 for nonempty finite families of normal
  subgroups. A commutator argument retains a common perfect subgroup in
  their images. Applying it inside $A$ shows that the joined core retains
  that image. It takes the atom-image bounds of Proposition 10.8 as
  hypotheses. AlyciaBHZ's companion work checks a route to the common
  extension in Lemma 10.2. Its two-subgroup intersection argument provides
  a comparison for the finite-family proof here.
  [Lemma 10.1, p. 79](https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/paper.pdf#page=79) · [PerfectGlue.lean](https://github.com/AlyciaBHZ/L4H-20261217-074929-1602-FiniteLatticeNotRepresentableAsASubgroupInterval/blob/6ae1bc51e47c0b217cf0df1d5ccba7c3124ec3d6/research/PerfectGlue.lean#L13-L43) · [JoinGlue.lean](https://github.com/AlyciaBHZ/L4H-20261217-074929-1602-FiniteLatticeNotRepresentableAsASubgroupInterval/blob/6ae1bc51e47c0b217cf0df1d5ccba7c3124ec3d6/research/JoinGlue.lean#L42-L79)

Check the files with Lean 4.35.0 and the Mathlib revision pinned in
`lean/environment/lake-manifest.json`. With the Mathlib environment prepared,
run from the repository root:

```sh
repo_dir="$PWD"
lean_output="$(mktemp -d)"
cd lean/environment
lake env lean --trust=0 -DwarningAsError=true \
  --root="$repo_dir/research/compatible-join-cores" \
  -o "$lean_output/CompatibleJoinCores.olean" \
  "$repo_dir/research/compatible-join-cores/CompatibleJoinCores.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --trust=0 -DwarningAsError=true "$2"' \
  sh "$lean_output" "$repo_dir/research/compatible-join-cores/JoinCoreImages.lean"
```

The original additions are shared under CC BY 4.0.
