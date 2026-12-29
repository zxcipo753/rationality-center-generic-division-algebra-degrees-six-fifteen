# Rationality of the center of the generic division algebra in degrees six and fifteen

Qian Peng and Peiwei Wu · December 29, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py)

Qian Peng is the corresponding author ([qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)).

## Results

Let $Z_a = k(M_a^2)^{\mathrm{PGL}_a}$ for simultaneous conjugation by the algebraic group. Write $F^{[s]}$ for a rational function field in $s$ variables over $F$.

- **Theorem 1.1** proves $Z_6 \simeq_k k^{[37]}$ for every field. The two projections of a Segre incidence variety give the same field after adjoining one parameter to its quotient.
- **Theorem 5.2 and Corollary 5.3** give a quantitative coprime comparison. For odd coprime $3\le m<n$ with $f(m)+f(n)\le mn+1$, one has $Z_{mn}\simeq_k (Z_mZ_n)^{[(m^2-1)(n^2-1)-2]}$. Here the product uses independent variables, $f(3)=4$, and $f(i)=(i-1)(i-2)/2$ for $i\ge5$.
- **Corollary 5.3 and Lemma 8.1** give $Z_{15}\simeq_k k^{[226]}$ over every field. The pentagon calculation proves the required 25-variable stabilization directly. The proof assumes no degree-five rationality theorem.
- **Theorem 9.1** gives a necessary rank bound of 366 for the specified signed permutation comparisons in degree seven and rules them out in prime degrees at least eleven. It leaves the stabilization level of the center undetermined.
- **Propositions 10.1 and 10.2** concern relative lattice obstructions. Section 11 gives the subgroup census for degrees two through nine. These results leave absolute rationality in degrees seven, eight and nine unresolved.

## Lean 4 companion

The separate Stage-1 archive for this manuscript contains the Lean sources, the compressed declaration export and two sets of replay reports. Its SCOPE.md and verification.json describe the coverage of each numbered result.

The companion proves Proposition 10.1 with bar cochains and the norm on coinvariants. It identifies the center using the multiplication table of the two generic matrices. In a separate calculation it proves the ordered slice comparisons with 13 and 135 free variables in degrees six and fifteen. The identification of these slices with the generic centers, the geometric incidence argument and the full pentagon stabilization are still missing in Lean. **The proofs of absolute rationality in degrees six and fifteen are in the paper.** The signed permutation bound in Theorem 9.1 and the prime flasque nonvanishing in Proposition 10.2 also remain outside the formalization.

## Reproduce the finite checks

Use Python 3.8 or later with assertions enabled. The program needs only the standard library and reads no external data.

```sh
python3 -I -B verify.py
python3 -I -B verify.py --classes
```

Both commands run the full suite. The second also prints one row per subgroup conjugacy class. Each generator is a string of zero-based images. The row gives the subgroup order, the number of conjugates, the invariant factors of $H^1(H,A_n)$ and $H^1(H,A_n^*)$, and the order of the cyclic restriction kernel in Proposition 10.1. An empty tuple denotes a trivial group. The lattice $A_n$ includes the loops.

The program reconstructs 1,038 classes representing 1,858,893 subgroups. It checks completeness against published class and subgroup totals from [Naughton and Pfeiffer, Tables 1 and 15](https://cs.uwaterloo.ca/journals/JIS/VOL16/Naughton/naughton2.pdf). It checks Smith factors, the degree-seven normalizer table, integral lattice maps, selected inverse and differential calculations, and dimension identities for 521 coprime pairs with product at most 420. Section 11 specifies the fields and degrees tested.

The code checks finite calculations. The arguments for descent, generic fibers and rationality over arbitrary fields are mathematical proofs in the paper.

## Build and cite

Run `tectonic main.tex` in this directory to rebuild the PDF. All references are included in the source. [Citation metadata](CITATION.cff) specifies the article as the preferred citation.

The [SHA-256 manifest](SHA256SUMS.txt) covers the PDF, TeX source, finite checker, citation file and this README. It excludes the deposit metadata and the manifest itself. The companion has its own manifest.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
