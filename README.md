# A boundary test for entropy descent in discrete replicator dynamics

Read `main.pdf` for the 11-page paper. The matrix convention is fixed by
equation (5). The discrete rule is multiplication by baseline plus fitness,
followed by normalization. The thresholds refer to strict descent of the
specified projected relative entropy. Failure of this test alone does not
prove nonconvergence. See `OVERLAP.md` for the prior-work screen.

## Rebuild

The local setup uses Lean 4.33.1, mathlib v4.33.1 at the locked revision,
Python 3.14.8 with only the standard library, pdfTeX from TeX Live 2026 and
Poppler. Run from this directory.

```sh
source env.sh
bash check.sh
sha256sum -c SHA256SUMS.txt
```

The local Lake package directory uses the existing mathlib cache. A fresh
copy with no build cache can use the toolchain and pinned manifest with
`lake exe cache get` before building. The environment script prepends the
installed tool directories when they exist. Byte reproducibility is tested
in the recorded environment. TeX distributions, fonts and floating point
libraries can affect PDF bytes across machines.

To run components individually use the following commands.

```sh
python3 verify.py
python3 generate.py
lake build
python3 audit.py
lake env lean Audit.lean
bash paper.sh
```

The verifier uses fractions for all tests and a fixed-step fourth-order
Runge–Kutta integration in log ratios for the vector illustration only.
The Bernstein subdivision fails closed at a depth cap. The generator emits
explicit univariate identities and interval splits. Lean checks their
algebra and signs independently of the generator. The axiom audit regenerates
`Audit.lean`, checks every public theorem transitively and rejects any
dependencies beyond propext, Classical.choice and Quot.sound.

## Formal coverage

| File under Cyclic | Results |
| --- | --- |
| ESS | Real simplex, small-mutant invasion, both ESS comparisons, tangent characterization, uniqueness against all symmetric Nash equilibria |
| Dynamics | KL derivative and finite step, strict one-step increase criterion, symmetric quadratic potential identities |
| RPS, Cone | Actual matrix determinant, positive unique equalizer, strict ESS test, forward and inverse scaling identities, existence criterion and isotropic signs |
| Project, Limits | Projection derivative and KL trichotomy along every complete interior solution, convergence in projected coordinates, conservation, unbounded entropy and escape from compact interior sets |
| Chord, Boundary, Iteration | Fourth derivative and sign, full boundary equivalence and convergence of all interior iterates |
| Discrete | Commutation with projection and strict growth for nonpositive determinant in the stated coordinates |
| Examples, Certificates | Center vector-field algebra, edge expansion, rational failing points and upper endpoint sign proofs on the full unit interval |

The paper supplies the ODE existence argument, identification of periodic
orbits and the entire heteroclinic limit set, the Jensen potential bound,
the baseline argument, and asymptotic analysis in ordinary mathematical
prose. These deductions are outside the Lean coverage. The symbolic upper
certificates refer to the edge polynomials, with their game interpretation
derived in the paper.

## Receipts

`build.txt` records a rebuild with the local project build directory absent
and dependency objects cached. `axioms.txt` is the raw theorem audit.
`verification.txt` records exact checks and witnesses. `SHA256SUMS.txt`
covers all deliverables except the manifest itself. Lake caches, Python
bytecode and local typesetting intermediates are excluded.
