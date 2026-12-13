# Spin Qudits in Lean

Lean 4 formalizations for spin qudits. The first example checks the spin-3/2
binomial encoding in [Chiesa et al., *Molecular Nanomagnets as Qubits with
Embedded Quantum-Error Correction* (2020), equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8011924/).

In the S_z eigenbasis ordered from −3/2 to +3/2 (ℏ = 1), the columns of the
encoding matrix V are orthonormal. The matrix Vᴴ A V compresses a physical
operator A to the logical qubit. The code satisfies the Knill–Laflamme
condition for the error family {I, S_z}. It fails the condition for
{I, S_z, S_z²}: the crossed product S_z³ compresses to diag(3/4, −3/4), which
is not a scalar operator. The two results refer to this encoding, not to
all codes on four levels.

The compression formula also shows why the positive result holds: the codewords
have disjoint support, so diagonal errors have zero cross matrix elements,
and the two codewords agree on the moments of degrees 0, 1, and 2.
The finite error-family check does not formalize a complete physical noise
channel, a recovery circuit, or the performance of a molecular experiment.

The project pins Lean and Mathlib. To build and check:

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

Lean code developed with ChatGPT assistance.
