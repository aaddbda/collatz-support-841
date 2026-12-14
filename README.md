# Collatz inverse paths with a common length and exponent sum

This repository proves an explicit lower bound on the number of distinct residues reached from **each** odd positive starting value coprime to 3. Both the number of inverse steps and the sum of the exponents are fixed across the counted residues. The proof is written in Lean 4 and includes the finite certificate.

## The theorem

Let $D\ge 23$ be an integer and $q=3^D$. For every positive odd $x$ with $3\nmid x$ there exist integers $j,E$ and a set $A\subseteq\{0,\dots,q-1\}$ such that

$$j\le 4D+1,\qquad E<11D,\qquad |A|>\frac{q^{841/1000}}{2^{49}D}.$$

For every $u\in A$ there is an integer $z\ge0$ with $z\equiv u\pmod q$ and a path from $x$ to $1+3z$. Each edge from $v$ to $w$ satisfies $3w+1=2^a v$ with $1\le a\le24$. Both vertices are positive odd integers coprime to 3. Every path has exactly $j$ edges and total exponent $E$. The pair $(j,E)$ may depend on $(x,D)$.

The bound counts the residues of **z**. The guaranteed fraction decays with D. Neither a positive constant fraction of all residues nor a new natural density theorem follows from this bound alone. No claim of priority or optimality is made.

| Lean declaration in [Final113.lean](R113/Final113.lean) | Meaning |
|---|---|
| `Support113.support841` | The theorem above, with no certificate hypothesis |
| `Support113.project841` | For $D=2^{167}$ the denominator is $2^{216}$ and $E<2^{171}$ |
| `Support113.launch841` | For any natural $t$ with $3\nmid t$, including even inputs, one separately charged exponent takes $t$ to such an $x$. Together the launch and path cost less than $2^{350}$. The launch is exempt from the cap of 24. |

Read the [exact statements](R113/Statements113.lean), [proof guide](PROOF.md) and [verification instructions](VERIFY.md). The export also includes [Support113.checked](R113/Verified.lean), which discharges the finite table condition.

## Quick start

On Linux with Python 3.11 or later, GNU coreutils and util-linux, run

```bash
bash check.sh quick
```

This checks the manifest and independently evaluates the 24 integer weight inequalities and 2,480,058 table inequalities. To check the universal conclusion, use the [Lean build and kernel replay](VERIFY.md).

The proof uses Lean 4.35.0-rc2 and pinned Mathlib. Lean and Nanoda accepted the same export. The [evidence directory](evidence/) includes both exit records, binary hashes and the axiom report. The repository contains no experimental larger table or downstream coverage argument.

## How this fits into the project

[Inverse sections](https://github.com/aaddbda/collatz-explicit-density-e146/blob/b9e57be277b4b57945c6aac73bc6b503b7ba1424/research/DECLARATIONS.md) give full residue coverage at small common depth with a larger exponent budget. Here the total exponent grows linearly with D, every edge has a cap of 24 and all counted paths have the same total. [Finite mass estimates](https://github.com/aaddbda/collatz-explicit-density-e146/tree/9569824cafce327a90566e2019e303033025e632/research/FiniteMass) give a large good set. The size estimate here does not force an intersection with that set.

For a different routing result at fixed precision, see Banthia’s [route_to_set](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Five/Sweep.lean#L95-L106). Its precision, path constraints and conclusion differ from the theorem above. The proof in this repository does not import that project.

[Download the compressed proof export](https://github.com/aaddbda/collatz-support-841/releases/download/v1.0.0/proof.ndjson.gz) · [Release and checksums](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0)
