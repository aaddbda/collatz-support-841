# Proof guide

The directory numbers identify stages of this development. All paths below are local. The only external Lean library required is Mathlib and its pinned dependencies.

1. **Local inequality.** For a debt state $0\le d\le6$, take all legal exponents and update $d'=\max(0,d+2-a)$, discarding values above six. With $\alpha=841/1000$, [Local](R113/Local.lean) proves
   $$1/300\le V(x,d)\le1,\qquad V(x,d)\le\sum_{a}(3/2^a)^\alpha V((2^ax-1)/3,d').$$
   Labels use residues modulo $3^{11}$. Checking all lifts modulo $3^{12}$ accounts for division by three. [Check](R113/Check.lean) works in integers with denominator $10^8$. The 24 lower weights are certified by raising to the power 1000.
2. **Finite proof.** [Pack](R113/Pack.lean) reads the little-endian labels at elaboration time. Its partial helper builds a syntax tree. The emitted lookup function is a safe definition. [Table](R113/Table.lean) uses 27 bits per label. [Range](R113/Range.lean), 56 generated modules and [Verified](R113/Verified.lean) join 2,768 consecutive proofs by kernel reduction. The search program is outside the trusted proof. A new table must still pass the proof.
3. **Stopping.** For $R=2^e/3^j$ and $T=3^D/2^{36}$, stop at the first $R\ge T$. The invariant $2j\le e+d$ forces stopping by step $4D$. [Step](R113/Step.lean) also bounds overshoot by $R<T2^{24}/3$ and places the current integer in $[Rx-64R,Rx]$.
4. **Counting.** [Tree](R113/Tree.lean) propagates $(T/R)^\alpha V$. Its value at a leaf is at most one. Distinct children cannot contribute the same triple of depth, total exponent and endpoint. Oddness recovers the immediate predecessor from the endpoint, and equal remaining depth allows repeated recovery.
5. **Residues.** [Entry](R113/Entry.lean) selects a final exponent from 1 through 6 to give an endpoint $1+3z$. Group by depth, exponent sum modulo 24 and final exponent. The overshoot bound forces the full exponent sums to coincide within each group. The diameter bound gives $|z-z'|<3^D/27$, so equality modulo $3^D$ implies equality of integers. Reversing the last edge recovers the leaf.
6. **Constants.** [Support](R113/Support.lean) uses at most $(4D+1)\cdot24\cdot7\le840D$ groups, including a spare index zero. Since $36\alpha<31$ and $300\cdot840<2^{18}$ the strict denominator bound follows. [Bridge](R113/Bridge.lean) handles the optional first edge separately.

## Context and attribution

The use of weighted inequalities is related to the difference inequality approach to counting predecessors, including [Krasikov and Lagarias (2003)](https://websites.umich.edu/lagarias/doc/krasikov.pdf). Here the conclusion specifies a bounded exponent alphabet, common length and exponent sum, and distinct normalized residues. A predecessor count by itself does not establish these simultaneous requirements.

Prepared for the aaddbda Collatz project with AI assistance in proof development, implementation and review. The project uses Mathlib via Lake. No upstream analytical source tree is bundled. The names R112, R113 and R114 refer to the certificate, formalization and independent kernel replay respectively.
