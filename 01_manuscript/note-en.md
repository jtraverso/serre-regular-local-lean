# Finite Projective Dimension of the Residue Field and Regularity

Juan Pablo Traverso Gianini · Research note · December 3, 2026

## Abstract

Let $R$ be a Noetherian local ring with residue field $k$. We formalize the implication from finite projective dimension of $k$ to regularity of $R$. The proof uses minimal finite free presentations to rule out a nonzero socle in the nonfield case. It then reduces modulo a nonzerodivisor in a minimal generating set of the maximal ideal. The algebraic argument is independent of the geometric construction for which we needed it.

## 1. Regularity from a finite resolution

Write $(R,\mathfrak m,k)$ for a Noetherian local ring. Its embedding dimension is $\dim_k(\mathfrak m/\mathfrak m^2)$. We use the equality of embedding dimension and Krull dimension as the criterion for regularity. The implication below is part of the Auslander–Buchsbaum–Serre characterization [1, Proposition 10.110.5].

### Theorem 1.1

If $\operatorname{pd}_R k<\infty$, then
$$
\dim_k(\mathfrak m/\mathfrak m^2)=\dim R.
$$

The Lean statement uses a bound $n+1$ on projective dimension, with a strict inequality. Its conclusion is the Mathlib class `IsRegularLocalRing R`, obtained from the displayed equality by `isRegularLocalRing_iff`. The theorem holds for each such bound and places no restriction on the characteristic of $R$.

## 2. Minimal presentations and the socle

For a finite $R$-module $M$, choose a basis of $k\otimes_R M$, lift that basis to $M$, and map a finite free module $F$ onto $M$ by the lifts. The kernel $K$ lies in $\mathfrak m F$. Indeed, reducing a relation modulo $\mathfrak m$ gives a relation among the chosen $k$-basis vectors.

Suppose $z\ne0$ in $R$ and $\mathfrak m z=0$. Induct on a finite projective-dimension bound for $M$. In the induction step, the short exact sequence with terms $K,F,M$ lowers the bound for $K$. The induction hypothesis makes $K$ projective, hence free over $R$. At the same time $zK=0$, since $K\subseteq\mathfrak mF$. A nonzero free module cannot be annihilated by $z$, so $K=0$. Thus every finite module of finite projective dimension is projective in this case. Applied to $M=k$, this forces $R$ to be a field.

## 3. Reduction by a minimal regular parameter

In the nonfield case, finite projective dimension of $k$ therefore forces the socle to vanish. The proof chooses a nonzerodivisor $x\in\mathfrak m\setminus\mathfrak m^2$ using avoidance of the associated primes and of $\mathfrak m^2$. The nonzerodivisor condition and the choice outside $\mathfrak m^2$ both enter the projective-dimension reduction.

Put $Q=R/(x)$ and suppose $\operatorname{pd}_R k<n+2$. Dimension shifting in $0\to\mathfrak m\to R\to k\to0$ gives $\operatorname{pd}_R\mathfrak m<n+1$. Multiplication by $x$ is injective on both $R$ and $\mathfrak m$. Consequently $\operatorname{Tor}^R_j(Q,\mathfrak m)=0$ for $j>0$, as the two-term free resolution of $Q$ shows. Tensoring a projective resolution of $\mathfrak m$ with $Q$ therefore gives $\operatorname{pd}_Q(\mathfrak m/x\mathfrak m)<n+1$.

The $Q$-linear map $k\to\mathfrak m/x\mathfrak m$ sending $1$ to the class of $x$ splits. Indeed, choose a linear functional on $\mathfrak m/\mathfrak m^2$ taking $x$ to $1$ and compose it with the natural projection. Hence $k$ is a direct summand of a module of projective dimension less than $n+1$, which proves the required bound over $Q$. Write $\bar R=Q$. By induction, $\bar R$ is regular. Passing from $R$ to $\bar R$ lowers both Krull dimension and embedding dimension by one for this $x$. Their equality over $\bar R$ gives their equality over $R$. At bound zero the residue field is projective and $R$ is a field.

## 4. Formal correspondence

The original proof is `regularLocal_of_residue_hasProjectiveDimensionLT`. The proof of the socle step uses a finite free presentation and dimension shifting in the category of $R$-modules. The parameter-reduction step uses the quotient and regular-parameter lemmas listed in the source manifest. The scope of the note is the implication in Theorem 1.1.

## 5. Related formalizations and use of AI

Auslander and Buchsbaum [2] and Serre [3] established the classical criterion. Guan's Mathlib PR 29802 [4] treats the full criterion and localization consequences. PR 46021 [5] treats regularity from finite global dimension. Our entry point takes a bound on the projective dimension of the residue field alone. The proof exposes two intermediate constructions for reuse, the minimal free presentation in Section 2 and the explicit residue-field retract in Section 3. The note makes no priority claim for formalizing regularity.

OpenAI Codex assisted with extracting the E11 proof, porting it to Lean 4.35.0, preparing the manuscript, and configuring the mechanical checks. The separate AxiomAudit module prints the dependencies of the Solution theorem. The Challenge contains the statement placeholder used by Comparator.

## References

[1] The Stacks Project Authors, *The Stacks Project*, Section 10.110, Proposition 10.110.5, Tag 00OC. <https://stacks.math.columbia.edu/tag/00OC>

[2] M. Auslander and D. A. Buchsbaum, *Homological dimension in Noetherian rings*, Proceedings of the National Academy of Sciences 42 (1956), 36–38. <https://doi.org/10.1073/pnas.42.1.36>

[3] J.-P. Serre, *Sur la dimension homologique des anneaux et des modules noethériens*, Proceedings of the International Symposium on Algebraic Number Theory (Tokyo and Nikko, 1955), Science Council of Japan, 1956, 175–189.

[4] N. Guan, Auslander–Buchsbaum–Serre criterion and its corollaries, Mathlib PR 29802. <https://github.com/leanprover-community/mathlib4/pull/29802>

[5] N. Guan, Regular of finite global dimension, Mathlib PR 46021. <https://github.com/leanprover-community/mathlib4/pull/46021>
