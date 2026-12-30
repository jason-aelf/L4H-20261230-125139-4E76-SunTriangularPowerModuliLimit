# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the least modulus separating powers with triangular exponents grow like four times the length?

## Original statement

    Fix an integer $c$ with $|c|>1$. For $k=1,2,\ldots$ put $u_k=c^{k(k-1)/2}$. For each positive integer $n$, let $D(c,n)$ be the least positive integer $m$ such that $u_1,\ldots,u_n$ are pairwise incongruent modulo $m$.
    
    For every fixed integer $c$ as above, is it true that
    $$\lim_{n\to\infty}\frac{D(c,n)}{n}=4\,?$$

## Source or original work

    Zhi-Wei Sun extended the limit to every allowed base in revision twenty five of OEIS A392732 and part one of his MathOverflow conjecture.

## Definitions and assumptions

    Negative bases are allowed. The first term is $1$. The magnitudes increase strictly, so a modulus larger than the absolute difference of every pair separates each given finite list. In particular $D(c,1)=1$.
