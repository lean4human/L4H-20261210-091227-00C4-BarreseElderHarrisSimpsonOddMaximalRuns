# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strictly flattened Fubini rankings with the most runs at odd lengths (Conjecture 4.4)

## Original statement

    A Fubini ranking on $n$ competitors is a tuple $(r_1,\ldots,r_n)\in\{1,\ldots,n\}^n$ in which each rank is one plus the number of competitors with a strictly smaller numerical rank. A run is a maximal contiguous strictly increasing block, so a tie between adjacent entries starts a new run. The ranking is strictly flattened if the first entries of its runs are strictly increasing from left to right. Let $s(n,k)$ count these rankings with exactly $k$ runs.
    
    For $m\ge 1$, a Stirling permutation of order $m$ is a word with two copies of each of $1,\ldots,m$ in which every letter between the two copies of $a$ exceeds $a$. Let $E_2(m,i)$ count these words with $i$ descents, using the A340556 convention that counts the last position as one descent in addition to the strict internal descents.
    
    Is it true that, for every integer $j\ge 1$, the count at the largest possible number of runs at length $2j+1$ is
    $$s(2j+1,j+1)=\sum_{i=0}^{j} E_2(j,i)\,2^i\,?$$
    The odd rows of Table 2 and the cited sequence A112487 identify this extremal count. The displayed equation (2) uses $s(2j+1,j-1)$ and the Eulerian row $2j+1$. The formula above uses the corrected indices for the question posed in the prose.

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson, Enumerating Flat Fubini Rankings, arXiv:2504.06466v1 (8 April 2025), §4.1, Conjecture 4.4, equation (2) and Table 2, p. 14. The conjecture is restated in §6(3), pp. 17–18.

## Definitions and assumptions

    The quantifier is $j\ge 1$. Each run except the last has at least two entries, since consecutive run leaders increase strictly. Thus a strictly flattened ranking of length $2j+1$ has at most $j+1$ runs. This bound is attained by writing $1$, followed in order by two copies of each of $2,4,\ldots,2j$. Lean represents ranks and word positions starting at zero, so each encoded rank equals the number of strictly smaller entries.
