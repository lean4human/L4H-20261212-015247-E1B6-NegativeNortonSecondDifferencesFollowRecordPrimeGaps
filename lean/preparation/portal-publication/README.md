# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zelinsky’s Question Two on negative Norton second differences and record prime gaps

## Original statement

    For each integer $n\ge 3$, let
    $$f(n)=a(n+1)+a(n-1)-2a(n).$$
    For each integer $j\ge 2$, write $g(j)=p_j-p_{j-1}$ for the prime gap immediately before $p_j$. For every $n\ge 3$ with $f(n)<0$, does $g(n)>g(m)$ hold for every integer $m$ with $2\le m<n$?

## Source or original work

    Joshua Zelinsky, On the Total Number of Prime Factors of an Odd Perfect Number, Integers 21 (2021), Article A76, Section Five, page forty-five, Question Two. Zelinsky credits K. Norton for the threshold length on page thirty-five.

## Definitions and assumptions

    Let $p_n$ be the $n$th prime, with $p_1=2$. For $n\ge 2$ and integers $k\ge 0$, put
    $$A(n,k)=\prod_{i=0}^{k-1}\frac{p_{n+i}}{p_{n+i}-1},\qquad A(n,0)=1.$$
    For each $n\ge 2$, the Norton threshold length $a(n)$ is the unique positive integer satisfying
    $$A\bigl(n,a(n)-1\bigr)<2<A\bigl(n,a(n)\bigr).$$
