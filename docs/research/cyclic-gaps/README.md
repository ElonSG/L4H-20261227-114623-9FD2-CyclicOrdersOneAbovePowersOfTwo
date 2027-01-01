# Arbitrarily long gaps between cyclic exponents

Write an exponent $n$ as cyclic when $2^n+1$ is a cyclic number. For every length $K$ and lower bound $L$, there is an integer $N\ge L$ such that every exponent $N,N+1,\ldots,N+K-1$ is noncyclic. More generally, the starting positions of these blocks contain an infinite arithmetic progression inside any prescribed infinite arithmetic progression of positive step. The question of infinitely many cyclic exponents remains open. [Z. A. K.'s original question](https://mathoverflow.net/questions/452005/cyclic-numbers-of-the-form-2n-1) · [Frozen target](https://github.com/lean4human/L4H-20261227-114623-9FD2-CyclicOrdersOneAbovePowersOfTwo/blob/57bfb186a18d808e29297d06f0456f33feb83171/lean/targets/proposition/Target.lean)

## Construct a subprogression

Fix the exponents $a+di$ for $i\ge0$ and $d>0$. Let $b=a+d$, $Y=2^b+1$, let $r$ be the odd part of $d$, and put $M=Yr$. This is an odd positive modulus. Euler's theorem gives $2^{b+d\varphi(M)}\equiv2^b\pmod M$. When $n=b+d\varphi(M)$, it follows that $2^n+1=Y(1+rk)$ for a positive integer $k$. Hence the quotient has a prime divisor $p$. It is odd since $2^n+1$ is odd, and it cannot divide $r$ because it divides $1+rk$. In particular $p\nmid d$.

Take $w=p^{\varphi(2d)}$. It is a multiple of $p$ and congruent to one modulo $2d$. For each $s\ge0$, $t=w+2dps$ is odd, divisible by $p$ and congruent to one modulo $d$. Thus $nt$ stays in the original progression. Since $p\mid 2^n+1$ and $p\mid t$, the square $p^2$ divides $(2^n)^t+1$. One direct verification takes $x=2^n+1$ in $\mathbb Z/p^2\mathbb Z$. Then $x^2=tx=0$, so $(1-x)^t=1-tx=1$. As $t$ is odd, this gives $(2^n)^t+1=0$ in that ring. The totient of a multiple of $p^2$ is a multiple of $p$, so all these terms are noncyclic. This uses the odd-exponent squaring obstruction in jason-aelf's topic comment, checked January 1, 2027, with a direct ring proof. The original question thread credits ho boon suan for pointing out squarefreeness. Keith Conrad's Theorem 1.1 and the opening of page 2 record Szele's cyclic-order criterion. [Earlier exponent obstruction](https://github.com/lean4human/L4H-20261227-114623-9FD2-CyclicOrdersOneAbovePowersOfTwo/issues/2#issuecomment-8215128599) · [Squarefreeness comment](https://mathoverflow.net/questions/452005/cyclic-numbers-of-the-form-2n-1#comment1168725_452005) · [Conrad, Theorem 1.1](https://kconrad.math.uconn.edu/blurbs/grouptheory/allgrouporderncyclic.pdf)

## Obtain consecutive gaps

Start from the positive-step progression of candidate starting exponents. For shift zero, retain a whole subprogression of noncyclic exponents. For shift one, apply the preceding result to the translated subprogression and keep only the starts it selects. Proceed through shift $K-1$. Each refinement preserves the previous checks. The remaining progression gives blocks of the requested length with arbitrarily large starts. As a finite check, exponents 68, 69 and 70 are all noncyclic because the corresponding orders are divisible by $17^2$, $3^2$ and $5^2$, respectively.

## Reproduce the kernel check

Run the following from a Lake environment with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Give the path to this directory as the argument. The script copies the exact frozen target and verifies its digest before compiling it. Codex agents developed the progression argument and independently formalized its refinement into finite blocks. The Lean modules and reproduction script follow the repository Apache-2.0 license. The original text of this note is available under CC BY 4.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

```sh
lake env sh /path/to/cyclic-gaps/check.sh /path/to/cyclic-gaps
```
