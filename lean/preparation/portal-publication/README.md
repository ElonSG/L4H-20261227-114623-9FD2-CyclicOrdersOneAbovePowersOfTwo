# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are infinitely many cyclic numbers one more than a power of two?

## Original statement

    A positive integer $m$ is a cyclic number if every group of order $m$ is cyclic. Equivalently, $\gcd(m,\varphi(m))=1$, where $\varphi$ is Euler’s totient function. Are there infinitely many distinct cyclic numbers of the form $m=2^n+1$ with $n$ a nonnegative integer?

## Source or original work

    Z. A. K. asked the question on MathOverflow. Tibor Szele gave the group criterion. Keith Conrad explains it, and RasmusRahbekOestergaard-New formalized it in ErdosMath. The comment by ho boon suan points out the necessary squarefreeness. In Open Math Agents, bigdegenenergy proved a special case for products of two primes. derek1403 registered that lemma. It leaves open how often this case occurs.

## Definitions and assumptions

    Groups are considered up to isomorphism. The exponent $n=0$ contributes only $m=2$, so the choice between positive and nonnegative exponents does not affect infinitude.
