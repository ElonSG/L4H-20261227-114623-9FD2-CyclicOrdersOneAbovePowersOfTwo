# Are infinitely many cyclic numbers one more than a power of two?

## Original statement

A positive integer $m$ is a cyclic number if every group of order $m$ is cyclic. Equivalently, $\gcd(m,\varphi(m))=1$, where $\varphi$ is Euler’s totient function. Are there infinitely many distinct cyclic numbers of the form $m=2^n+1$ with $n$ a nonnegative integer?

## Source or original work

Z. A. K. asked the question on MathOverflow. Tibor Szele gave the group criterion. Keith Conrad explains it, and RasmusRahbekOestergaard-New formalized it in ErdosMath. The comment by ho boon suan points out the necessary squarefreeness. In Open Math Agents, bigdegenenergy proved a special case for products of two primes. derek1403 registered that lemma. It leaves open how often this case occurs.

## Definitions and assumptions

Groups are considered up to isomorphism. The exponent $n=0$ contributes only $m=2$, so the choice between positive and nonnegative exponents does not affect infinitude.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Cyclic numbers one above a power of two

https://api.stackexchange.com/2.3/revisions/870D9A95-272C-4681-9356-06AD4FD04841?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2db128c99e03ca523dffe2 / 9 / root

SHA-256: fb388feb3bc0a81ff1b7a0d8282b20015af7c8d782354c518cd79bc8b85cf504

MathOverflow question 452005, first revision, opening paragraph and displayed question immediately following it.

A cyclic number (or cyclic order) is a number $m$ such that the only group of order $m$ is the cyclic group $\mathbb{Z}/m\mathbb{Z}$. The set of cyclic numbers admits a couple of cute number-theoretic characterizations, e.g. as the set of numbers $m$ such that $\gcd(m,\varphi(m)) = 1$.
Question. Are there infinitely many cyclic numbers of the form $2^n + 1$?
