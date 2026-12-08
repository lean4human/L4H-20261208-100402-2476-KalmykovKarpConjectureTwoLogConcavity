# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kalmykov–Karp Conjecture 2 on log-concavity under a hypergeometric parameter shift

## Original statement

    Let $p=p_1+p_2$ and $q=q_1+q_2$. Define the Gamma-normalized generalized hypergeometric function in equation (3) by
    
    $$
    f(\mu;x)=\frac{\Gamma(\mathbf a_2+\mu)}{\Gamma(\mathbf b_2+\mu)}\,{}_{p}F_{q}(\mathbf a_1,\mathbf a_2+\mu;\mathbf b_1,\mathbf b_2+\mu;x).
    $$
    
    Gamma of a vector denotes the product of Gamma values at its entries. For every choice of parameters satisfying the assumptions and each real $x\ge0$, is $\mu\mapsto f(\mu;x)$ log-concave on $[1,\infty)$? Since this function is positive and continuous in $\mu$, this is equivalent to the function Turánian inequality for all $\mu\ge1$ and $\alpha,\beta\ge0$.
    
    $$
    f(\mu+\alpha;x)f(\mu+\beta;x)-f(\mu;x)f(\mu+\alpha+\beta;x)\ge0.
    $$

## Source or original work

    S. I. Kalmykov and D. B. Karp, Log-concavity and Turán-type inequalities for the generalized hypergeometric function, arXiv:1611.06724v1 (21 November 2016). Analysis Mathematica 43 (2017), 567–580, DOI 10.1007/s10476-017-0503-z. §3, Conjecture 2, p. 6, function clause. Equation (3), p. 2, specifies the two-block function, and equation (13), p. 5, specifies the parameter inequalities.

## Definitions and assumptions

    The four vectors have positive real entries and lengths $p_1,q_1,p_2,q_2$, respectively. Assume $p_1\le q_1$ and $1\le p_2\le q_2$. For each $i=1,2$, put $r=p_i$ and $s=q_i$. Require the chain from equation (13) for that pair of blocks.
    
    $$
    \frac{e_s(\mathbf b_i)}{e_r(\mathbf a_i)}\le\frac{e_{s-1}(\mathbf b_i)}{e_{r-1}(\mathbf a_i)}\le\cdots\le\frac{e_{s-r+1}(\mathbf b_i)}{e_1(\mathbf a_i)}\le e_{s-r}(\mathbf b_i).
    $$
    
    Here $e_k$ denotes the elementary symmetric polynomial of degree $k$, with $e_0=1$. When $r=0$ the chain imposes no inequalities. Products over empty vectors are $1$. Take $x\ge0$, the real argument range used in Theorem 3. The unshifted hypergeometric factor then satisfies equation (7) of Theorem 1, by Theorem 2(A).
