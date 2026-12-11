# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Five-color packing of one-saturated subcubic graphs with local girth three

## Original statement

    Is every finite $1$-saturated subcubic graph $G$ with $g_3(G)=3$ $(2,2,2,2,4)$-packing colorable? In other words, does every such graph admit a coloring $c:V(G)\to\{1,2,3,4,5\}$ such that any two distinct vertices of the same color have distance greater than $2$ for each of the first four colors and greater than $4$ for the fifth color? The color classes are labeled and may be empty.

## Source or original work

    Ayman El Zein and Maidoun Mortada posed this question in their 2026 preprint on local girth and packing colorings of saturated subcubic graphs, in Section Five, Problem One, third question, on page twenty-five.

## Definitions and assumptions

    All graphs are finite, simple, and undirected. A subcubic graph has maximum degree at most $3$. It is $1$-saturated if each vertex of degree $3$ has at most one neighbor of degree $3$. The local girth $g(v)$ of a vertex $v$ is the length of a shortest cycle containing $v$, or $\infty$ if there is no such cycle. The equality $g_3(G)=3$, where $g_3(G)$ is the maximum local girth over the degree-three vertices, means that at least one degree-three vertex exists and every degree-three vertex lies on a triangle. The distance between vertices in distinct components is $\infty$.
