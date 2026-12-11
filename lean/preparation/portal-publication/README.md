# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Global coalition numbers of complete multipartite graphs

## Original statement

    For every integer $m\ge 2$ and every sequence of integers $n_1\ge \cdots\ge n_m\ge 1$, let $G=K_{n_1,\ldots,n_m}$ be the complete multipartite graph with those part sizes. The conjecture asserts that
    $$
    \operatorname{GC}(G)=
    \max_{\substack{1\le t\le m\\ t\le n_m}}
    \left(t+\sum_{i=1}^{t}(n_i-t+1)\right),
    $$
    where the maximum is taken over integers $t$.

## Source or original work

    Marcin Anholcer, Nazli Besharati, Doost Ali Mojdeh and Mohammad Reza Samadzadeh. Global coalitions in graphs. arXiv preprint, version 4, 25 October 2026. Section 7, Conjecture 54, page 29. The lower bound is given in Proposition 6 on page 4.

## Definitions and assumptions

    Graphs are finite, simple and undirected. The $m$ partite sets of $G$ are nonempty. Two distinct vertices of $G$ are adjacent precisely when they lie in different parts. A subset $S\subseteq V(G)$ dominates a graph on $V(G)$ if every vertex lies in $S$ or has a neighbor in $S$. It is globally dominating in $G$ if it dominates both $G$ and its complement $\overline G$ on the same vertex set. For this family, a set is globally dominating exactly when it meets every part.
    
    Two disjoint vertex sets form a global coalition if neither is globally dominating and their union is globally dominating. A global coalition partition is a partition of $V(G)$ into nonempty classes in which each class forms a global coalition with some other class of the same partition. The global coalition number $\operatorname{GC}(G)$ is the maximum number of classes in such a partition.
