# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharpness of Yu's asymptotic lower bound for vertex-weighted graph burning

## Original statement

    Let \(G\) be a nonempty finite simple connected graph. Each vertex \(v\) has a positive integer transmission delay \(w(v)\). Write \(n=|V(G)|\) and \(w_{\max}=\max_{v\in V(G)}w(v)\).
    
    All vertices are inactive before round \(1\). In each round a legal source calendar either leaves the round empty or selects one vertex that was inactive at the start of the round. A source activates immediately. A vertex \(v\) first activated in round \(t\) transmits fire to all its neighbors in round \(t+w(v)\). An inactive neighbor activates upon receiving fire. Each vertex retains its first activation time and stays active. Source selection and transmission in the same round occur concurrently. Define \(b_w(G)\) as the minimum \(k\) for which some legal calendar has activated every vertex by the end of round \(k\).
    
    Take the upper limit of \(b_w(G)/\sqrt{n w_{\max}}\) over all such graphs and delay functions as both \(n\) and \(w_{\max}\) tend to infinity. Explicitly,
    \[
    C^*=\inf_{M\in\mathbb N}\ \sup_{\substack{(G,w)\\ n\ge M,\ w_{\max}\ge M}}
         \frac{b_w(G)}{\sqrt{n w_{\max}}}.
    \]
    Is \(C^*=4/\sqrt{15}\)? For \(c=4/\sqrt{15}\), this asks whether both of the following hold.
    
    1. For every \(\varepsilon>0\) there is an \(M\in\mathbb N\) such that every admissible \((G,w)\) with \(n\ge M\) and \(w_{\max}\ge M\) has ratio at most \(c+\varepsilon\).
    2. For every \(\varepsilon>0\) and every \(M\in\mathbb N\) there is an admissible \((G,w)\) with \(n\ge M\) and \(w_{\max}\ge M\) and ratio greater than \(c-\varepsilon\).

## Source or original work

    Tianxing Yu, Disproving the Vertex-Weighted Graph Burning Conjecture and Tighter General Upper Bounds, arXiv:2612.24508v1, Section 5, Question 5.1, page 10, the equality asked in the second sentence.

## Definitions and assumptions

    A calendar that selects one vertex in round one and leaves every later round empty is legal. Connectedness and finite delays allow fire to reach each vertex along a path. The vertex set is finite, so this calendar has a finite completion round.
