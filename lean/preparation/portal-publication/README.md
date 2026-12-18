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

## Source attribution

Authors: Tianxing Yu

Location: Section 5, Question 5.1, page 10, the equality asked in the second sentence

Abdoli Masinan, Ataiy, Mehrabiun and Rahmani defined the burning model. Yu established the lower bound in Theorem 1.3(a) and the upper bound in Theorem 1.4(c), then asked whether the extremal constant equals the lower bound.

Previous manuscript commit: `0d45440038085e7857bcdfde6456c57ec4e18aa7`

## 中文题名

Yu 的顶点加权图燃烧渐近下界是否最优

## 中文题面

设 \(G\) 为非空有限简单连通图，每个顶点 \(v\) 有正整数传播延迟 \(w(v)\)。记 \(n=|V(G)|\)、\(w_{\max}=\max_{v\in V(G)}w(v)\)。

第 \(1\) 轮开始前，所有顶点均未激活。合法点火日历可以在每轮空过，或选取一个在该轮开始时尚未激活的顶点作为源点。源点当轮激活。顶点 \(v\) 若在第 \(t\) 轮首次激活，就在第 \(t+w(v)\) 轮向所有邻居传火。尚未激活的邻居收到火时立即激活。每个顶点保留首次激活的轮次，激活状态一直保留。同一轮内，源点选择与传火同时进行。将燃烧数 \(b_w(G)\) 定义为存在合法日历使所有顶点在第 \(k\) 轮结束时均已激活的最小轮次 \(k\)。

遍历上述所有图与延迟函数，取比值 \(b_w(G)/\sqrt{n w_{\max}}\) 在 \(n\) 与 \(w_{\max}\) 同时趋于无穷时的上极限。具体写作
\[
C^*=\inf_{M\in\mathbb N}\ \sup_{\substack{(G,w)\\ n\ge M,\ w_{\max}\ge M}}
     \frac{b_w(G)}{\sqrt{n w_{\max}}}.
\]
是否有 \(C^*=4/\sqrt{15}\)？令 \(c=4/\sqrt{15}\)，这等价于问以下两项是否都成立。

1. 对任意 \(\varepsilon>0\)，存在 \(M\in\mathbb N\)，使每个满足 \(n\ge M\) 且 \(w_{\max}\ge M\) 的实例 \((G,w)\) 的比值都不超过 \(c+\varepsilon\)。
2. 对任意 \(\varepsilon>0\) 和任意 \(M\in\mathbb N\)，存在一个满足 \(n\ge M\) 且 \(w_{\max}\ge M\) 的实例 \((G,w)\)，其比值严格大于 \(c-\varepsilon\)。

## 中文假设

第 1 轮选择一个顶点点火，其余轮次全部空过，所得日历合法。由连通性和延迟有限，火能沿路径到达每个顶点。顶点集有限，因此这个日历在有限轮内完成。

## 中文来源说明

Tianxing Yu，《顶点加权图燃烧猜想的否证及更紧的一般上界》，arXiv:2612.24508v1，第 5 节第 5.1 问，第 10 页，第二句所问等式。
