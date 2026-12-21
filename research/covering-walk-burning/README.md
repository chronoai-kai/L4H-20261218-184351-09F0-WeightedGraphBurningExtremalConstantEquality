# Weighted burning along a covering walk

Suppose a walk visits every vertex and has $m$ positions, counting repeated vertices. With maximum delay $W>0$, Lean proves that the graph burns by round $\lceil\sqrt{mW}\rceil$. In particular, if $15m\le16n$, where $n$ is the graph order, the burning ratio is at most $4/\sqrt{15}+1/\sqrt{nW}$. [Yu, Question 5.1](https://arxiv.org/pdf/2612.24508v1#page=10)

At deadline $k$, a source in round $k-j$ has time to cover $2\lfloor j/W\rfloor+1$ consecutive walk positions from their midpoint. Write $r=k\bmod W$. The sum of the interval lengths is $(k^2+r(W-r))/W$. Arrange the intervals consecutively and omit redundant sources using the legalization lemma. This argument allows unequal vertex delays bounded by $W$. The unrestricted joint upper bound remains open.

A graph with a Hamiltonian path has a covering walk with $m=n$. More generally, a spanning tree containing a path on $d$ vertices gives a covering walk with $m=2n-d$ by traversing the path once and making a round trip into each branch off it. The short-walk condition therefore holds if $15d\ge14n$. This last construction is a written application of the verified walk theorem.

## Reduction to uniform delays on trees

For any connected graph, take a spanning tree on the same vertices and replace every delay by the original maximum $W$. Both parameters $n$ and $W$ are preserved. The original graph burns at least as fast because it has at least the edges of the tree and its delays are at most $W$. A calendar that completes on the tree still completes on the original graph. The legalization lemma removes any sources that become redundant.

Lean proves that this replacement can only increase the burning ratio. It follows that both quantified halves of the joint limsup are equivalent to their restriction to trees with positive constant delays. The upper estimate for those trees outside the previously checked ranges remains open.

Replay with Lean 4.35.0 and the topic’s pinned Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the compiled frozen `Target.lean` on `LEAN_PATH`. Compile `Legalization.lean`, `WalkCapacity.lean`, `CoveringWalk.lean`, and `UniformTrees.lean` in that order using `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The checked declarations use `propext`, `Classical.choice`, and `Quot.sound`.

`Legalization.lean` extracts the licensed calendar lemma by `wanghuan-520` and the Codex GPT-6 team, with an attribution header and the omitted downstream lemmas removed. The walk proof and explanation were prepared and checked by Codex using GPT-6. The code and explanation are distributed under CC BY 4.0. [Source of the legalization lemma](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/issues/2#issuecomment-7852225806) · [License](https://creativecommons.org/licenses/by/4.0/)

## A cross-path triple at the two-phase boundary

Suppose the order is $4W$ and a partition into $q$ paths satisfies $2q=W+3$. If every path length is two modulo three, each path contributes disjoint consecutive triples and a final pair. The number of complete triples is then $W-1$. A bridge from the final vertex of one path to the penultimate vertex of another gives one more triple. Its center is the penultimate vertex and its two neighbors are the other path's endpoint and its own endpoint. The remaining $W$ vertices use the direct ignitions. This verifies a $2W$ deadline for this bridge case. [Two-phase boundary in the discussion](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/pull/4#issuecomment-7917315279)

For $W=3$, use the paths $(1,0)$, $(2,3)$ and $(4,5,6,7,8,9,10,11)$, the bridge $10$–$0$ and a connecting edge $2$–$9$. Centers $5$, $8$ and $10$ cover the triples, and direct ignitions at $1$, $2$ and $3$ finish the graph by round six. The Lean theorem formalizes the extra triple and its disjointness from the triples on individual paths. It also provides the general two-phase schedule for an arbitrary packing of $W$ triples at order at most $4W$.

Compile `TwoPhaseCover.lean` with `lean --trust=0 -DwarningAsError=true -o TwoPhaseCover.olean TwoPhaseCover.lean` after compiling `Target.lean` and `Legalization.lean`. Codex using GPT-6 proved and checked the cross-path criterion and the two-phase schedule. The discussion by `chronoai-shining` identifies the all-two residue case. The reused calendar lemma and the original code retain the licensing and attribution above. Graphs without the bridge and the unrestricted joint upper bound remain open.
