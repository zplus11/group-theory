# Group theory bundle

My contributions to the [Wolfram Function Repository](https://resources.wolframcloud.com/FunctionRepository/) related to group theoretic functionalities. The source codes for each function are available in [wl](wl/).

### AbelianGroupInvariants

- `AbelianGroupInvariants[group]` finds the Abelian invariants of `group`.

### AbelianGroupQ

- `AbelianGroupQ[group]` checks whether `group` is Abelian.

### AllSubgroups

- `AllSubgroups[group]` finds all subgroups of `group`.

> This only works for small groups (naturally), though is reasonably fast. It is also very optimised. It is also completely AI written, so I do not maintain it. Also, it is not on the repository.

### CompositionSeries

- `CompositionSeries[group]` finds the composition series of `group`.

### CyclicGroupQ

- `CyclicGroupQ[group]` checks whether `group` is cyclic.

### DerivedSubgroup

- `DerivedSubgroup[group]` finds the derived subgroup of `group`.

### GroupCenter

- `GroupCenter[group]` finds the center of `group`.

### GroupCore

- `GroupCore[group, subgroup]` finds the normal core of `subgroup` in `group`.

### GroupDirectProduct

- `GroupDirectProduct[group1, group2, ...]` constructs the direct product of `group1`, `group2`, ...

### GroupHomomorphism

- `GroupHomomorphism[group1, group2, images]` constructs the group homomorphism from `group1` to `group2` specified by `images`.

> `images` specify the image of generators of `group1` and can be passed using an association or an ordered list.

### GroupIntersection

- `GroupIntersection[group1, group2, ...]` returns the intersection of `group1`, `group2`, ...

### LowerCentralSeries

- `LowerCentralSeries[group]` finds the lower central series of `group`.

### MinimalGeneratingGroup

- `MinimalGeneratingGroup[group]` returns the minimal generating group of `group`.

### MultiplicativeGroup

- `MultiplicativeGroup[n]` calculates the multiplicative group of integers modulo `n`.

### NilpotentGroupQ

- `NilpotentGroupQ[group]` checks whether `group` is nilpotent.

### NormalClosure

- `NormalClosure[group, subgroup]` finds the normal closure of `subgroup` in `group`.
- `NormalClosure[group, subset]` finds the normal closure of `subset` in `group`.

### NormalSubgroupQ

- `NormalSubgroupQ[group, subgroup]` checks whether `subgroup` is normal in `group`.

### RightCosetRepresentatives

- `RightCosetRepresentatives[group, subgroup]` returns the right coset representatives of `subgroup` in `group`.

### TransitiveGroupQ

- `TransitiveGroupQ[group]` checks whether `group` acts transitively on its natural permutation domain.
- `TransitiveGroupQ[group, domain]` checks whether `group` acts transitively on `domain`.
- `TransitiveGroupQ[group, k]` checks whether `group` is `k`-transitive on its natural permutation domain.
- `TransitiveGroupQ[group, domain, k]` checks whether `group` is `k`-transitive on `domain`.