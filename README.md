# Group theory bundle

My contributions to the [Wolfram Function Repository](https://resources.wolframcloud.com/FunctionRepository/) related to group theoretic functionalities. The source codes for each function are available in [wl](wl/).

Import all functions at once by running in Mathematica the following:

```mathematica
Scan[Get,
	FileNames["*.wl", "path/to/wl/"]]
```

Individual imports also work and all dependencies are automatically taken care of, so if you need only, say `NormalSubgroupQ`, then run

```mathematica
Get["path/to/wl/NormalSubgroupQ.wl"]
```

Below is a description and usage instructions of all functionalities.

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

### PGroupQ

- `PGroupQ[group]` tests whether `group` is a *p*-group.

### RightCosetRepresentatives

- `RightCosetRepresentatives[group, subgroup]` returns the right coset representatives of `subgroup` in `group`.

### SubgroupQ

- `SubgroupQ[group, subset]` tests whether `subset` is a subgroup of `group`.

> `subset` must be a group object. Also, a ResourceFunction["SubgroupQ"] made by someone else already exists in the Wolfram Function Repository, but I claim that mine is exponentially faster.

### TransitiveGroupQ

- `TransitiveGroupQ[group]` checks whether `group` acts transitively on its natural permutation domain.
- `TransitiveGroupQ[group, domain]` checks whether `group` acts transitively on `domain`.
- `TransitiveGroupQ[group, k]` checks whether `group` is `k`-transitive on its natural permutation domain.
- `TransitiveGroupQ[group, domain, k]` checks whether `group` is `k`-transitive on `domain`.