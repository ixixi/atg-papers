# Audit of the graph proof

After `lake build ATG`, run these five inspections from the project root.

~~~sh
for f in checks/A/Core.lean checks/A/Placements.lean checks/A/Final.lean checks/Graphs/Laws.lean checks/Graphs/Placed.lean
do
  lake env lean -DautoImplicit=false "$f" || exit 1
done
~~~

Each entry uses `#check`, `#print` and `#print axioms`. Inspect the types and proof terms, and check that every axiom report is confined to `propext`, `Classical.choice` and `Quot.sound`. These files cover 982 graph declarations and the shared results they use. Neither comparison module is an input.

- [Core](../A/Core.lean) covers the tensor and rectangle arguments.
- [Placements](../A/Placements.lean) covers the restriction from site prices to the ordered triangle.
- [Final](../A/Final.lean) includes the upstream plane theorem and its complex instance.
- [Laws](Laws.lean) covers the graph inequalities, entropy formulas and limiting arguments.
- [Placed](Placed.lean) includes `ATG.Graphs.system_exists` and the simultaneous conclusions for a single placement.

See the [guide](../../FORMALIZATION.md) for the manuscript correspondence and the [root README](../../README.md) for the nine comparison statements.
