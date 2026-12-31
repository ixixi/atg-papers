# Checking paper A, v1.1.1

The proofs of the minimum, the recovery results and the Walsh calculation use the [common sources](../../ATG/A) of the ATG library. The verification here compiles those same files with Lean 4.35.0 and adds the [placement proofs](ATG/A/Planar) and the [three-site calculation](TrianglePrices). These modules use the spectral placement types and lemmas of OpenAI. The shared library and the checks for the other papers continue to use Lean 4.37.1.

[Core.lean](Core.lean) checks the types, proof bodies and transitive axioms of the common development for A. [Placements.lean](Placements.lean) checks the construction of a network from any spectral placement on the Euclidean plane and the separation theorem for arbitrary nonempty families of pairs of systems and ordered unit equilateral triangles. The two inputs for a [compatible system](ATG/A/Planar/Compatible.lean) are the binary wire law and a common scaled spectral point at each finite set of distinct sites, valid under grouping and insertion of trivial legs. The [uniform theorem](ATG/A/Planar/Uniform.lean) chooses a single pair of rational matrices before the family, complex parameter, seminorm and tolerance. [Final.lean](Final.lean) checks OpenAI’s existence result in [EveryField](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) and its [application over the complex numbers](ATG/A/Planar/Existence.lean). It obtains a compatible system, proves the full family nonempty and establishes the bounds and the rational realizations without any existence hypotheses.

## Dependencies

Use Python 3.10 or later, Git and elan. The checker runs Lean directly and uses a separate output tree. It neither requires a second Lake project in this repository nor writes into the main Lake build. Run the following in Bash from the repository root. The mathlib checkout must have a detached HEAD at the stated commit.

~~~sh
work=$(mktemp -d)
mathlib=56a005855ea17e0b0958f73ec801ae140b0a1679
vendor=35ad9d984c700fa539bf3f60f6d5ada29ca84a7a
elan toolchain install leanprover/lean4:v4.35.0
git clone --filter=blob:none --no-checkout https://github.com/leanprover-community/mathlib4 "$work/mathlib"
git -C "$work/mathlib" checkout --detach "$mathlib"
(cd "$work/mathlib" && lake exe cache get)
export LEAN_PATH="$(cd "$work/mathlib" && lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')"

git clone --filter=blob:none --no-checkout https://github.com/ixixi/specht-rank-separation "$work/deps"
git -C "$work/deps" sparse-checkout set --no-cone '/vendor/oai/' '/vendor/fixed-point-theorems/' '/vendor/lemmata/' '/vendor/cache.py'
git -C "$work/deps" checkout --detach "$vendor"
~~~

## Build from source

For the first check without a shared cache, run

~~~sh
python3 checks/A/verify.py --vendor "$work/deps/vendor" --output "$work/build"
~~~

The fresh build reads only the indicated vendor source directories. It compiles their dependencies serially with one Lean worker per invocation. Each file in this repository uses two workers and treats warnings as errors. The checker compares the upstream files with [vendor.sha256](vendor.sha256) and follows their transitive imports. The upstream commit of [OpenAI math](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) is distinct from the commit of the Lean 4.35.0 port. See PLANE-SOURCES.md and PLANE-SOURCES.tsv in each vendor directory for licensing, attribution, upstream paths, changes and hashes. The proof of the paper in the dependency repository is never imported. The shared three-site calculation in [TrianglePrices](TrianglePrices) adapts the proof of Lemma 3.1, equation (4), in [Liu](https://hexagonmath.org/pdf/2611.00994v2#page=4).

## Reuse a checked local build

If you already built the external libraries with the dependency project's `checks/replay.py --build-cache`, use this route in place of the source build above. Set `cache` to the directory of compiled libraries from that build. Set `cache_sha256` to the SHA-256 digest of its `.vendor-cache.json` saved separately when the build finished. Use only a trusted local build and keep it unchanged during the check. The checker runs no downloads.

~~~sh
python3 checks/A/verify.py --vendor "$work/deps/vendor" \
  --built "$cache" --cache-sha256 "$cache_sha256" --output "$work/paper-a"
~~~

Both projects read the same external objects. The shared checker verifies the pinned manifest, compiler, package revisions, vendor sources and compiled objects, including Lean's private, server and interpreter files. A mismatch stops the check. With a match, the external modules, including BorderVNP, require zero recompilations. Paper A gets its own build directory and runs its own proof audits. To check only cache integrity and import coverage, replace `--output "$work/paper-a"` with `--check-cache`. This last command omits the proof audits.

## Reading the reports

The output directory contains the compiled objects in `lib`, one compiler or audit report per file in `logs`, and an input manifest `sources.sha256`. The checker rejects missing axiom reports, inaccessible proof bodies and any transitive axiom other than `propext`, `Classical.choice` or `Quot.sound`. See the [formalization guide](../../FORMALIZATION.md) for the statements and the role of each declaration.

Use a new directory for an independent check. The same output directory resumes the previous build if the dependency settings match. A local edit rebuilds the affected modules and their dependents. Unchanged objects are checked against saved hashes, and the declaration audits run again. For development, use `--only core`, `--only placements` or `--only final` to audit one group.
